import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s26527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 9298185920734395400222) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 51132458639373) (lf 7969669057857863204878) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856721) (lf 972865486751203360) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1646761) (lf 1080958477495304236) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 12482871354) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 104463536963604) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 7674737344151785357360) (lf 16443580633) (lf 16443580633))) (node (node (lf 1543675923) (lf 1080989262411497477) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 9298239990318203011150) (lf 64324987297813) (lf 64324987297813)) (node (lf 140752254009504) (lf 720658405899059222) (lf 140752254009504) (lf 140752254009504)) (node (lf 3244301) (lf 140750642462788) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 1026938369496236060) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161633475) (lf 76972122390540) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 103366441500698) (lf 909355) (lf 909355)) (lf 3227975))) (node (node (node (lf 1204359) (lf 95666571690012) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 131952938975276) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 846764700405596174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 8117360116132747804708) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 98964972601396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328842871013425166) (lf 126457662455886) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1108004270019068102) (lf 8560009907512451268628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 104465953439800) (lf 2072701) (lf 2072701))) (node (node (lf 98966248267908) (lf 927828389891653660) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 124804636852246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705812644037) (lf 738672808569372694) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 8560280160873489334360) (lf 3277079) (lf 3277079))) (node (node (lf 52228882915343) (lf 94568603549726) (lf 52228882915343) (lf 52228882915343)) (node (lf 127007083520195) (lf 8560027917512914272268) (lf 127007083520195) (lf 127007083520195)) (node (lf 8389533805) (lf 107758448312346) (lf 8389533805) (lf 8389533805)) (lf 3490133))) (node (node (node (lf 1613957) (lf 774706006252159006) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 131953073193006) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418129) (lf 828740403070435342) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 8560081975002093977638) (lf 2007157) (lf 2007157))) (node (node (lf 113811198713999) (lf 15435874309) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 139654083887216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787659) (lf 7969822183543728963604) (lf 14832787659) (lf 14832787659)) (node (lf 1720444884832141422) (lf 140751448539216) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797335) (lf 95662612267036) (lf 2214797335) (lf 2214797335)) (node (lf 104466222637226) (lf 7674485122781442850828) (lf 104466222637226) (lf 104466222637226)) (node (lf 135805324288167) (lf 990896381693231126) (lf 135805324288167) (lf 135805324288167)) (lf 3309861)) (node (node (lf 2214830105) (lf 102265185058846) (lf 2214830105) (lf 2214830105)) (node (lf 5973286981) (lf 140750105968652) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 747685505382268960) (lf 1957999) (lf 1957999)) (lf 3457381))) (node (node (node (lf 598033) (lf 1134993976576671774) (lf 598033) (lf 598033)) (node (lf 11068262641749675245580) (lf 9371972905825460846638) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134467) (lf 1153035863346249742) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 936852088397889584) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1035930177802911802) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1144031961552699468) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1576312102153994270) (lf 140750240251924) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 2105585) (lf 140752253861980) (lf 2105585) (lf 2105585))) (node (node (lf 12416458905) (lf 927843783054671900) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044462) (lf 1153002877862707212) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638257893) (lf 747685501624123418) (lf 15638257893) (lf 15638257893)) (lf 3473717)) (node (node (lf 55528894341157) (lf 1035914782559535134) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1153042460281896972) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 990895282852692000) (lf 16040911055) (lf 16040911055)) (lf 3375473)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 9372026940224896368670) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 720654007852548110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789224625) (lf 1153042461624074272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812045835) (lf 1144008872278605868) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 126456320278586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 81370168901652) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 8560226095687728234544) (lf 17248886969) (lf 17248886969))) (node (node (lf 12013707411) (lf 1144039658604183652) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 9298194958719975735382) (lf 101716973740197) (lf 101716973740197)) (node (lf 843875) (lf 990874387567820822) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 1153035867104346182) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875817996) (lf 1144031961552699420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6778626117) (lf 6493974566855176880140) (lf 6778626117) (lf 6778626117)) (node (lf 1958125) (lf 12752224282) (lf 1958125) (lf 1958125)) (lf 3457357))) (node (node (node (lf 1597579) (lf 1105948) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1135001672419475500) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 1153009475066789902) (lf 114912858267791) (lf 114912858267791)) (node (lf 679987) (lf 140750106165284) (lf 679987) (lf 679987))) (node (node (lf 79174300680324) (lf 1080962875541815348) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318524477583) (lf 125358687682646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270018969750) (lf 846766899831537684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436586065690716) (lf 140749837156408) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 84023517438318590189256710) (lf 1080950779503951900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423310975000) (lf 124807187660848) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9003074085041039229092) (lf 7231916392896497319958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195163) (lf 140753058463838) (lf 3195163) (lf 3195163))) (node (node (lf 105014166282391) (lf 95668115193886) (lf 105014166282391) (lf 105014166282391)) (node (lf 127008023109831) (lf 7231916387398939181068) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 140751447654426) (lf 7315693645) (lf 7315693645)) (lf 3227993))) (node (node (node (lf 581639) (lf 86866519113735) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9297996778346138517550) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226405969936) (lf 140750105985038) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958565) (lf 140750106181670) (lf 958565) (lf 958565))) (node (node (lf 6420178585566483398790) (lf 16107044871) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703087) (lf 1135009369000869946) (lf 7583703087) (lf 7583703087)) (node (lf 14765670602) (lf 1153022669609173012) (lf 14765670602) (lf 14765670602)) (node (lf 140754603131118) (lf 120958896291932) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 3825410069) (lf 98961147199516) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 5903624713299868942348) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 1153029266813255702) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)) (node (node (lf 88521290481808) (lf 125354929586206) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047159881) (lf 140750240186380) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 7969786161343779700768) (lf 7584210991) (lf 7584210991)) (lf 3424615))) (node (node (node (lf 1253511) (lf 810742499852582956) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786243596) (lf 9372026949020989390894) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5973368853) (lf 1153042460416114702) (lf 5973368853) (lf 5973368853)) (node (lf 17114783975) (lf 1044938479454978096) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 125353251864652) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1144040757645852748) (lf 1466419) (lf 1466419)) (node (lf 17248788697) (lf 891794096388620308) (lf 17248788697) (lf 17248788697)) (node (lf 3449251) (lf 891820484667686980) (lf 3449251) (lf 3449251))) (node (node (lf 17044376608787) (lf 113254932774940) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825606689) (lf 8117243009348296425484) (lf 3825606689) (lf 3825606689)) (node (lf 16175145189) (lf 104464342319130) (lf 16175145189) (lf 16175145189)) (lf 3359035)) (node (node (lf 88255274414894044227608580) (lf 7896134291938117009438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695947) (lf 5903624714399380570126) (lf 1695947) (lf 1695947)) (node (lf 16040714415) (lf 936853186835775520) (lf 16040714415) (lf 16040714415)) (lf 3506545)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 1035923583082487942) (lf 7895990184446622285868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523139599) (lf 104463134310414) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107209818288) (lf 7674593222366639472676) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13624254603) (lf 927837189676056622) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 13825065036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 6493974571253223391252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913526968) (lf 1153042462697816112) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 945853788350218387) (lf 1135039056419192944) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025317) (lf 9372081014206750490710) (lf 134702591025317) (lf 134702591025317)) (node (lf 1859747) (lf 6493974572352735019030) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 972891875030270032) (lf 3178773) (lf 3178773))) (node (node (lf 18144022454295) (lf 1144039658134208540) (lf 18144022454295) (lf 18144022454295)) (node (lf 125357547602052) (lf 7674566187574735667212) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958091) (lf 127555966140442) (lf 1958091) (lf 1958091)) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 125351036682245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 9371909854331165917228) (lf 15637749927) (lf 15637749927)) (node (lf 1071971074416656582) (lf 1153012773601722382) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007251) (lf 7674728330355460833316) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 12483338298) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 139652339056726) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549287205854838808) (lf 1153011674492731412) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304224522429) (lf 12752224350) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 118208171532435) (lf 94563100622876) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 15235252318) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 8117396137233185439766) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 104464343359638) (lf 8412499010814847860766) (lf 104464343359638) (lf 104464343359638)) (node (lf 8486466157489772093574) (lf 846777894411108364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315497005) (lf 120952588042266) (lf 7315497005) (lf 7315497005)) (lf 3244383))) (node (node (node (lf 1630343) (lf 963857190736281630) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 7896134300734210031662) (lf 11611234443) (lf 11611234443)) (node (lf 14027448465) (lf 7305793436785970806798) (lf 14027448465) (lf 14027448465)) (node (lf 2007269) (lf 140748629196838) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574514024582) (lf 16912539772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91882494582086001678942224) (lf 8855401027962940342330) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6241755165) (lf 972880883537870868) (lf 6241755165) (lf 6241755165)) (node (lf 140204243271870) (lf 107764890976324) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5973155865) (lf 13825064988) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 846758103201513484) (lf 138551150198964) (lf 138551150198964)) (node (lf 1908841) (lf 1153035863883120662) (lf 1908841) (lf 1908841)) (lf 3440941)) (node (node (lf 11476967587) (lf 837756397210255390) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 7674737324360576057356) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 846777895753285664) (lf 8523735119) (lf 8523735119)) (lf 3260777))) (node (node (node (lf 1253509) (lf 94563100622855) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 7852466197) (lf 6789077440436839301140) (lf 7852466197) (lf 7852466197)) (node (lf 17249001689) (lf 990896383438061616) (lf 17249001689) (lf 17249001689))) (node (node (lf 10805715085) (lf 131948912148487) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 8486466157483194499150) (lf 12148170915) (lf 12148170915)) (node (lf 17248788641) (lf 1153035863748902932) (lf 17248788641) (lf 17248788641)) (node (lf 3178761) (lf 936856480941473860) (lf 3178761) (lf 3178761))) (node (node (lf 10404224882845061103626) (lf 131948912148508) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175925618933792) (lf 747674506507796492) (lf 175925618933792) (lf 175925618933792)) (node (lf 16175145129) (lf 87967238717466) (lf 16175145129) (lf 16175145129)) (lf 3522875)) (node (node (lf 99517413531813) (lf 9298086841542593069086) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921869) (lf 666610816484802574) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 1044939577892864032) (lf 62129856716849) (lf 62129856716849)) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 86870344319004) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 113261241024556) (lf 3288670247) (lf 3288670247)) (node (lf 52232104534031) (lf 78071634018318) (lf 52232104534031) (lf 52232104534031)) (node (lf 958563) (lf 855780697229885476) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 1080959577141149742) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 16912449612) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 7674566191972782178324) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153055660596461752) (lf 936852088934760504) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 83417800140907063963435012) (lf 810734797835190300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 1022405085738827788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 107598678076773038304280612) (lf 720658410059857942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 1044949469739335760) (lf 3293461) (lf 3293461))) (node (node (lf 52229017165847) (lf 1135039055815114780) (lf 52229017165847) (lf 52229017165847)) (node (lf 98530627489893313900199942) (lf 8560009903114404757516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 118760007204890) (lf 1663147) (lf 1663147)) (lf 3244369))) (node (node (node (lf 565253) (lf 131950321729564) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 9371756733043346669614) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416623758) (lf 7674638246268285353998) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023603) (lf 140748494979108) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723237347941498886) (lf 14362386518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 131956831289446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384969) (lf 8117360107336654782484) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 107764756758596) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 963857191877664902) (lf 1080958476085461020) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559987) (lf 5460875833932270125068) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563297027211302) (lf 103364160110614) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089)) (node (node (lf 1318945) (lf 810734799445983262) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1153022669072302092) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 140753058463770) (lf 16980484325) (lf 16980484325)) (lf 3514795))) (node (node (node (lf 335877) (lf 1080950780913909790) (lf 335877) (lf 335877)) (node (lf 12550758563) (lf 9298086850338686091310) (lf 12550758563) (lf 12550758563)) (node (lf 1080978823360086160) (lf 7969885230639977381902) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16443547829) (lf 1153022671488221232) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833321) (lf 1080977167783411788) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364418639) (lf 140750106034196) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067249) (lf 114361960742992) (lf 17249067249) (lf 17249067249))) (node (node (lf 14563877015) (lf 16107044892) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 7969660049559096819724) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282128667113555558440) (lf 1153042460952985622) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408175)) (node (node (lf 12013887651) (lf 9297996769550045495326) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 8117540246923703418892) (lf 14564335817) (lf 14564335817)) (node (lf 17114734831) (lf 1153022670414479392) (lf 17114734831) (lf 17114734831)) (lf 3391851))) (node (node (node (lf 1384593) (lf 1026915281966759980) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 7896134304032744914996) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262711205908) (lf 747678904554307604) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577667257) (lf 7674728336952530599984) (lf 16577667257) (lf 16577667257))) (node (node (lf 14027071633) (lf 1080977169192976462) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 9371972923417646891086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 17248690337) (lf 8560280123490093989908) (lf 17248690337) (lf 17248690337)) (node (lf 3293449) (lf 8560262135479863541828) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 1026933971449659420) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 104463000092684) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 936845484885409818) (lf 893003) (lf 893003)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 8855401012569777553438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140421) (lf 6493929531958414721038) (lf 51132727140421) (lf 51132727140421)) (node (lf 111225344864161882050265136) (lf 1153030366995988512) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 9371972897029367824414) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100344827939109294114947140) (lf 8117243010447808053262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856689) (lf 8560262115688654241824) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7379454317793767374980) (lf 1080958476085460999) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 113262180548666) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232775721031) (lf 936830091722440724) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443580601) (lf 891809489551409200) (lf 16443580601) (lf 16443580601))) (node (node (lf 1812111379) (lf 1080989263820882020) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 9372081009808703979598) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 140751985574048) (lf 792716001010728982) (lf 140751985574048) (lf 140751985574048)) (node (lf 3260685) (lf 1153049061109858372) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521677) (lf 1035945568885194780) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 1044912086343434252) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 104465953128474) (lf 811051) (lf 811051)) (lf 3260743))) (node (node (node (lf 1597575) (lf 98964972404764) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 138550008840236) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929432590) (lf 7674566188674247294990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974899) (lf 8560081973902582349860) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 1026919680013271092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 131955220676686) (lf 105015240155307) (lf 105015240155307)) (node (lf 972895731106496662) (lf 1153009475469443092) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347548) (lf 8117450199120411656248) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 963857187447488540) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 124805307432986) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705812644005) (lf 7305658333195195957270) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 140751984640088) (lf 3293463) (lf 3293463))) (node (node (lf 52228882882575) (lf 8855211861385427648542) (lf 52228882882575) (lf 52228882882575)) (node (lf 127007486189767) (lf 1153011673955860492) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194637) (lf 108857959956506) (lf 7584194637) (lf 7584194637)) (lf 3424599))) (node (node (node (lf 122887) (lf 783713205506916382) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 138550143057966) (lf 3959808043) (lf 3959808043)) (node (lf 12396576851988690042896) (lf 1153022669206519822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 828753597209968678) (lf 8389566565) (lf 8389566565))) (node (node (lf 113810124955787) (lf 15436128358) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (node (lf 14765670602) (lf 8117396136133673811988) (lf 14765670602) (lf 14765670602)) (node (lf 1720444884832141406) (lf 990910677894529112) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3825410071) (lf 1035923578652311580) (lf 3825410071) (lf 3825410071)) (node (lf 103366643826858) (lf 639588119208902668) (lf 103366643826858) (lf 103366643826858)) (node (lf 128108608413863) (lf 104463671738390) (lf 128108608413863) (lf 128108608413863)) (lf 3162407)) (node (node (lf 10625473221738958618640) (lf 10603823134) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047028805) (lf 936853185493598220) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 846773497706709024) (lf 7584211047) (lf 7584211047)) (lf 3506533))) (node (node (node (lf 79791760605869320014184452) (lf 1144001175697211422) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 8855473078959908634670) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430134419) (lf 972855591146553358) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 972880885416919088) (lf 2089207) (lf 2089207))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 1080989262411497548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1576329145188204574) (lf 7969876226739257507860) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3195139) (lf 17181425758) (lf 3195139) (lf 3195139))) (node (node (lf 14563942553) (lf 1080966172666970140) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044446) (lf 5903633720499123699724) (lf 139650796044446) (lf 139650796044446)) (node (lf 16175145191) (lf 792721498568917018) (lf 16175145191) (lf 16175145191)) (lf 3178809)) (node (node (lf 88253503491431971867082756) (lf 1080950779504328734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302231115) (lf 140746884366348) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 103364831199264) (lf 16040911023) (lf 16040911023)) (lf 3408241)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 9372080983420424912926) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939107644646129676) (lf 738668406630465550) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9445818464107210014928) (lf 1044923081460269088) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812062219) (lf 810743599364210734) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641470535) (lf 1044916484389945364) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248755897) (lf 1153035865627951152) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 1144039658738401380) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 9371981935014948159574) (lf 103916265447589) (lf 103916265447589)) (node (lf 1876195) (lf 82469680529430) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 972886377472131142) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 1035953265466703900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 6789122472035066576908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 114361826410522) (lf 1941707) (lf 1941707)) (lf 3490125))) (node (node (node (lf 1335443) (lf 5100503045) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 7896134299634698403884) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967695) (lf 7674584203072756809742) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 936853187104210980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 126458199326806) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108003719927611542) (lf 7231862348601457147924) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347548) (lf 107764891746372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10256777027746147745798) (lf 1134993975837704220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 936845486160740400) (lf 12416622761) (lf 12416622761)) (node (lf 8707908163813707907236) (lf 7674638250666331865110) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244315)) (node (node (lf 105014166282383) (lf 783713201681711134) (lf 105014166282383) (lf 105014166282383)) (node (lf 7896134315035445444742) (lf 7674638245168773726220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 118753564753946) (lf 7315693613) (lf 7315693613)) (lf 3277145))) (node (node (node (lf 1171591) (lf 86870478913566) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 927837185985052718) (lf 11745468587) (lf 11745468587)) (node (lf 14027448521) (lf 882809990099271694) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 104464745480230) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600770206283894702214) (lf 16107233392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703085) (lf 7896134307331279798330) (lf 7583703085) (lf 7583703085)) (node (lf 1720522) (lf 104466222317588) (lf 1720522) (lf 1720522)) (node (lf 1153061708850118846) (lf 140752253845596) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 5972893717) (lf 1080962874132037660) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 6124985642184786214924) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266394278) (lf 7674737329858134196246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309867)) (node (node (lf 1335331) (lf 131951999451166) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 8117450174931155845132) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 8117360113933724549152) (lf 8523735143) (lf 8523735143)) (lf 3457383))) (node (node (node (lf 1384583) (lf 11543814188) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 113261777895476) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241853509) (lf 140747018584078) (lf 6241853509) (lf 6241853509)) (node (lf 17114783959) (lf 140750106263600) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805715087) (lf 125351037075463) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 1135039055815114828) (lf 3959857203) (lf 3959857203)) (node (lf 14832836769) (lf 7969930269934786052116) (lf 14832836769) (lf 14832836769)) (node (lf 3514795) (lf 1153030369411907652) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 117653516156956) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475295280) (lf 675616916227932172) (lf 21475295280) (lf 21475295280)) (node (lf 15638241481) (lf 936836688792256538) (lf 15638241481) (lf 15638241481)) (lf 3391803)) (node (node (lf 99517413499043) (lf 8412643126002923978782) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 6493920524759159963662) (lf 13893197963) (lf 13893197963)) (node (lf 9372026984762097385646) (lf 972881983854805024) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 9297942734051098345516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232238784583) (lf 882783596853805070) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464106941382832) (lf 8560036937906308562980) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11476787339) (lf 1026916381478387758) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 14362001484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748167) (lf 6789122476433113088020) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913395896) (lf 140749300285488) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1220629) (lf 1144046255673950320) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9298194966416557129828) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876069) (lf 6789122477532624715798) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157))) (node (node (lf 18144022454287) (lf 1080990361923141660) (lf 18144022454287) (lf 18144022454287)) (node (lf 125357748953220) (lf 7969714092754625363980) (lf 125357748953220) (lf 125357748953220)) (node (lf 1958059) (lf 17181409306) (lf 1958059) (lf 1958059)) (lf 3490127))) (node (node (node (lf 106501) (lf 125353251864604) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9371981911925203976236) (lf 11879653541) (lf 11879653541)) (node (lf 936862535504150670) (lf 846773496498749454) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007219) (lf 7674737337554715590692) (lf 2007219) (lf 2007219))) (node (node (lf 43433863667727) (lf 1089612) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 131956697071716) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384969) (lf 846773496901402644) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 17181425852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 711652314142883974) (lf 927836086473162780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1414197357163462698) (lf 17181409379) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 57731273252903) (lf 828744801116946454) (lf 57731273252903) (lf 57731273252903)) (lf 3178785)) (node (node (lf 104464343359630) (lf 8855220868584682405918) (lf 104464343359630) (lf 104464343359630)) (node (lf 8486466157489704943750) (lf 855785093665849356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 140752253059098) (lf 16175177957) (lf 16175177957)) (lf 3277151))) (node (node (node (lf 204807) (lf 1026907583170199557) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 8412643134799017001006) (lf 11745452195) (lf 11745452195)) (node (lf 132505178595473) (lf 7674728318260832927758) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007221) (lf 846777896827027504) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 17046683653) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 9371909862027747311674) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389369885) (lf 990895282047385620) (lf 8389369885) (lf 8389369885)) (node (lf 17249067261) (lf 140750643249220) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893333) (lf 14362001436) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 855765302456254476) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243941) (lf 972859989193064470) (lf 62129454243941) (lf 62129454243941)) (lf 3457325)) (node (node (lf 12013838499) (lf 7600896314765679738910) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 8117504218126684389388) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 855785095008026656) (lf 8523735087) (lf 8523735087)) (lf 3309929))) (node (node (node (lf 1384581) (lf 927836090164428844) (lf 1384581) (lf 1384581)) (node (lf 103915460059277) (lf 139650057355316) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241689621) (lf 675621314274443284) (lf 6241689621) (lf 6241689621)) (node (lf 17249001657) (lf 104465416568880) (lf 17249001657) (lf 17249001657))) (node (node (lf 11879456909) (lf 138547391594572) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8855401038958056620110) (lf 12148170899) (lf 12148170899)) (node (lf 17248755921) (lf 972858889681436692) (lf 17248755921) (lf 17248755921)) (node (lf 3211529) (lf 8560226106682844512324) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 138546787221532) (lf 18143888236565) (lf 18143888236565)) (node (lf 175925618933792) (lf 792710503452590092) (lf 175925618933792) (lf 175925618933792)) (node (lf 8855486620552901755048) (lf 1044923081459761178) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)) (node (node (lf 125905692598437) (lf 9371873817837565493278) (lf 125905692598437) (lf 125905692598437)) (node (lf 51132458688581) (lf 1153002877996924942) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 140750240350240) (lf 62129454063665) (lf 62129454063665)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 86863432089607) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 52232104501263) (lf 1044913185855062030) (lf 52232104501263) (lf 52232104501263)) (node (lf 958547) (lf 7231916400593078714404) (lf 958547) (lf 958547))) (node (node (lf 42333143932939) (lf 1135002772535476270) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189316623) (lf 17046683724) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 7969714097152671875092) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 103366441812024) (lf 1024123) (lf 1024123))) (node (node (lf 83572884127876) (lf 10603446300) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 936826794463068174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 107598678076771388835266596) (lf 8560009908611962896406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 140751447769168) (lf 3162391) (lf 3162391))) (node (node (lf 52229017165839) (lf 1144046255204073500) (lf 52229017165839) (lf 52229017165839)) (node (lf 98531217785703672605851654) (lf 1153009474932572172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986468854513834) (lf 120959030493210) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3342673))) (node (node (node (lf 1155205) (lf 131948911755271) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 113261375242286) (lf 15637815465) (lf 15637815465)) (node (lf 1071970524325265550) (lf 792711606051405838) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 113809185431691) (lf 14362402902) (lf 113809185431691) (lf 113809185431691)) (node (lf 8781442908838841073806) (lf 138553901154406) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384921) (lf 792714904586289172) (lf 14564384921) (lf 14564384921)) (node (lf 1139544861982818492) (lf 140750643232836) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 963857191810515078) (lf 1135001672419213340) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559979) (lf 5903597691702104670220) (lf 105016045559979) (lf 105016045559979)) (node (lf 131407277777095) (lf 140750106050582) (lf 131407277777095) (lf 131407277777095)) (lf 3195173)) (node (node (lf 2214846493) (lf 7600869293167915466782) (lf 2214846493) (lf 2214846493)) (node (lf 5973286983) (lf 104466222252044) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 8560027928508030550048) (lf 15906676909) (lf 15906676909)) (lf 3375461))) (node (node (node (lf 598021) (lf 1080950781048127518) (lf 598021) (lf 598021)) (node (lf 12550758539) (lf 9371873826633658515502) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 891790797853736974) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 104466222546992) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 102263507484730) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833297) (lf 1144027563506122828) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641437727) (lf 936853186030469140) (lf 52232641437727) (lf 52232641437727)) (node (lf 17249050865) (lf 140751448555600) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805780629) (lf 16912449564) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866527) (lf 8117234002149041668108) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282160193960348811304) (lf 1044917583902130198) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457327)) (node (node (lf 8338730055520019054755) (lf 927828389892030494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 972854491634925580) (lf 15638077641) (lf 15638077641)) (node (lf 16175194319) (lf 104466222415904) (lf 16175194319) (lf 16175194319)) (lf 3457387))) (node (node (node (lf 1646737) (lf 1026915279751708679) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 9371873829932193398836) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063285182484) (lf 792714901499101204) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 17248985321) (lf 7969876242132420296752) (lf 17248985321) (lf 17248985321))) (node (node (lf 14027202705) (lf 1080977169327194190) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8855473096552094679118) (lf 1482805) (lf 1482805)) (node (lf 140752254075088) (lf 1044916484390502420) (lf 140752254075088) (lf 140752254075088)) (node (lf 3326217) (lf 990899676470018116) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069845) (lf 1080977167783411740) (lf 51129237069845) (lf 51129237069845)) (node (lf 13624713411) (lf 936825693675929612) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 990888681219162138) (lf 892971) (lf 892971)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 9298122870339612098590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 846759202847375374) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 7969930276531855818784) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 9298194927933650157598) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344237589254090412032012) (lf 675618015739559950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057660081) (lf 1153040262600785952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1138699) (lf 1135001673023848492) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 117660227125306) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317923927) (lf 972858889278275604) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443449529) (lf 1153030368069730352) (lf 16443449529) (lf 16443449529))) (node (node (lf 1812127763) (lf 1080989262411497479) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 8855464093750886432854) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1153042465383121056) (lf 104463671181334) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3326221) (lf 7969930297422576746566) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 1080981565829988380) (lf 51129237020685) (lf 51129237020685)) (node (lf 5167947843) (lf 140746883809292) (lf 5167947843) (lf 5167947843)) (node (lf 614443) (lf 990893079265738778) (lf 614443) (lf 614443)) (lf 3342663))) (node (node (node (lf 1204363) (lf 1089564) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 139649520484396) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644899552838074382) (lf 720654012013346830) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 1153018272636338212) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098436) (lf 1026919677798285319) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510351) (lf 138552290541646) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108004270019068054) (lf 6493992585651732906004) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1711436586065756268) (lf 972878680890736696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 47830836387863) (lf 1026907583170199580) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 936838889090973732) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 747680007824130070) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 140752253075548) (lf 3326231) (lf 3326231))) (node (node (lf 10551960966121102950414) (lf 9297933719155262193694) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 127008023060679) (lf 7674593209172499939340) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 972891874627551258) (lf 7584194605) (lf 7584194605)) (lf 3473751))) (node (node (node (lf 188423) (lf 10604290078) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 139649654702126) (lf 3959775267) (lf 3959775267)) (node (lf 101553901283135817486237712) (lf 104466222268430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1024117) (lf 8560118003799113007142) (lf 1024117) (lf 1024117))) (node (node (lf 113811198697611) (lf 16107044869) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719405) (lf 927843783054819386) (lf 3288719405) (lf 3288719405)) (node (lf 1802450) (lf 828743701605318676) (lf 1802450) (lf 1802450)) (node (lf 1720444884832075870) (lf 118759873036376) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 5972893719) (lf 1135002771930857500) (lf 5972893719) (lf 5972893719)) (node (lf 104466155454634) (lf 5534689831825006821388) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407143297191) (lf 140750240268310) (lf 131407143297191) (lf 131407143297191)) (lf 3227943)) (node (node (lf 10805829785) (lf 113260301500446) (lf 10805829785) (lf 10805829785)) (node (lf 5973352521) (lf 972881982512627724) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 7305703374689027883040) (lf 8523751535) (lf 8523751535)) (lf 3539301))) (node (node (node (lf 1106053) (lf 1144001175831429150) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292748) (lf 9371981913024715604014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 1153040261392826382) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 990895283926433840) (lf 2023655) (lf 2023655))) (node (node (lf 5436088337) (lf 117653516156933) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 1135032458745249868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12913288357382309134366) (lf 8117450179329202356244) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293443) (lf 140753059168360) (lf 3293443) (lf 3293443))) (node (node (lf 14564139161) (lf 1135009369000722460) (lf 14564139161) (lf 14564139161)) (node (lf 1144019321196232862) (lf 855766401967898636) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257865) (lf 828750296124751898) (lf 15638257865) (lf 15638257865)) (lf 3277113)) (node (node (lf 88255274378863047984037892) (lf 1134993975838081054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167996995) (lf 1153049057351761932) (lf 5167996995) (lf 5167996995)) (node (lf 17114718415) (lf 1044938478381236256) (lf 17114718415) (lf 17114718415)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114897932) (lf 792711602964217870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9445818464107210014896) (lf 140748226543648) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9597722763) (lf 11678031918) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 138550948364346) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 140747420680212) (lf 52232641372183) (lf 52232641372183)) (node (lf 15638143161) (lf 1153040263674527792) (lf 15638143161) (lf 15638143161))) (node (node (lf 12013723795) (lf 1080990363332509798) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9298239994716249522262) (lf 103916265447573) (lf 103916265447573)) (node (lf 1892579) (lf 1044917583901573142) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 140750776680518) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875768844) (lf 1080989262411497500) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 109964384813188) (lf 846764700271378444) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941675) (lf 118759872987162) (lf 1941675) (lf 1941675)) (lf 3408207))) (node (node (node (lf 1597587) (lf 113254932381701) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 9371873825534146887724) (lf 11879653543) (lf 11879653543)) (node (lf 113813078204559) (lf 1153011674090078222) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 104464611262500) (lf 2023669) (lf 2023669))) (node (node (lf 94567463469188) (lf 1144013270325116980) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155279) (lf 131955757547606) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777753) (lf 7969732111551181389844) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037532) (lf 114361961513040) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879251) (lf 1144001175226662940) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 936845487771353136) (lf 12416622745) (lf 12416622745)) (node (lf 9003056068993060733092) (lf 792716004097916950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277083)) (node (node (lf 105014031999119) (lf 7600842271570151194654) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486430125394151096454) (lf 8117360102938608271372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 1044953867785797658) (lf 8389501005) (lf 8389501005)) (lf 3293529))) (node (node (node (lf 1237127) (lf 927828393717252126) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 963865983540887598) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595529) (lf 104463134867470) (lf 132505178595529) (lf 132505178595529)) (node (lf 958517) (lf 140750240399398) (lf 958517) (lf 958517))) (node (node (lf 7600842263877932630150) (lf 16912449541) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 8412643141396086767674) (lf 7583703081) (lf 7583703081)) (node (lf 1810525) (lf 882808890990297108) (lf 1810525) (lf 1810525)) (node (lf 140754603131070) (lf 17181409374) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 3825475609) (lf 12482723868) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 6493920523659648335884) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076843046387410583718) (lf 891795195900248086) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375405)) (node (node (lf 2617548835) (lf 138549069316126) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 882782499087351820) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 792721501656055840) (lf 7449927759) (lf 7449927759)) (lf 3178857))) (node (node (node (lf 1646727) (lf 94563100622853) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 117659824472116) (lf 103915728511147) (lf 103915728511147)) (node (lf 6241853461) (lf 1153049057485979662) (lf 6241853461) (lf 6241853461)) (node (lf 16577781975) (lf 882809992380973104) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 131948912148485) (lf 11879456911) (lf 11879456911)) (node (lf 3557187619) (lf 1144052852273938508) (lf 3557187619) (lf 3557187619)) (node (lf 17248788689) (lf 8117504222524730900500) (lf 17248788689) (lf 17248788689)) (node (lf 3547567) (lf 7969930296323065118788) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 125351037075484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475295264) (lf 1153003977374351372) (lf 21475295264) (lf 21475295264)) (node (lf 15638241449) (lf 972865486348091418) (lf 15638241449) (lf 15638241449)) (lf 3440955)) (node (node (lf 125905692565667) (lf 8486430102297896402974) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 846758103335731214) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 990896382364319776) (lf 1974385) (lf 1974385)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9371729710346070769708) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 972855590743392270) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818463007429755056) (lf 6789194542823244169252) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13624270987) (lf 1035923580733145134) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 15435874380) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 846764700808249364) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019664322756792) (lf 1153049059767681072) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1946361877) (lf 1144052852743716988) (lf 1946361877) (lf 1946361877)) (node (lf 103915996881045) (lf 9371981942711529554020) (lf 103915996881045) (lf 103915996881045)) (node (lf 57731139018789) (lf 855771900197208086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 990906273539784784) (lf 3227925) (lf 3227925))) (node (node (lf 52229017165851) (lf 1135033558256893980) (lf 52229017165851) (lf 52229017165851)) (node (lf 1630279) (lf 8117288045344570212364) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 107764890763290) (lf 1859787) (lf 1859787)) (lf 3178833))) (node (node (node (lf 172037) (lf 126450682527751) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 9298239971626505338924) (lf 12416524453) (lf 12416524453)) (node (lf 8781587041621250719886) (lf 7231916388498450808846) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023651) (lf 7969930278730879074340) (lf 2023651) (lf 2023651))) (node (node (lf 81604190059559036492267526) (lf 13825515598) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 138553766936676) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777879) (lf 7231916391796985692180) (lf 1777879) (lf 1777879)) (node (lf 1153060609204256988) (lf 972885284268736580) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7895918115861830975622) (lf 963864884028997660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414197357163462682) (lf 12751495262) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 108203214782563847118798918) (lf 104466222333974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553)) (node (node (lf 855771900802154638) (lf 9297942726354516951070) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1646665) (lf 7674674273965792755724) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 127550328913946) (lf 16980517101) (lf 16980517101)) (lf 3318163))) (node (node (node (lf 139269) (lf 1035914784774340638) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 8486430111093989425198) (lf 12550791339) (lf 12550791339)) (node (lf 16174948553) (lf 882783598598979598) (lf 16174948553) (lf 16174948553)) (node (lf 16980549861) (lf 7674674293757002055728) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 9298239979323086733370) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725718491165) (lf 103364025892884) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249067249) (lf 108864402604102) (lf 17249067249) (lf 17249067249))) (node (node (lf 10805780631) (lf 15301640220) (lf 10805780631) (lf 10805780631)) (node (lf 138551150149804) (lf 7231790286609372577804) (lf 138551150149804) (lf 138551150149804)) (node (lf 62129454227529) (lf 1153040261929697302) (lf 62129454227529) (lf 62129454227529)) (lf 3522861)) (node (node (lf 11476983971) (lf 7896044219945569435678) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 936825694615896076) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 7969822190140798730272) (lf 7449731119) (lf 7449731119)) (lf 3342697))) (node (node (node (lf 1646725) (lf 963864884028997637) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 7600896326860307644468) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262711205956) (lf 1153003977911222292) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577798361) (lf 140750240481328) (lf 16577798361) (lf 16577798361))) (node (node (lf 14026940557) (lf 139646903238732) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 9298122896727891165262) (lf 12550824099) (lf 12550824099)) (node (lf 14564335777) (lf 8560262109091584475156) (lf 14564335777) (lf 14564335777)) (node (lf 3227913) (lf 1153035866970128452) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 139646433067036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 828739301008424972) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 140748226035738) (lf 909421) (lf 909421)) (lf 3375425)) (node (node (lf 125906229502117) (lf 8412679154799943008286) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 675618011176157198) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992464) (lf 1153029267484344352) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 94566925828124) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 125355869110316) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 140747018027022) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958515) (lf 7674638258362913259556) (lf 958515) (lf 958515))) (node (node (lf 42334217805837) (lf 1144009971790233646) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328842871013457958) (lf 117661569302606) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 118211661586583) (lf 8117288049742616723476) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 140750106329144) (lf 1040507) (lf 1040507))) (node (node (lf 810731505810817156) (lf 837756396002066460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 140752723230734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307766132933) (lf 1153009475603660822) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211543) (lf 1153049061915164752) (lf 3211543) (lf 3211543))) (node (node (lf 17044242358287) (lf 1144052852273938460) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821732469624815622) (lf 7231862344203410636812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 12751454234) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 1220741) (lf 139646432673797) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 117659421818926) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1153018271159943182) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 846773498109362214) (lf 1728691) (lf 1728691))) (node (node (lf 96217938927759) (lf 15301640197) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 139653412798566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777865) (lf 1153018271562596372) (lf 1777865) (lf 1777865)) (node (lf 2089087) (lf 108864268386374) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144008871808172060) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 6493893502061884063756) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407277777063) (lf 936853186164686870) (lf 131407277777063) (lf 131407277777063)) (lf 3227941)) (node (node (lf 2214846489) (lf 7896017198347805163550) (lf 2214846489) (lf 2214846489)) (node (lf 7047028807) (lf 972880883000999948) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 1153011675298037792) (lf 16980484269) (lf 16980484269)) (lf 3391845))) (node (node (node (lf 204817) (lf 1134993975837704197) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 8412679163596036030510) (lf 1417261) (lf 1417261)) (node (lf 712787) (lf 1153030365788028942) (lf 712787) (lf 712787)) (node (lf 8523800679) (lf 882808892869345328) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 1026922976333217797) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 1080981565829988428) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 69825364418591) (lf 990896381559013396) (lf 69825364418591) (lf 69825364418591)) (node (lf 2105597) (lf 118760007254104) (lf 2105597) (lf 2105597))) (node (node (lf 12416393365) (lf 17046683676) (lf 12416393365) (lf 12416393365)) (node (lf 140200551768223) (lf 666609716973174796) (lf 140200551768223) (lf 140200551768223)) (node (lf 13282160193960214593576) (lf 140747555454998) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3309873)) (node (node (lf 1351717) (lf 963857187447865374) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1153040261258608652) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 936852087324147744) (lf 16175194287) (lf 16175194287)) (lf 3506539))) (node (node (node (lf 1384601) (lf 1035922481221517356) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 9371972909123995729972) (lf 130304812916909) (lf 130304812916909)) (node (lf 12544308438262308438036) (lf 828743699054936084) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17248985305) (lf 882802290296651824) (lf 17248985305) (lf 17248985305))) (node (node (lf 7674638256168252850316) (lf 1135020364855738446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 9298194954321929224270) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960776274080) (lf 140747421237268) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178765) (lf 8560280149878373056580) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 1135020364117164060) (lf 51129237069837) (lf 51129237069837)) (node (lf 14161584323) (lf 972854491231764492) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 96763331870746) (lf 909411) (lf 909411)) (lf 3195205)) (node (node (lf 1368103) (lf 9371909846634584522782) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 855766402102116366) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192074449) (lf 936836689732173856) (lf 132507192074449) (lf 132507192074449)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 9298239963929923944478) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827885064449117683724) (lf 1153003977508569102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314385) (lf 990879885260718112) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1006739467) (lf 1144008871808172037) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 125356808634426) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232775720983) (lf 990873288056193044) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248887001) (lf 7969930285327948841008) (lf 17248887001) (lf 17248887001))) (node (node (lf 10134659219) (lf 1135032459349426276) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 9371972927815693402198) (lf 103916265447603) (lf 103916265447603)) (node (lf 827491) (lf 936831191234068502) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 936857580453101638) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875818004) (lf 1135024762163740700) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5167980613) (lf 6125039685380314759180) (lf 5167980613) (lf 5167980613)) (node (lf 109412288176133264657432618) (lf 140749836845082) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440973))) (node (node (node (lf 1335435) (lf 229383) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 1080958476085723180) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 8560009904213916385294) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 8560118002699601379364) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 1035926879268028468) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155303) (lf 139651802185806) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076770979996205891734) (lf 6789140490831622602772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756252) (lf 990893079400251448) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10256524826167014998022) (lf 1035914782559158300) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825639449) (lf 936839988602601510) (lf 3825639449) (lf 3825639449)) (node (lf 9003074085041039229124) (lf 846773497035620374) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 1153049062720471132) (lf 3162395) (lf 3162395))) (node (node (lf 88521357582479) (lf 9371720695450234617886) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023044291) (lf 846773496364531724) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 114355518177306) (lf 8389501029) (lf 8389501029)) (lf 3178841))) (node (node (node (lf 319495) (lf 10604306462) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 7896044228741662457902) (lf 3959775243) (lf 3959775243)) (node (lf 12396716465226540187664) (lf 103363623239694) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 104466222465062) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198828687) (lf 16107217008) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 963872580610654266) (lf 62125695688749) (lf 62125695688749)) (node (lf 1802442) (lf 8560117993903508357140) (lf 1802442) (lf 1802442)) (node (lf 14093884496544902529118) (lf 140751985410136) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214797333) (lf 12080021532) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 666609712409772044) (lf 103916399665325) (lf 103916399665325)) (node (lf 135805189808295) (lf 882787996645490710) (lf 135805189808295) (lf 135805189808295)) (lf 3260711)) (node (node (lf 10805829777) (lf 117658348077086) (lf 10805829777) (lf 10805829777)) (node (lf 7047094345) (lf 104463000649740) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 7674638256163890004000) (lf 7584211023) (lf 7584211023)) (lf 3359079))) (node (node (node (lf 1187975) (lf 783720902088310828) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 9298239972726016966702) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 990869989656068110) (lf 1728659) (lf 1728659)) (node (lf 2023639) (lf 103365904941104) (lf 2023639) (lf 2023639))) (node (node (lf 5436219409) (lf 125351037075461) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 1135033558256894028) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832836817) (lf 882786897133862932) (lf 14832836817) (lf 14832836817)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 1144016568389681180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139650795946142) (lf 7969669056758351577100) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257833) (lf 103364830691354) (lf 15638257833) (lf 15638257833)) (lf 3309881)) (node (node (lf 88255274414891845003001860) (lf 1144001175227039774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 5534689832924518449166) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 140750106132512) (lf 17114718383) (lf 17114718383)) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 1035920284480454790) (lf 7600842279266732589100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 103363622682638) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 1153049058693939232) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476770955) (lf 95666437718062) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 139650460008506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151174) (lf 6125039689778361270292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153056760913527000) (lf 990888681353740336) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14161207443) (lf 1135039055815114757) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9372026971011221946454) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859779) (lf 140747554897942) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 8117540284307098763344) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1135032458745249820) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 855771899526119436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 120958896275482) (lf 1958115) (lf 1958115)) (lf 3440975))) (node (node (node (lf 1597603) (lf 113258623778844) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 9298122878036193493036) (lf 12416524455) (lf 12416524455)) (node (lf 131405532684431) (lf 7674593210272011567118) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007267) (lf 140750240383012) (lf 2007267) (lf 2007267))) (node (node (lf 94567664820356) (lf 1144013270459334708) (lf 94567664820356) (lf 94567664820356)) (node (lf 131404458762415) (lf 138552827412566) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973401625) (lf 8560027921910960783380) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653533) (lf 118760008024152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118208171548823) (lf 11543085084) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716906541208) (lf 96763667791920) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074083391570215076) (lf 1153018271696814102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490077)) (node (node (lf 87971601760398) (lf 7895990176750040891422) (lf 87971601760398) (lf 87971601760398)) (node (lf 8486466154191170060422) (lf 1153018271025725452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 140751984590874) (lf 8389500973) (lf 8389500973)) (lf 3342681))) (node (node (node (lf 1368199) (lf 963857187447488519) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 1135002771931103278) (lf 12550774955) (lf 12550774955)) (node (lf 16174948559) (lf 140750240202766) (lf 16174948559) (lf 16174948559)) (node (lf 2072821) (lf 936839988267057190) (lf 2072821) (lf 2072821))) (node (node (lf 7600842271574581174406) (lf 16912523388) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703057) (lf 9298086856935755857978) (lf 7583703057) (lf 7583703057)) (node (lf 8389369933) (lf 936852086518841364) (lf 8389369933) (lf 8389369933)) (node (lf 140754603065534) (lf 140753059151976) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 5972959257) (lf 622620) (lf 5972959257) (lf 5972959257)) (node (lf 103916332548268) (lf 6789068428839538032652) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870067985174806694) (lf 936831192174034966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391789)) (node (node (lf 11208532131) (lf 139648580960286) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1153029266142167052) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1153018272367902752) (lf 7449927727) (lf 7449927727)) (lf 3211625))) (node (node (node (lf 1187973) (lf 94566926090284) (lf 1187973) (lf 1187973)) (node (lf 103915460059301) (lf 131953475846196) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973254165) (lf 5903633724897170210836) (lf 5973254165) (lf 5973254165)) (node (lf 17249001705) (lf 936853187909517360) (lf 17249001705) (lf 17249001705))) (node (node (lf 14026940559) (lf 131950321729612) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 8412679181188222074958) (lf 12550840499) (lf 12550840499)) (node (lf 14832771233) (lf 936830092662407188) (lf 14832771233) (lf 14832771233)) (node (lf 3383707) (lf 8117504248913009967172) (lf 3383707) (lf 3383707))) (node (node (lf 10404098780955983101962) (lf 126450682920988) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 21475229728) (lf 720652908340920332) (lf 21475229728) (lf 21475229728)) (node (lf 16175145161) (lf 990879885126008858) (lf 16175145161) (lf 16175145161)) (lf 3473723)) (node (node (lf 125906229436579) (lf 8855364983772758523934) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663115) (lf 7674512145478718750734) (lf 1663115) (lf 1663115)) (node (lf 62129856913489) (lf 104464342827040) (lf 62129856913489) (lf 62129856913489)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 11543347244) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784527) (lf 990869989521309710) (lf 52232238784527) (lf 52232238784527)) (node (lf 974965) (lf 846773497975144484) (lf 974965) (lf 974965))) (node (node (lf 909820592747806859) (lf 1080959577006932014) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189349415) (lf 16107044940) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 855771900062990356) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760108089528) (lf 104466222612536) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 3557007381) (lf 783713199668314140) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 9372081021903331885156) (lf 134702322458773) (lf 134702322458773)) (node (lf 107598678076773038304280644) (lf 7674566193072293806102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 1153042464845299792) (lf 3277077) (lf 3277077))) (node (node (lf 18144022421519) (lf 1144040757645852700) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687948871) (lf 720652912501719052) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 114361960628250) (lf 1859755) (lf 1859755)) (lf 3211601))) (node (node (node (lf 303109) (lf 131948911755269) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 9372026947921477763116) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416656526) (lf 7305703364793423233038) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023635) (lf 1153042461892509732) (lf 2023635) (lf 2023635))) (node (node (lf 81605370651179753903570950) (lf 13825064967) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131404458745999) (lf 139653278580836) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384921) (lf 7674638249566820237332) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204256956) (lf 990899682778251332) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 963853893275631750) (lf 1035922479140667420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414197357163397146) (lf 17181728958) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 108203214782563847118798886) (lf 936852086653059094) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321)) (node (node (lf 104464276177038) (lf 9371729702649489375262) (lf 104464276177038) (lf 104464276177038)) (node (lf 4899528773) (lf 8117396131735627300876) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 17180639258) (lf 16175177901) (lf 16175177901)) (lf 3342687))) (node (node (node (lf 204805) (lf 1080950779503951877) (lf 204805) (lf 204805)) (node (lf 11745452171) (lf 8855364992568851546158) (lf 11745452171) (lf 11745452171)) (node (lf 16174948497) (lf 1153029266276384782) (lf 16174948497) (lf 16174948497)) (node (lf 16980549813) (lf 8560118009296671146032) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849681) (lf 963883575726948428) (lf 132503030849681) (lf 132503030849681)) (node (lf 2072797) (lf 1044938477575929876) (lf 2072797) (lf 2072797)) (node (lf 2105599) (lf 990906279982235728) (lf 2105599) (lf 2105599))) (node (node (lf 12416393367) (lf 15435874332) (lf 12416393367) (lf 12416393367)) (node (lf 105015911243935) (lf 7674512144379207122956) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454227497) (lf 990874387702579222) (lf 62129454227497) (lf 62129454227497)) (lf 3359023)) (node (node (lf 12013854883) (lf 8412553054010376405022) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 1153035863212032012) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 8117396142730743578656) (lf 16175194343) (lf 16175194343)) (lf 3359083))) (node (node (node (lf 1253521) (lf 1026915279751708677) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 1080962874132234292) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200349672228290580) (lf 720657306387431444) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577798329) (lf 7305793455477668479024) (lf 16577798329) (lf 16577798329))) (node (node (lf 11879587985) (lf 963883575726948359) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 9371909873022863589454) (lf 12550824083) (lf 12550824083)) (node (lf 17248755873) (lf 990873288190951444) (lf 17248755873) (lf 17248755873)) (node (lf 3260681) (lf 972885277960503364) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521691) (lf 963883575726948380) (lf 51129505521691) (lf 51129505521691)) (node (lf 4765294659) (lf 103363488464908) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 103365904564250) (lf 893027) (lf 893027)) (lf 3408193)) (node (node (lf 6641602578041397330052) (lf 8486466131094915432478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 51132458688525) (lf 5903633721598635327502) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992432) (lf 891800693458386976) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 95666437472284) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 126455380754476) (lf 3288670245) (lf 3288670245)) (node (lf 100949364581849158054887438) (lf 6493974567954688507918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 12080685108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328842871013457934) (lf 125358150811726) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804116066455) (lf 720657310548230164) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 936853188446388280) (lf 1007675) (lf 1007675))) (node (node (lf 98966046916740) (lf 86866519113756) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 1022405086275698708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130307766132901) (lf 846766899965755414) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227927) (lf 990910671586295896) (lf 3227927) (lf 3227927))) (node (node (lf 52228882915351) (lf 6420241643651337650206) (lf 52228882915351) (lf 52228882915351)) (node (lf 98531217821735768226848774) (lf 7674584201973245181964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194661) (lf 17181425690) (lf 7584194661) (lf 7584194661)) (lf 3424597))) (node (node (node (lf 1351813) (lf 139646903238684) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 126455514972206) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 7674674275065304383502) (lf 62127843434573) (lf 62127843434573)) (node (lf 1108019663920054450) (lf 792724800190939174) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 113810124972175) (lf 15301910628) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715618958) (lf 138554572243056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777817) (lf 846777894947979284) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902529118) (lf 140750777450566) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910037) (lf 11677319196) (lf 1677910037) (lf 1677910037)) (node (lf 104466222637234) (lf 855762003921321996) (lf 104466222637234) (lf 104466222637234)) (node (lf 135805324288199) (lf 972881983183716374) (lf 135805324288199) (lf 135805324288199)) (lf 3260709)) (node (node (lf 2214846481) (lf 9297969747952281223198) (lf 2214846481) (lf 2214846481)) (node (lf 5436416069) (lf 990895281510514700) (lf 5436416069) (lf 5436416069)) (node (lf 1135039063399366828) (lf 6789149504627947126816) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424613))) (node (node (node (lf 335889) (lf 1134993976442454046) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 8855401021365870575662) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 936826794127523854) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 891816092124102704) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 1135024762163740748) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69825364353055) (lf 104463537520660) (lf 69825364353055) (lf 69825364353055)) (node (lf 17249050865) (lf 120959030509660) (lf 17249050865) (lf 17249050865))) (node (node (lf 14563877013) (lf 102259682131996) (lf 14563877013) (lf 14563877013)) (node (lf 105015844126878) (lf 8559955859918876213260) (lf 105015844126878) (lf 105015844126878)) (node (lf 132506789404901) (lf 1153049058022850582) (lf 132506789404901) (lf 132506789404901)) (lf 3424565)) (node (node (lf 55528894275619) (lf 1026907583170576414) (lf 55528894275619) (lf 55528894275619)) (node (lf 8560262142083443769540) (lf 990868890144440332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 972880884343177248) (lf 17114718439) (lf 17114718439)) (lf 3285391))) (node (node (node (lf 1646745) (lf 1080958476085460997) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 9371981916323250487348) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262711091220) (lf 103364025335828) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 17248985273) (lf 1153029268558086192) (lf 17248985273) (lf 17248985273))) (node (node (lf 1204243) (lf 1080981567373705302) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9371981930616901648462) (lf 31339638464533) (lf 31339638464533)) (node (lf 140752254075040) (lf 1153049057888632852) (lf 140752254075040) (lf 140752254075040)) (node (lf 3195149) (lf 1153042464039993412) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 1144027563506122780) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 990868890009681932) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 140749299908634) (lf 909387) (lf 909387)) (lf 3162439)) (node (node (lf 56628003282983) (lf 8486529181489698734110) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162573) (lf 7305586271203111387150) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507191877809) (lf 1153035864554209312) (lf 132507191877809) (lf 132507191877809)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p26527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41c431a900511a901964678d6100824134032801b00e6082c8379078a0fb169c3218fe6a0f700f401f86531ec141e645f86431e8941de037803d007600fc039889f108a194c1778321068e0b744358825058a06ec83acd63192205e45c450738bb6113c21c50718c8e3d1645f88c30b4e3f9a6b0d05711a91a9e34d86a6991f090c7a24b879ac22e1c0bc8c8ea0df158c332905884db09b42cd506da0ce07f4161829ca0d7328c5cd81791ae941a62ed844f0c21419e2b185d70c193ea635287699f521da2769cee50a2a3b4a832c7e70f21359e8328b8d02f2359a832c17302fe2dda831c8090dda0daa7f3c69b1fce1a9282fc1e120bd1f0634f824306651d863e087e70ec1418601d803f05a6092c146505f8c96141c2d582c5047e146413187bf0fee1d42828c2c520a141762c986108eaf20343ab5041a082018a82dc2a5055a0d12052c06320820292365c5d90d9532a601e803f022e0d5465450598bae152a82bc663200941567b58774a0a7176c227860aa0a308fc14e504f8cce12d4347504d8a1641323e4c7c90fee1e3a826c6510ad2149a825c7e70f811e662e585348deb1fd437a8062888f111c3cc8062a0931efc3fb8802a08f1e9c38dc7f90e35411625f8082a05f058481747ed90021fb43155035838640d438f47138ff61c4a821c063013e410681986f29f3b040409446ff9f3a1bfa81fc3af087540f625f903b88ae020a81cc2eb14e11fbe3fb87ef0c551ea63fa87a8a06f1ccc383c7f90e0d40d63fa87369f5f19842478faf0a691e5e3cb90338ff61bfa818c163205f03dc041502d81f2020a3ccc6f50fea1e6239ec7f50e79242e484890b01053cde79b836aa0570594041502985a6177415e502782860544248502588be0dfc1d546a98c6e130a1acc5af0d5109162f3835883c7090412281e2a0471fdc3d1502182ca08e407d80828ee31dec3b8501f8fce1f2a80ec2c5053d1da640587690d831a7436086230665406e7b587fca033132c31b86d09f7b16947de50178cba172c35f50158b2a18ec2645013872e14d2808c5530bed403e1ab8340a01b05dc0c08c80a01702741c4840aa0130b141b74f2f8e661c9e3fc87268def1bdc031425b8b32096412d8f2e8ecf1ed43b350078fb6161a802c5d90d91400e31884c2a00319ac3644fff872e3c327fec69b0cbe1b0a7ebc63d05ea0bdc3ffcfd709951b9e37387fe9ff710fc2fd4ff9818e10da1b9c32506e53fde1f78f671fe91b1634e86c49feb096c1a14ff38ba21b127f8c5d90d9d3fbe3ff88010eed3fb62ed8f8885c70d1431e84c485bf0b8c03c82de9fd71914254c5ad0d45128e254863709453fa61f583e700611a8e34e86a31fcf3ed47f2c69d0cba172c3604fe38a1214e27f0c50d0bc20ea4336854e9fbf16b4356c6450d590d661ac86ca9fbb08c411585288faf1434288820c8ddf1bbc3eb85869fb71aac7ecc5870ffa20343eb4fd787de0fb40184fd5869616f41454fd3859617da7e8cfb310213f3e287851100613f3632f84d90d7d3f2e40287898fce1e227e4c5a5087e0f8c04e84089f8f17dc7e2c7ff10021f8a7e1cf350fc13ec62d28fb10bee1d5c40687e09f8317147dfc69d0d813ef616585fa9f77031c12a835705793ee612a82bc9f6f142c2dd8f889f6b3ea44054fa78d3a08fc7d34fb38fee1f227d8c23f058e0a723ecc7d90b0d3ebe3e587e70f493eb607982e49f4f0b143638fa705393eae22e848e8d7f1a7435f4fa9901a1ff23adc7e70eb53e9e3ad87e710253e9606880cf004a01dc09a4fa38416178c1074fa1809e082c2f18f749f3f018c3b286f78fbe1bda191c03f0456073c0fd4319863218cc1914f9d8ff61cd27cdc45f09893e6608581090c7d3e5e177833c9f2b00f432981209f2700f40ae80829f07150c1e88f829f2314342a2859a863b196418e4f8f839e07e27c6c65306393e2e18e8521071d3e26127859a9eff092c7bf40ab80760a140554f83809e3e0a7c3c04f045e020a7c2c35f0bce0d8a7c1c20f005e0eba7c0c16103913dfe2f182ba9efb01441e880829c1f383c2f98dfe9ef7194c1904f7986160cba7bbc0f10391029e01d80a68e771fec39d4f758456013c0e7820e9ee7013c11682109ee30044004800100c60e64378877f8ff21dfa7a3c3db01051f76322869d0cbe11743b6c76d0d561ff437787690fd60ccc2c1862a8edb15dc2bd862b06661fbc3fb876c8f0f041c08f46e989a20e24324809d0a0e146c3df86e90ea21e1c2c2cf470b0a102a375c78b0b0e1bac3ee4f6f8bd210ea25cc667097212827b6c45f1e7e132c1f683ac9ed720343b44f6987c610227b3c63d09953d9612c825b1e5b3cb42654bbb9d562eec1fd8eac9ec70d4c7594f478b623d1a7a1c5070c9616ac7a14f6185de0c827afc09903ba0a427aec50b0a4d3d6e2c686ba9eb31c7c3fa870a9eaf090419b4779902e0dbc376c6ed0ef13d561ea868e9ea71aa42bd83329ea3117c7a7c3e909853d361f484ca9e97191c2d786a49e93203c3b5c8010ed53d1e04e82669e8b0bac1994f4383c2146a7a0c3891d6d1e5638387f90f293cfe1f48f3d88be132a79dc69d0ba608fc3608587101e1f6640087d89e730de41e58651071d3cde3ba8f35901a202a799c6eb1029062604e81889e63117c2614f2f89923cb6232846700613cae03b807d05cd) (q (ReplayFast.packedGroup 6 0x288479d83e3154608fc26e87f310261d6c2e78437016240727cec8cb024a16247c5c64f1ef3135c35a40a580660292654c2fb19513db60208f8a8edb1a6c3b64f538d363d4a7abc04b2139323e034907696ff007c81f480d8a123eba400c45520791fee1638fb08a4f142c29347f98cc2404a3fbc5d31f4d1fd60288f6c8dd316c437447938a121e4a3f9c69d2111125631b84948fe306045bf47eb8d3e323a3f3c0451f391e6628487988fcb08e481741e3806e078a3efc69f1ead0d6634d83588fab055c19747d1809a3e923e3c2351ef10cde34f83368a2f141c28b4119806a046229ac5090a69079601b81e483cf00dc0f3438b80720e2a051c0330145027e019809e814300cc050412b808a04aa094c0450251049e0228126816b010c05a40b9808602e205bc043016d0806023820083d300dc0f44203808e080a1cdc04907350e76024839c873301241cc439f80920e7a361c69d0d8514de28485368e9f20043a7479d90021e723dec8010f791be640686f88f7320343e347478fbe1d1a39fc7df0e7d1c0e3ef87028f071f7c3e8470d8fbe1c323c0c7df0f051d163fa87448e3f1fd438f47158fea1c523bdc7f50f011d563bd87548f431ee43d0478b8f721e2a398c7b90e611cbe3dc872e8fa71f9c80347bf8fce1f923afc7f70ebd1e7e3fb879e8f6f1fdc3df47738ee61eda3dac7730fa91ebe3b987ae8f371dcc3cd47858ee61e12124c7b504911df63da87d28ebb1ed43ae47498f6a1d223a0c7b50e811b8e3fd86e28e971fec3be47298ff61ca23a1c7f90e8518ae3f9862a8df71fc431546f98fd618aa124c74b0491018e37d80628de71be403146f18de6018a372c6f100c5005637280148dc71b8c00a4fcd8d3a3fca199c69f06650cd634f83348d571a6c35545198a0e146228dc5070a353eee0259090964716dc5914fa38a1a41627d0c05120493e3e12590289f0708ac7d04f4b809e3e8a79cc50b1fb939361278fd4918b17a47dd480b8ba23f323edc22b1f1d1f5e1188f82815703d4055420b809e082a106c04f0419083e027820e8427013c10943af80a20eba1d9c05107650eb602883ac875701441d543b180a20ec2108c04f042107e601f81f8815b00ec05640a9807602a20edc51103b5047e01e811e823700f408d40cd80960332068c04b01a1153e286854e8f0f00f43c34135809a04d209bc04d026d04ee026813a8273013409c40cf8096033a064c04b0191032e02580ca815f00ec057411d807a0472099c04d0265048601e81208a53142c294452d8a1614b22a6c50d0a99152e286854a8a9314342a441f7807e07da0fdc03f03f50e36020838c872301041c8438f80820e3a1c9c04107251f2e34d8f4a8a57142c295452f8a1614ba3d2c04b21251e8e2d9904c8f2316dc8304587809e1f5a1f9c0411e7104960928aad07e6272c56084dd086b0d9c7714425955a1a5c256845d091e1e943f38791084a0f8c54b43f3955a2ae44e585e507622a8c0ffc4db1ffd049655c8abf086a42848518139155a290456085090cc23f9440987e70f961e4c0ff85cf0a6a1e8c80988c7052e0fcc559856d0106034c4e588c9118a0d9c6a28edb024a427a1f9cfe510261f9c3ed880b101a1eec284869b0b4e190c28b86a30b0e0fcc54b47a386ce3b9229cc5ad152d10d655f87a3086a01e410890a11c9910d655c8aad0cc229042e785090d36272c85290a11582137484488130fce1f2c29c83951c9a084c01380c907d210d2726c3671c9942965208aad1572272c1d88aa3019e02cc1cb8c5c8f471e8c55f50a386ce39d23d1c5510d2e12b455c8533155a1984520869b1396428456084dd211220443fb87a31f55428633186c8a13f0ee4223509d8192024c84dc0950b35426603181190e261bca84bd09705920b2c509509794ce0b1451a5095875e143c1bf863e96c72d8c63781791a01118623084630061165e2cb8595012e3f3a799cde71d3a0da473547938b9614da363c69d0ba210843638f330f25424e0778427212302540654fa98a1614a434882351f51423e84784d909be27ea847c9f1211b137457a508b8ca215a434746998d32014425150898b9e19743634b2385b62c8a843cea906d23832842c65d0cbe2c22841c1ab0a054206627829b1c99149e3288f550a4d3326664836920ff35fc0ba8bae999333240b98d86a0f3199c25286310d2541de09784bb20ed40fe01483eb207d1a6633384a30d32129283bc667094612941e6869986fe0eb234bc6970c5a1a62838c3eb0186025a822c4bd20892dfe0b9817f16fd41be0ac81570d253ea6347869102ca0cba76cc4bf0a053b4e25d84a29ac335840c0818316b9358667b817f17bd33a66778bf1082a33a25f4cc4d1db2105476a4b3798122cec0bc8be89647176c2298610889b176c2b7844d0c152c7e269882496331a6c7d444958c62125434947538c86169c352c69b0d4918d6286906e80cb010482688bf119e35840328041209a18d401f80411c5e41e42b18ed28c6b010482690790a1a199431a42458cc60912365c7e70ea518d62ee85630a960a9c833406580ca1b2c59b8635200a0d82365c0650c6a14344678041209a00f401d907120f22354365835b20fe41dc421881f03762c7c58c8179164541de286907911aa0d6c83b507f80e201bc0e4507180ca14344678041209a) (ReplayFast.packedGroup 6 0x424e3239092a20b19747f28fd10f31440e121829ea2030f2c7d250ff855a03b416e50fd85de3ece1a18fb3067d43ee0af8120a1f33ed435650f785ee0d0a87acfb50d4d43ce07880aea1e3055409c50ef81d6033a876c1190e261c72875c5e10b35092607480ae802b092400a50e98ba61afa873c65706920bbc35b858d0685439611186f6a1c716a486550e180ee0b9286fc11708f94376327868ea1b71e5c05150d98b260d1286bc077023543562f0866d07521522869c5d30d89434632286a6a19f193c34950cd84960af2181c1e10605289e2d68a26a1970e2428d50c98d563ed4361433d8d9a1b3c31c833ca18f19b431f50a98bc242a2862c6510a99123e323848ea187198c36650c18cca153a531c5d314c542fe0a98132a17b07d42944a278b5e289a85dc2ef067d1fce2ea87f2a16b191c3534d3f832234fa82cc6f90ff93ebe37a870a99cf056409c49cb845e084219ec593067904964e586dd0249272e55f8125139619147d78631152e16b426786ab0ffa3cd467384c307d22a8c36b8ac11fab137c7e64ce78c622a5c26786450b5a1aac3fe8f350c5a13a467386d71582137c26e8aa3155a12841d48fe51571339e2748a97099e19142d686ab0ffa3cd436b8ac119ce3ff45564faf957e272c7ea90b515823ebc26f84dd20b13ebe7d790b5158242ec55686450d4e3ed47fe50bb8c8a3d445518a970b5a133c35587fd1e6a3f3285cc2830b3542de0aa8132a0b32ab47a88aa29fab2afc32281251396133482c84e9152e256440288090b5a412c37681bb216a2b041b686a3064a2ae43328fd50d2942d636b8124a16707d4858c5bb0a5d42be2f4859aa15b117423a507785de18fa7d9c25506cd3e5e2d386430d5512e61278f96824b272c09290a5158212e431686311f66137c26e8aa3155a17841f48f510752128427384309f6712e44ac8a970ca2194c5598a6f0712045c7808cfd072601fc7ca44b9824a429456089cb1f6612e27f9c1eb051512e609290a5158214343329077157e12e45568ff307d219147fe880f0dce41642634ff3824a143433284b9155a42945608aa31016203c37390771fe62afa855c1610105339e3288ab30c622a5c1c4865314de18b425284a107e625643c3811719cd3ece26f84dd1f662a8a83bca97024a199483b84d70d6a16e4559839307123bec26889588a9b19942a644b988be12d431f84a509721a4a854c3a908613f562b08fd50b522aca853c37d0719429633485df0d91421e2d786a49fab15442b08fd515653ce62a883950a9115362b085490a9a16242f18f39210e082a851cfb50d49427e2f18548a13b074c0fb5093822e11f435590918f42201a844c5bf0b35421e0e78528866b1a9480d8334a0ef12f42b2868ea0c306446a247d18462082a3c7c1d7041512e60868da2824b12e4092844b00fe01ec25e87d08973272c551878f09713f6e2c884ca89732a8c092807f157212e455683971e1a0f3c1d983cb1e4600b4780811b1bf311bc67e44b9824a12cc22f807f00f612e41e687d18392140a34cc5b90caa1ad22b5ce051bf2122468e45278ad6149a160c255058110961f18fda824b1a6409287d11582418455f904d15660e4c2128a96a0c32ae480b880f0dce3fce32290591e4a3ebe26989588d33272c0928faf1559049609284b51e7e1a626d1c15702651f465568ab913963e9c8178aa3076229041cb80b318b61f4406780eb1a9a37dc0c88da28d33199c34c815702663fcc01683aca07b08f42b94fdd84720cba25dc15d0239108e1758334824b272c09284bb1fba108c55684dd1f4e2b027ffd0871d253f7655c812508462ab433084bb097e3e9c34b8f23158215442e590171026407c29a84891aba05540a98e0d19fa36dc0b989589f6316a47d844bb824a272c25d84231ffd12ee551807709b6137c5568ac108be12dc33584a502aa1164281448f8b5e1aaa211c66700fa12ec34b8fdd0d25049655c88cb118e272c092902f158240f455684dd1ffe405c2f483e908ba123c1ca8431084611440415059899a14e4355504d8caa16e47bc503f8b161ad281ec667096a1fd47f9502f8bce4282247c6611026204480f90230f32123c814c551095a1a5a7ffcaa315722ab41d88ffea04b145c23a87a10f853e762d686aa824b272c0928f9d15463e9c56084dd1f673cfc5564f9d93961e3e26d84df155a2b042f2d0010b223cf2092c1250869108e54b83e908460e4c559842587123c02211c6510ada1a4434b863709ce130a092c12514822ae44e586630bca3e745568661087a173c059839708461e3c7d985350aa21092803c5910d91049609285e5200d3f6e34d82431fb5404e32786908bcb19ac25a86c91fe641e42f283ad005a04ca803c1251572272c560843509be2a8c1f4845f0986133426b8abf1fd62a5a7f9c4a30942118c0994fdd8ca215ca7eac6491f630e2428b4125955a272c0928faf89ba136c5608aa31f4f198c79d4125824a10d43318aad14822ae44e586c90bca0ec455183970166316c406c0ed019d1fce11f87d28867164421941259196049440687f29f4b0de41d7480d955a272c32786630d261a4440684db1f3920362a88ab9148212b455685cf08ba20341cb8f9d95463cee2f286c88fe73e7452089cb15822ab455c88cb024a1984284864f1ef2162c2ce85bd152e))) (q (q (ReplayFast.packedGroup 6 0x48868b08c32a43f12341cc4865832a35da431c86510c6020a90ec4f71cd5486e10d82171ca60c3c70b51478092451a90cc0190042020a0e9c1d305f1484e909811aa42f3e6408d431186220c2431f5215823a484e7ca8f98a423199c33283aea41f1144822520d8bc2152a047c08f0122166a905c417033602da89fc3d7227d46c611591b0a413105405b5207833a0a6c05a5205833a4462901c27d05bd028e04383fb014547162db91c4a1b700ec0788082888b0efc06d83fb010e436c222442b884e10ac2cd435d86ba082a900c2410d81195e1a68656a3ff0df41c8442d8b66414a158c42d085e166a152c2a50562166a8fec489025109a608182ff02310986130857b04d1148e2918322a3f700bc0fd50e5806e051402283c921c947e60a08105032240d409351f7805203328fac15f023547ce1068027019147c63008458a3df024c15280cc9e8f03ec7a351ed8552083401380cca3d70f6c22c51e980720f0437b51e787a60e328f2c08b0169478e18991bea3c30a2c14880f30151477e11c87d4a37b18ec7a6512181ae4482317c5bd0c5e46f436e86b6a3bb04fc0808126a3b700fc01d8290a3b3022404f415382a6041c08d51d786ba1b428eac0ed055a0b928e9c01f00ce02a28e8c08d01991bfe06e80890dfd46f631785bd237a3de28e7c0d50ded1bfe04f86ff0385473601280a8a397050409451c98152009408e51c7817e10da812c5a9071240928e2c2db0c212086192836a903f207c4108082a3870f4c1c751c185b208f430651bf82ba04828dec6b1202946e611a828ca36f0b4c1b0513985a6183285ec5950c76132a636c23d065d319603f807d0ae5310e32c90bc893f011424f8c06986316242c682bc985b075c17c4bf38b763d72452c1592271127e24f804918ba22941f98c56914b30b45f9804918ba229424c846f18c930b624f86530f0d2c761bc838e914b2294632804918ba011c61887d7163a46e409b4b1d893e041c5f9804918ba0fcc2378c56914b012462e804718621f5c636849f02b204dc083865307e61a143288bf318ae310c1918c2d05fe1454452449f808e30c40248c5d163a127c0ac8499079e04dc01691630a8e0eba627c3e9086d127e24f8c29008e30c40248c5d2366011c618804918ba2c74627802d00560434107849d01020eba627c155026606a4627449f8092317458e91bd093a46dc0248c5d008e46cc618449d893a127c31f51bd808e30c48de804918ba075c8d9820ea37b08b41178c3d06d2310a8ddc7350e2604628dbc0471862012462e87d7236e46e60ab8696a36f04dc3eb802b0d2e08bc10751b5820e054c09b51b38a86151c34751b1839e07da3e8c54f0fa215228d7c6730cfe18fa2ffc6050bfe166a8d6c04d009606da8d5cfd720af0d147b2c5991ec91b6636c9056a3530e2428b478b8daa1e2a8d3c5d70ac6182a7d4c6510ad23ea230ac70d0e59184e30a85890c251fe628487f8a34b055409a51a3a10e3f147e951a182ae04e28cfc6630dae1b328cec6d70d91466e40287bf0be9428e8518fbea2ef07ac8bb5199875219b425051978d5646568b987fca3273cf42cc8344a323428c35f4df99e0237e4791518f87d210c28c6c701013d462e16f82cb1cd546267df85810665461e16582629fa716947e95001838a12dc281478b8bb2400235cc4d70d710fde1fb82648df71f4c37d45178a2e100c3c587c29eab0e4c1eb8f54a30b0f5c1c951838ac21a528c0c397101613644099065083945fe37085b30ad214a41878696a0ab41541b547e98f161fa28bec2cb06d545ee1208332a2f3168426986ac8ef30b2c0dd87791f7d45de1778f610636057408d51758b421ab23dec7bd0fc545ce79a8fbea2e3154c28b516f8c6e1a528b6cfc30d7d45ae22f863ea17b16ec85e478f8ace1e3c2a75169821a043c89ac6812269441e0be819d226104b60158025025a441a8b3cf9922b1459609b9163821e043431f5161811a457e07480a8a18343042b9515d85e20cba8adc2f504b20d0a8acc15b02351d0e38d8743024e08040c782950191455e01980e10dc914fe29f8497075d455630085fd0b353536187811c8f0b196429744398f0a1c92219c43308711d7602480451a990b46379875d05a1454e1ed83d9010201fc19786530d1d438603e90e08027049c0098200a2a30b9411c823b0d2d453e1e883b0a29b179c1ae86ce9e5317cc794514b88be12828a4d0fb0236194c7cc4fc78b423f1a8a3c3bd0de9451604082e4a28716848a0c6470d491aee2c585990515195e2de86570d7544fe292838ea27b074c0fd4317846e00ac7cc83170a4607ea89dc22b041544e624c8136a26f194429451358cea18fa899c70d0f6544c604380b7014244be81987088173021c05c512d820a05bc094871f0e551486290838e8dfb05bc39386fca257023407480ca8d833cd47b586c0a2531ddc3ba876b1e6a1b023b7c69f224e1f4c3b788130d81449e30f8627224b3efc7a4cf490665448e07a80a89f8f3f1c3555121832e050488c81050e161c7c0944447878a0394223511f86c2031c1b1511d8aea3efa311c6230665446e06c80d71b8d446604580b6a22f039406d8c1e995700d401c8037195544561598366a227176c21b51118de61df42ae510f88be1292886c5af2217191435251098ee61c92883c4610949) (ReplayFast.packedGroup 6 0x28c73482031cc20f1c0878dc301ca02ac72f83cf0e3232cc01a8217005a10ac1d5840f0716349c0ac8d7724320ad46198043247e3ebc88c438b806a085c73380e5071510ae07284991a4e0e2c73342b59b8603946598035042e02fc733886510360ad21c5c04503320ad637b87390385080e65980ab1cbe0f3c01684e71cca0e342398e5c8157043c6e18719014639a46598035042e0e2c73083d90156349c0ac8d772432034c077914718661c2c91f91190836399a055c0251966043c6e1838b1cc245a41ec8719014639a410b80ff004200640158b292442495c06980dd01ae020c5d3812718660594391871d1ca61d24389811905f60bfc70b80ab03ee09c421591d1052a13cc15a820289e70f6422c84f30c19495e0878dc3244232cc0518e69077a012438c8035042e03fc924c6e5248b1c6c093516982fe448c5d342039c7a14cc101474b9cd619f633e867122c50e2e0878dc3005a45a403f8077247632cc01a8049014639a41de82170e320394378874b004a0e2a8b4ccb3006a01240518e69077a085c38c810f1b860394378874b004a45a490c83d51cba0e2e1bb92450716012410b80a31cd20ef438c8cb3006a039437b871701fe009401585130a2a385c0fd82fb023205fc92151698092085c0518e69077a1c646598035021e370c07286e50e36451c39b807b22d2349c92481bb24361f9a924cdc3038648860cc8e66a2d3043c6e187191966181c6bb8317862e070a087ce6722d2397c0878d27008a028c734831d1cc20f1c0b18719196600d410b848d082648841ea8e5d06ee0e643bf92478dca455c1c3c0db070d4886209848d008a085c010801921b6020c5d380d301d6455c7b88c330e0e068c9045169821e349c02280a31cd20c7473083c702c61c6410b802100320f3c86d8083174e034c075915718661c1c0438e670346105c05b5041833a05ba087c10f09d613123b3c1790112038482092388e3332cc09f814b0292349c73187191ca50c761ec831c8e332ca492440a3996600b40518e6308de3974149c3d70719028e14980a31c2e32cc594871922d2349a38cc21701fe04fc3468e5305fe046438c876706513df61ee854c852732cc1498dc31edb05cc6bb429399663db46bb4289851216341494f6d804a493a303c0211aee05cc0bc8dc3174e055486d44b7a3fa103c20a8606862739840709242814700b40518312870f48845d340a39966028c2378e62862f065473340a38146349c5949168814732cc10b8025003200b409f83171cbe0f447b68e5d01460f041df8e631cc2399c18e8dc3070e3df493087230e9212dc6198429075a03342988543052a080c71e44b7827e0f047318019077e398473383d1063a370c1c38f7d24c21c843868061096e103c9028d76896f00647be83d1005a12da1c3c199077e3984030813f01de03d46198ba702fe021c1c3873503850e1e0bf806120660e1c050431d82c603e490c40a3862e397c7b68e5d07a232cc09f8045006a085c010802b248e495c03b80d30dca1bd438d87010d1a49746e190db01f203ac5d38e611866028c12e81f703f20bcc18e5257827e011401a8217003200b47be92610e42495c37b526182c6370c92ec0ff1cce0664093525782c6370c1e880e501ae39846198429096f12dc1d552479cc63db49358e5c9edb00b489f4607831e491a18bc31707760edc7318f6d1cb90c5e659813f006a0c5c7318f6d1cba181c90dc48d1ccd181e1bb83dd008a085c07f8021003204ac39087810dee0e64069840f0106058c6e180e51cc247ac3038e6a9edb0f74015802d0a4a07ec179868d1ed90c5e0169260862744fc72e4217842e394c1148e690442385c10d8e3d042a00ac594831324ae0c5a189c2171ca6086c71e821500560c4c1074f599eb2049a189c2171ca6088470b82291cd200ac10a83130ac207ea2a6c16321b50c4e10b82f31f19085e016821705e615341898cb324ce0c8489f8e5d08de1a3473143138a9a085c179821500562ca40858313243618fc71e92578a82083a2a6d25d042a00ac7349265043a38f4332820e842f497410a802b24ce085c7348223043a385c71e81fb0a9a083a10bd26724ba0854015802d16521a3473192570a9a083c71e82171c2e44fc72e926924d711bc65952698cee3e6292bc215005600b459481fb1c2e085c71e820f0a823e64659846f24ad499e92e802b0c5a1a0c932c2151cd2087471e820f1e96152292ec2150056497473482231c2e4994328865303f5499610a802b24ba39a410e8e3d041e19945948f9919664994928d2511cc5499693183cb24bd498e016923ca4bb0854015802d165219dc341868d24ba3e647318e3d1966085c70b9261a27e497e2378e5ca4bb150c10751bba376070a92dc4871ccd49660bc9236a4af397492ac3d7071d494e1e883aea4a31a2c735524f82f2492c5d3524d804200641e9902ca49703c405445238ca6148a924c6790d0a458a923c0cb186549161fd924381522e9a920c20f1c7948fe0c98d76a47b11bc91dc38d1cb90de61bc913387960e32271c0db082e02dc89984e2a47303841fd80a0a46f0224050523587720e6281ac141032240d40945233847a020a918c22f065d48be06a83fb082e44c2916c08701aa02da915c5690b661832914d1630269489e36a8ff0a44b0f3c1d55223832e)) (q (ReplayFast.packedGroup 6 0x43e6318f11082a3c2a085c16f0e4e1c42055c3bf06ee104c90f40a786f210ca051cb290146349c053874b1cc5029e0518d27020e043c65940a39652028c09f8143028a32cc72983171cc5028e0858e63014619c473540a38626394c051810b1cc601e410b80ff004a2ca40538231046e1a0471e8e171f3207346598d7705fe0ca43b1871b0e86049c0ce8c32814f02ac24080a3010200b47348387056a08ac70b838b015612041898e69070e028c0168081056a08ac1cd80611aee385c1d785311ca601e410b8025165215643e787130e760c747cc8cb305fe09a40f4817904ba029c5d3439b805a028c0408e6907360f0c91d439b814600b404080ab09020e1c15a822b1c2e00dc1d785311cd2011410b86f30efa15641c5c5130a2a0e3c72e43878156486c72f431d814601f409186310c66194c09081108627042c92842b5875648341d7410ba4b602aa069c087021502ae06980ab1b8613e4735410f81460204931410b81aa0282069ce6101a604fc0a181451966394c7318b29062d034e016810f1966042408580d3008a028c03c821701fe009418e81290e360c4a138c2710b35079e1bb9234821f00d402280a3042e00b41c3873f056a043c37b8e5d078e39a41188237047a38f470b8e53039a0bfc0f3851324a90e1e39087e7063b063c0558dc30146080e03e8079039102ae6bb80ab01ba2e9c0518079239902ae07f80ab2069043e01c83bf0ded02ae0518079004a05d492140a38146041c6bb8d270156370c0c88141021e398418e8c330116080c731838701ea2e9c0ba838b1cbe486c896438b8156370c0518d77021e39841018e63070e03d45d3817507160c7461981071a4e008400c802d0736120490783aa8737022c0a081912259080e1c580ab1b860c7461980d7021e398405181071a4e05046bb8191008a085c07f802d0406397c8f38e5d00720f048f486e50e421c1c25b42038156370c18e8c3301ae028c0838d27028235dc0c88045042e03fc8fe872123d2080c72e438b8156370c18e8c3301ae043c73080a3020e349c0a08d770322011410b80ff079a0f641e98e5f1cc639748fe91e90e410c760878e6101de0c748b08ba6863b028c0838d270156370c0a08d77032203740ba831d03850e1e010801902be0f64041431d8406397401c80a3020e349c0558dc30282011410b87370e721bd48f483b51cc6057c90c4203821e398401691e6821f02ac6e180a3020e349c6bb810b0212085c07f8025005a034c1018ba722be043c003831d1cd200b405181090216034c0558dc301ca041c6938d77032200ac61985211cbe0e1c20a870b0ef60e2c1cd4521821e00e472e802d2265043e01680a30212042c06980ab1b8603940838d27028235dc0c88045042e03fc59486e50e0e1c6c09484810a42397c0878c332232103c1d583b300fe1994909410f8146041c69380ab1b860504022802d0212042c06980e5042e1b942908e5f01fe35dc1018ba700420064074810f1cc6057c1e78082821f03fc10b80a31aee041c69380ab1b8600b4084810b01a6050402280e50dca064438d810e8a43028c0838d2701fe02ac6e181411aee064438d921b02510e1e0459208863b00b405181090216034c0558dc301ca041c6938141008a085c1c3831d0dc90e1e0168039006e397489f8e16863b03fc0518d77020e349c0558dc30282064492240d3876a0f1c1dc8e6901a6397a101c175011200cc072814103220114372872702dd034e59483bf078a397418e8e628157028c0858109004200b4594815b01563984101921921b62e9c06983c7077e0f141dc8e691cba398c72f831d8a4214fc31f40d39aee041c69380eb18660674044803301a6011410b83871cbe1054904831d0e16399437a814509d6398a25bd1190252103c24083aa870f00cc0838d27008a35dc0858109042e00b45948e67082e481438586f50286394c8f192110c7d0c761fe9106862f19e43428f988407080c90e8e628407080c72f83cb1cba11ac73284f11cd5080e05181071a4e05141da807b015639846bb80ff004a00ac24482031cba0f5c73483170efe1c6c8fe818f033a30cc1c580cb081e0e7a18bc1071a4e05141da807b008a085c0128313a2ae490a101c1071a4e12240a283b500f603fc012837704061dfc38d84b70731080e01c81071a4e05140228217248d02ae051815b063a49347318e5d08d60e1a051c203062e05540558e63196611bc72e80a30092010c72f8c33079603ac90c40a3996602ac731802d014601ec91e40a3996603fc01282031aee0c5c0558e63249e1c640518e690792085c18980350dee1c5c08c82fb0de240cc01580a9174e022404f825d03ee385c17f87d51ca50c5e18980a31cd202ac73187191966370c92f8d7702e600d410b92630796397c8a38737062d13ce07a91cc8627080c0558e63196600b42378e5d0626370c07284f28627034c0128155249a0c4a392c3cd08520eaa303c6f70f5612c2279ce6107a648f2215c6650a910e2e298853324810e1e2778e64856b03841c342039a4e0ad41018e67033e35da15ac0a31cd202ac73187190e4a1ebc7338487079212c2101cd270156398c38c80ff021f496c09440ab8e32028c7348cb3006a085c07f810f1b8602ac72f83cf0406398407283c7056a181c0bf8d27174e01149119248856b) (ReplayFast.packedGroup 6 0x154421f8169250e28b20b4c3e91e9a4a6c2634015a47a19142d091030d56202437686d7253a00541b781b902d2257200ac6d7253a257400a81b902d306ec4e7835723fa23548d54015a47a1b5c881929d0b421914355880520962574403872f10121bb41619243059e0b3414a824f04ba200c3af87bf0f121a6c1b6854b022e0c9c0c3818d11a6235c46a88d90132026c7eb91e7139e05a40ef8ab70a1616ec936828d154e07742e3843f07c60c14290862705da0e1400a87d283bf3ec42aa90cb03be4a5c37883e50dc5152e12788ad115e3f5c1a2854b14fa142c32885bb24da29ec2e3843f0bea14842a883831eb9152e7d883890aa615442f9840314fe14841f086650bc6152c53d84c7056613b4627529da2061b5c522923d0c8a168435588090dda20143df86d7059217241cd836b0bf61544192843f154e0fa47a684c70c624a6e31b84e90d290a86023804305414a6631986390d29440e91e86d71f3f133c269897498cf067463344258b5a175421241c189a619142d086a510121bb43fe8f6b10061e7c40287bf0eb6090c164915f0b92440c1cd833306de0dac2fd804301ae08a431481c1078e49fc7cf83289f5f44640a68faea52f3ec41c4840b080605d494ac5f306dd1ffe12082cb0fbe1ffc8f75293809e01442a752918b320a323a3c2010e8e1c82947c2c90b920cdc881819306dd4a362fd84110fa54a2e0ee81daa513020410649a393460b144d95287847e49423cbc79708854a160e7820ca2fb421c7f7917ca5074a0c27884ed1bf94a0e78a84f91c0d4a060818118a1db43b409351bb8206051c8dd527f806a00e423e4faf878e3eba1b9c11302fe0dcc18f527d80ee473293dcf99023d49e61f484c6a4ef095c1298030a4eb10fc290527387d23fe23dec6490b461ef47d852718aa639a219bc243066d02f605e80fca4df14242e687d2a4cb171c932526d8bd20fa42cd526b8f0a0c7c1c1811308f949a62f48430a4cf1b2c1325265887e17d282ac24305924154199517b85e245ea931c5df0cd2152a8bdc24d22f548ee28585bb1eb248ec92d526184a608240ed525f807e00ec14440239eb2496c0208023005200bc1f68f2ca4bb0fc42fd42938f0a0a4c294437d86fa0a4a92dcf590526310a92bc5a30b3e2b9292ac1bb06dd494604e85b104c9493e1f1840a9bc3334c5df817f1bc149366e68d63033e3442924c5b10fa5491e11c82dca47b1b5c91e5245830a378269ccabf0592290a623ca07059226d25fdcc471a72066c5fd4c478332065c6235243849e0bbc1a3834289730d1c25c4ffb8b8e3fea920cf652481406626284c70c7a16641a14d7b868a164c2cc9018997318dc2654bad997235ec0bc8baca4833f5c1a1465789ae195a91fc08f01511ef63de85f68df31be43dd523d8dba2b0a91dc37b0b353d6e07980ae9b970dec1c84c919eb60d0a534ca69192206046e552238b9217da910c561243f19942a5521d83de00c25d3cba71b85486e1bd838c974f2e9c0ba8d76a433018c3cd8442a41719442b090c506f214b28f8c07b00fe07226e5cc9102f6358a648cc7b02ee3242534cdcb197205cc6bd4a3794d247c451b43a780a20e9c01846d18c7218f47ed86d0a4133cac903c0f7039129a616582c514d147f6026804b03690b8e1718599098d47c61648a14a3df169413251ed89ba3ff27fcc5e91ff1479e12a83570689478e7e986ef0fc147862db86109fe709347f951d18aa217da8c0c55103ba46028e0c2c30c2546062d386430a311ffe0ba836e85e718f417987fe873717241cd517f898a131c23383ef006145ee0f581da9ccb1ff42c08e64a0db41b431a5011859240427f6c5b707d23fb28b8c027049a47828b4c69709ea184a81dc4552075457e8a0901b0fd544ee175917a8f1f18e43c74447829e111a84ac051212914fe322853e896f168425b439b8b420e6a15fc19d057d40d6082903489c7022c27151338116481a37fc1750dfd42fe329917e825b01c40964107820e42fa898c5d12301449e2be91268ff717243fd4713809a1c4a892c0db2415446e0a291fc84a30fb4128511787b647c2883c0ed23d942ce2db91c0a15b03548984d2781e6349a84dc3d5071935360ae8d4c8ff317343fc40b981aa02e2831c4d306b1415e06d911aa05b039c88b4a278b42289a3c9c65d0f251f9e09f87e68f3319743cc502b81da47ba24fc043093d40161e58b1c9f0703a48e84f598cb242ca7abc1cf1f051f6e01f87da9e8f0b2483191428e6f0bcc39b4e659ed60cca731c1bb06d9397e04880a89ca70de42a44e3d8aea15ec8924e17847240aa693c23304ee0b9a594c15d165130ce07a80ae9653478c90b4865805604da40dc045028a1bd20f2c21d0a2a07340f247cf810201ec2f487af8bb60b923d5c0ed019a47bc84d47958bb6183c3b1c58b086d1d2e3ca84428e8716242c9828a8e7f199c255473b81de033239cc23b1e8d1cde17880308e3300bc0fc4717839e44ea389c15520591c4636a9004854b0a94379c0ed1ead14fe26790ac8a430f8c20144b78596421c24acfc50bf50e6e16485f6871718c431b8692870f128c333849509410c760ad81c8857f48140828f5885730afc2c982b8862f172414f431389b602cc6028c630912316a15ac1ed03b509a62cf917084a3119426442178c7a415a0f4c251012d)))) (q (q (ReplayFast.packedGroup 6 0x1b5c2f240138e3e1d1400946f381da1bcc3d780cea4cf04e4099866722c5495e32786b49a633a3465e846f1cfd29a60cf8d30823b02b40578f5b21e6009403b811d14d142be5c581851925161612a90ae8abf02742d986590abe3d74294838303ba1612859c2d9216549163229126a26705fc9225113889e444a271c1a109c5438e06c9132825b01a409650078c92438a801c65d250d3ec632292669c0f19247d846d38b42495a354c6d30d5135866b08e07193e06145cb46a989ae1aa435a90030c5a401a354c5890b161aa436445498cd21522966d2cd09a6133c4b552cd930e134456f4f858d923e1436652c780fe4b1a109c1d5042546662dc8a14a15302745e04f5188be0fa47a8919909ce42a2965c0ad07de3cf2964c0c71edd1bae1f186eaa58f01dc22c52c58ed61f027fdc5a31ff544e62db85dd22714b0e2e285f4a583168c51452bf8b5a169c4b652bd8a0e16a495dc69f0ba6090c3e952b9809a04bc81d52b78bd24ada7b4c09d0b623da295bc0c7057540fe26284c70c6240fa95ac44f0a0129662e98a5897632ec46e881751b014ace12582baa563162c2c8860c84d709ac13c859a94b3174452c52af8b8a17444f752ad8c7a076a955c2f3218d494611f82c724a1236632c88d8a55318dc36452a59c7a428a37ccfb108ba1be28cbc2430af9431e28690c6a0370e0c2905003a0061ad23f6c021254915f6199901b0d5515de3f685770afa465a953c5a10d554a96034811ca18f117c86350b3846a1d0c8594f3987c617d479c841ca547458c09d52a182ae04da94fc2430ddd4926120910d20360cca8e0c69f0482464e1f19248a23b3f5c8c947ed8d361fb43f7880f100644722d5c09d071216ac82587890d963ec420692510aa210f48e042bd8b320af237dc69d0a12172c37d46ef8baa0f8c37750b589a642d294ec593051d108621e8420a53716dc146447990061e7c23c511da23a1aaa94bc5b7051d4a1e2e58fe2a4ef0e441ef5107845a441a935c0eb0195499e2678f9ca4ab372c8ff84caa2134424270474da4021d3246cca1511b148f679a874ca44705cc668521d9866313a190c03f007a0c828fec5d107c61dba729c5d70abe394c7ae5015a30a0e4c1e9860a8c571a74315500f8ba63efa264d015201e13228c4c5c50b42428a893c4d30d4d18ae2c1862b0fde1dc440891888b07160c89350f58ba643d47df51d79d8e3aec2378cd8a37716bc851518d87a2128a8b7c22d05b945163769254a21f0bbc6bd510385923f1a876c07b2289432e7f7836c8047008c1a24d7b86b635ea807c46508ce49dc2cd4f5f87a60e4a738c101027e43b23e8c3a70fa115262ef8548972b0b249114a7f87aa0e4a375c6eb0a4128b616485c90bf52856020803f0a5d236690e82928ebf179c8eb40158dc2005239ec173237517be0e7828c87c316bc84382c5047e499c40243358bba0d9a193c3691b010c1611f82c524a1078e04780ac8383117c26582f3030f165431f4015802a1b5c5604023849e0d5200ac6d71536061c01183e1247a005426384ed0dae0f8c4ae8aa7038249cc52240238dae2a6c91e86d7002a061c01186450b421a943fe8f6b1f3e0cc435083510d362014193818f10061d7c3c48a2d142a078c4ae8a45156e29cc512833505d6045c12585bb08123d7c18241e38c8a168435288090dda1ff47b588050f12412c94b81e30bdd0dce46c8a24866b10f421f9273154d008e00a923d0c8a168435287fd1ed61b5c4028f9f10121bb43658789209625743ff833500462adc94b8a9a80471b5c0118a2485e70bc41794335802a48f432285a10d4a201436587fd1ed6202437686d712ba1ffc7cf865310061e7c3c4904b066a289431482e90e7a2adc1b98a9a8e7b194c2dd8c4303ea1a24935437385d218a48658fb107120774205840308fa17cc1b943278486172453d87d283c73ec41c481e30816100c21185f306d60dbc19386fe8bdf133c3c4904b0b42191434d85071f620e2420185ef0fa5078e12390cb1f620e242ab81e30816100c39e8441231929f639b863e91b33d6455b41878dae273c36b8a9b002a48f436b88d914fa0bac5398653030d236636b801506620d8c91e86a106a623642788ddb037625720c3c4cf0c8a168435288090dda201c3978805209629f4174895d037605ac7318187064a044c18f81dd03ea432c55b4a7d8c8a168419a816b12b929ee2c18627066528b689d8a72942b108c53948d9a47a133c36b801506620d8c32285a10d4a202437687fd1ed6289416587df06de39c40c88f2b1f3604e46a048af896a152e333910e86830d141a082ef06a90f96318916e870b05e45ca4015802a1b5c54741df887e028e1c48520802b005436b8a9a802b440c00a923d0c8a168435588090dda1a8436b80a304aa077c1b7838506aa25740dd900f139d0e1691e85a10c8a1aac40287bf1ff6202437686d706d60c941b782550d42194c17791e7070a25fc0dd89f2870b17a41f48f3f0996131c31b863b08ca13a4276869524da10c492985610b7d0bb62f4843683bf1b5c1658a2482d3147c2df40a38d42168435588090dda28dc16f836f037205a41aa80a31fee047c0568cb31ace25720b4c5a10d5620143c487bf10121bb41b583250d96194c4ae81df142a49447e4858114b63f4c2a8816883bf16842e4839b0bf6) (q (ReplayFast.packedGroup 6 0x1d742db85bb0a86356c46483cd0c4e353c21788f09193024c2dd85b7008630143ae8b1d1a8e23246a780ef239d23263ae80471a4a024c2db85bb0a86356c2a28b6b085e0fec4784545a5f2024c0218c05008e34943ae8f830852353c46482850b6e16ec69085431ab610bc2a289048a8708c41e885430ae5232602182491809189e1e683cb1a9e0fec6a345458a2a084e8028d468127010c60280471a4a4a2c0218c05012603bc6a780e916d603b46968079008e34943ae820b04221c5c0ea85450a8634841468d5b0c1e097c21788828127010c60280471a4a1d7459092f901260ac40ea8213041510be31385f31a59084e3ae80471a4a084c2a18d5b0086301497c8093085e10a46a7822d1a5a183c2f988c884271d740238d2525f2010c60280931642084c1584093819a00a40138093012a3e4494483aca5f3010c60280471a4a4a2e1598d428c4f17b40238d2500863014154822d0c4d47de1e691cf88521162883c0ef079a10a48fb83ac8f570aa415891070a8a1eaa8d4c0330086473a7a5cf4b219a082a774c5a923513b9e7738ef1082a3ba2773c41b082e3b9a3a3c05d00c24a2c09441278e8e049a945c7210f020e621dec3bd0ded491e378903323b305d491b4f93847a3e4a8bfc0f9039144b6246912c88fb117423e431d81e20c72897c0f102c6072204fd12f013d129e0268051094d3f660c181410385143e286850f1fb145de81991d88b0f08b415485868a2f16a428b515b82c23f72898c0eb1f01449e07281c2a133040484c50f584f60b7a86ec21b0401431e075831ca03b08c4107500980fe02041974feb861a46fa16ec07300de0b727c7c15503913c262e185c715fd38de03d80790ae514de1008536884317742104dbd896a4372306c58d0b261832658c0f7248d111678b8f271d2238dc77f8be118d23c9420b85f304be111219fc11703c232c2011c023067d1d8e2c48762974700f401d803f19622e8c0bf8dbc9c130b14165889698c3198c8ce4bb58ade15c40414ba59c1205d46d94af398c2106c7844ad99e363c3420a8c6a8e7f0144026845f0e7d19a61f191308bbf177c3349292957309448bf4a778ac610aa537c5af25f110862db82d31f1e18440588420914b0f3c4528499005a0eaa52bcba5176a08bc10549f9847e4072132c5af201e0b1411f90091026203c36586e704ca060c35642f785ee2afc4f7c4d70dba40fa254c64511de12a448648ff83fa4a2a17bc2f7024923ee2f083ae9197191485148998c8a43d23e8c7d109ba13644f747d193f2137c579457788be199c0c342f7a2ee2b0454582f7235a231c8d542f7951623ec1ab88ff1fee40648ad84cd0c8a0bdc32f845d0aee0ba41a1824f144e1aac3fe8f35201e225c44c8f6485ef191417b880f0dce3ec4893897085ef232c31c863d05ee132c2c88aad118e1f4455c48ff95160d5c47f87fd1e6a29bc7cd9279155a197c26c900f14ad29be54588fb11fe1ff479a833906ae1334465865f201e2902465c8cb1f7e403c2e88fea9197188432d8aad118e232c55c8a9712b23cf422f90c70b5a0fb453e865114de2acc1c4909291ff29dc26c931111fe3e6a53bca771f622b62988cfb115b93fae52f8f3f14ad29de93c88ff899a434247dd31111fe13142668feb14ee0134025805111f6128c27581ae9fd713347f588ee94ef49047f2880f0dce1a9c35686470b5a289c1a38a7691ff191498948fb91fe136447d531388be4c442e5865d214616b456c84d915b94c4693c84cd261f3f9440786e721a1488636e8698a2ef467c092835b15153f3e91085bb0ac21c5c89b4f3b8cc61b5c79d4d7b9f9e194c31f846522ee00c2368c6d11af54c3624184891ab942b605480af0b6e023a761c41721593ade75b8cd308de3b0a985c5d316314c267f28fd10f25478e30b8fbe9fb30f341d74a7d8ca616541f78a7c830f061c265462b88ba197c31548d988ca119c2c588d88edb0fac061843a8c4f03b417246258b4a478a2bcc5070b4e3f643a9440d8c4a186430f86270ed91016206857908093d267d89049200d2c6658c93090c3a3d22984cfbf0c2e2c626e9c5a10d492ece5d981751ba54c0e04e8b6ea2e716d435b50098ba6402498187750c2e45ca87bd0f7023d4516164914510114a9679a8fc09ccb18a4310861b1c7b38f49528e650d494c1e329803f007a0c7a46cc3ef11b1267e165899ea60b33442398eb4a607421c7f79008a53f1a7c94f53018b1210c297ed2fd1c0d4bfe73f85151c4945be07682a922dd42461e685028a7f0e247d890910a7d4bf68248fb0a2270fa488952fb9f6a1b122d5c4cf20c616ac40252f9847e1f62311c6c50d86160431152f78b6e1d0c30852ef8b3e133c1c492ef1f614bd62e286c4a5e7154c3fc52d9a5b23e72212c4d508494bc607d8458a5df3f2c93a52eda4e613b47a747698ba6090c3b49244a00701240239002a5d7005436452e989e22f8a366c35b0d99296e2e385c914b54b9e40287bf07354b962b48612a5c7137432f86bea5c30f3c1d752df85923fea96ec6670d2940862d985692456422c293860b20421a4296dc0f705cd4b667e28a2c8ef317143bc52d18b5a4b42919c3db24654b5e2d18b94a5ab0fa496452d385963fea7b7c0c71ff23dbc22583aea5a3135435652cf84a649b2943c32507c91ebe37386ac8e8b) (ReplayFast.packedGroup 6 0x104c628454589ae0d340ef86a9113a244c2a288f50dba193c03780730d6a16f444482e1058e167c41f45458a8a0d34039807100de01d4354890a8b3f00ec0208904891f176c227918e869b077c037807310760b9441285450f22174c45482c91046090c247834d22520dbc1b5859f114620cc36e87ee8b3f1e4441182430ba6077c037807310760b9436087e1007e209445482c90082167c4598b94891f208c198879111520b240ef806f00e620ec172848f0d7a00fc02083611c3239b445887e110f6167c28a8b949163208c3c885d3240221aa411c825104623c4458482383be01bc039883b05ca209401f88231c9a22c2411c86b0f2222a416481df00de01cc41d82e5104a151401e803b104622d445c883290471e4445482c903be01bc039883b05ca209401e803b104622e636e8871997a21c45d748b591521e4416481df00de01cc41d82e5104a00fc020905f11671b7497f48a99076231a43cc59f0ba640447e18fe490e305e46bf486f807e010450a852d0b3a4742422c17518f51b6e2da864f0db520ee3ae8825891e233a3f7c03d03720da45d182ff19791d762da84d70eb90d360ef806f00e60d34172925e8db71b6c35b479183be2232358c2e50519123e358879110760bbc98383250c8a123c8be886a8f2322cc26788b3113e191c24785a1007e4a9c35187fd11863cd49058fc1117e18841c4909310491ac60ef888d1162123c2d084a88c5f168487c46238dce374a2ebc5d714ed12a6121930a891f231c32281df00e6006c10580410f4618d47a243218712133c24742138ca214b20f0d0030ab1077e10988cf06421e4446383210f2207843298cc1193a01047ac8493100a1ff43c48f351f8222fc32f88b9163e3cfc45981df1169124e3228dd284270c840f0834d04250c8619086490c8a21ea190c86b0c46124c19081e10ca612a446386db22e50c86190886b0c461514249806f00e601d42f682cb05ce15cc43d84a924e2230a190c86b06420784311849300de00f401f804100e618bc17386b1059621bc43d84a91cd60c6472e86890a2a39a2358c1e1118e18be31c86530db616d42b18ba92025188e24988ce864321ac24981e10ca60c84254c87b119e2094459803b00820e2404e84d117962f3a249c1e1210e1ff440486ed09264c1c19284a91162479c4128e63108912a60f09307064a3dac79a8653193a01c400c87df2402188c1b681950ba206e42bb8845116a04dc06381ae8927078417482ef249222c21a5c6e100c907860f088710fde0d2c26b888488473cdc362434b84961fbc43884a90c9201c401e803b007e01cc197862f0926203c40b876b0dda233c44f85bd0696084c412828d11621ac408b82c308460dbc0ba8b608c5f1e4446344938496327401e803b0032006c01f85c5119e227c327862f0b7a0d2c1098825051a0be445886b1022e0bac6708fe51f7e18ac15782a71186196c45c854f0c7e124c34947ef90e213340f084a90c92327443c88c7113e1fbc30288c28fdf22cc7cb88030f3e19242838c9d0d3a0e247a492fd25de154445a90d51172197c22e847d05fa1fba43ec2f7219121e63c8886a90e322cc438803d008212a41c484cf19ca3d240388073065e227c17f8ea28bef17142fb4871919e21c40f0886a90e316f432a433f8b6a1d720f0c4a9113e21c441281e104ba00f401f833f0db632a2438c89f09520784463886f84ba01bc01e803f008201cc2f682cb05ce389470d8ca508e611bc71084e91c3d12a664e803f008212a445185450f4619442968b1d115622a42a888690c8a17148d144a9895222fc3268c9d007e01042a286510a5a158458e887910de21f444284cf0c0912a625488710952241c47486dd106600f401d8117013a2d826b7ce7f07f62eba254c03f00821f2c40287bf1ade22fc328852f0d42097464e803f008216fc25486510a5a133c2a88d6d11dd35be02087a3117d12a6350825d193a00fc02085bf0ca214b42b08551095235b62e28fd2963b00fc0208b1c891f123c8248f429a8f16c48054879807e010443c87a30a5e16ec4404d258cca158c34749038b6614aa43cc90310f12f2e3588bca9a4300ec0208be51e060fec78e47af8b5a1eba481c791120533062ce85a70b4228544814b9399362e4c0bc8d6c984b06840ce8d1897ef30940cf8bf6993b330446a4385993a0e146b74cc18bce31825d4c3070d6d2c8626b8654963b19448584905871202745d448f1869241ea475cb51192a05d463f48c9829a3302441c3971f5521ee45f88718a8a233a1a5c34b042520ee1a3907a8f2f1924812475d8db6495a32ac6dd24ad189e1c48f428c0b168435145458caa4662217c6dd1b79084e12585bd23b5034e06984150f2d024e049875d085e16cc10986051a9e011c69288c9012610bc2d987db1a4215145b583fb10e223ac12f85151a5a180c6ad4605808e34944648093085e16cc3ed8d210a8a2dac3ae83cd0c0a180458e8d2d1ab6351c12f851510f510be0218c050eba10bc6a7851d81de47da217c51d1ab610bc41d451d8c4e23242a28b6b25f2024c0218c05008e3494118851d0a3e351c69083fb10e2097c69680ed05c120ee464854516d6220c478809d1075189e464854516d6011c692875d0fb6150c6908d5b085e241447885150c4e2c746a348c98a8a2dac04980471a4a))) (q (q (ReplayFast.packedGroup 6 0xf67488f5b17c100ee23f861b08ed007600b80831c2e08ec348401b8b6615a489b40198b12164c148401783be223400b80190cc61b5c2a4886a802f00ec0ef80650032005c00d8073003a237c321820b007a238c2e491a30aa2498c14c403d8db2006200ec03b047e0b14032801d0ea622fa00ec01d0ffa20247b586ed06660dac1748325260d00ee01d803f00820074329852d0aa21e142d9823f058a01942d780170d36238c46d85c910de468c3f186190dce1d3c53783f70d5900ee01f8041003a1e142d988c7007e010400e86530a5a154416280650b9221bc8d187e30c3a4b1200cc34d11a9005e032801d0ca600f401f8f61068e0d3400b88890b5e20fc0ef889d11ea135418286cb100a1ab200bc01d0ca600f401f8f61068e02cc00b835b244e077c70488251101005e059801d0ca600f401f8f61068e077c038806f00e601d400b881f058a207200bc01d0ca600f401f8f61068e02cc1098071003204cc03781c9002e077c064803b03760b744338b63166e223c0ce930285bb02cc00e8653007a00fc7b08347058a21aa109c1df10860b1442040b384263cec00e806f00e2194c01e803f1ec207240ef834705ba02cc3c8801d03be194c01e803f1ec20d1c16e803b058f0b1c4118b4c858f05fc42240b380e20064099801d00de194c01e803f1ec2072400b81df01920d1c16e807300ea207c40c882f0166307c5fc81911819084e887801c80cb1514467401d858e154400e8213069a00fc020806511d214b4295862d0b124baa032c01d00ca23bc0ef888f05920b1c037807305ca084c01f80410dae4bfa163c065003a23bc163801d113e151447982e1a5ce450a163c1df003a223a14cc8e10aa6237a14bc647232d007600e86d70425007603281df00de00ec0208073052e00741728d6e803b0d2c00e806511f20a5c0ef889100de01d422c821300e60b1c2f988731a42429414c42978696007403288f903be2244164806f00ca077c03982e506960194037807508b23a2a00ec29703be019444b85c7113e151444d8647087e007425b886685332c742b9401d842600740ef8065052e225c21f85c70a8a226c2d6889f003601cc14c88050f7e17d42a887ee853316b48a0401d83be019414b8897087e171c2a2889b0b5a227c323806f00ea0d2c22c8017019a00ec00d801d008201cc10683ad112a167c170829908362f54727840106010a660ef8065052e225c21f85c70a8a226c2d6889f0c8e01bc03a834b08b2005c0668299185e0c06355853323350b862a281df113616b4323803b007e2f4471984010d5620143df8b1d0bea14544494297852e16c411f83e30426227c032854505c210fc488869b0f962014937890d0dae4292170c06f00ca077c039835d05c201d41a58459002e033444f803b06020b1c1fa825f0af22d02180c5b1047e01bc03281df00e60d7417085d507c601d41a58459113e151401e803f165a32dc70e8b2b06021f648c987e3100a17ec3528910852f0d74032854511020a5c442457983be00f401d801b007e2d5c5cf8bab05fe0a6c52b45498d921624358435d86ba01942a48545122216b4109889f007601048af88e30af202cc20b885906b62f1c1fd8ed08af3005c03781df069603342bc806504260d6c42c801700de077c1a580cd00e200f401d8839039206ec59b45798076010462583fb167d1526032835d113e01bc03a834b08b2005c0ef80cd00e200f403983f50a922fbc17f832f187d15261ae8065016621640328545122216b4037807506961164109889f007a00ec8af88e306b620e45e18edb19b613540bf8ed709e237a21fac0650a8a24442d6889f0c8e01bc03a834b08b2084c00b81df019a00ec01f8041164a38c46158b9f0166100442c8f9d0ffa4a7c471835b1c550d76037807500ca0d2c22c8213002e077c0668545003600fc039843f052e0fd461580b310be38ac1ae8e1105ca0a6c70e43f580ca0fd40ef806f007a01cc17282c9196d0fd644f806503be01bc03982ff07ea0b941648e5487eb0fd4032854503be01bc03982e505922c7474589070d12145474443f580ca077c037804100e60b941648e78852f168c44f869b0c8e0a5c352429980760104629840116810a5e21f85a30baa0f8c037807500ca0d2c22c8213002e077c066801b00e620143fe90650f7e17ec2fa85510532107c58d83950dde152414b820d185d0a6621f85a303be006c039829905361bbc1058b2686973cec109c34d00ca244c2a2891503be227444f9143100a1efc1cd855100de01cc172803f00820d2c109890886970d340ef889d0a8a24548a188050f7e0e6c164803f0082005497f432186b61b42032c34b0a8a0c84455869b03be222c1a688ad00821e8c36a85631146019445386430b6e180c2e788a110d208fc16283e10af20fd473f434b8a8a0c841a581df11160d3445686d500ca16dc16e8869058a3a521a5c34d064222b40ef888b0a8a00fc02085510696228c36a80650b6e0b7443482c525fd0d2e01f804112050c862a288cf069a1b6447a834d00e601c4037807500821e8c4858545064222242db834a904b077c70482c910cd208e0bf817316e51fbe10592628d63077c037803b007e01cc2c985d90d610d3e35a85bd069d1e4601e803b20e90c0e32583028a8b1b742a285b51f15167e7738c5318aa) (ReplayFast.packedGroup 6 0x2fda44ecc091a02068c6b8489b835643ba44bcb3d17d605e4606489586fa18fa449c893112a2f841fc8bce912b0fec1fe8efe91273bd45eb84011e2d22460ed874e911f2b6420b841318b9223611082251c49222e32f8952911312d4281482f8ca220ba326c64d21bd221e27f84fb110b058407c835c8a17092c28585bb0b3507de119827505cd07460e881f6910304141e2851a8e33052c0a78151192514962928719227d21fe07a83d302b6448c61991d3010600a40f991c290f703ec30491ea8923458c8d2447785d6191c23b436da04e0db40a0814f092121de0c98c2490eb117443a47978aa21e5a43ac4d10f2d21ce26b903e90df32046b4817f16f1083e6f68cdd02e6366a0ebc1d7041d21b61758a7290d7197432f8aaa90d336546cb83fb16f121060bc8175192d20fe0768082907b20f45ef8b5d02f62e0241ec83d1b620614644483d82f205f467b4839a35a06dc0d880eb010520de26b84fe8463013c1188082905b20b483c483188a2112c041482d8cce128c3dd868f075240f23b0ceb919aa11bc762430386061d847a1482b887e2b1a3e2c4870a351f0e6bf8da90be636e23ddc667231a1a3a3dcc039006e00cc5ce47b79ee6076a3d0cd0b032e30623b7c515078644423aac65305de0d2464847518cbe43223a6c5db189d1ba640786e7248907e617881f8819f0344067802700f2082a35cc3ed10711a96266843f0c8a1a9234cc6630ebd19c68ca92448c5701dc19746298b8a0904165920107321dbc3f0925c8b871934175862a8afb090458c4541846e08f418f45378b96171453142b5849a0ad229ac0f5247d146e0a284b1208e010223dc1052081049e28586510c7d004e2f6918a801f16ec89b400d8432004c38580b5001a003c093433d86b60cf2229c1b1223e06ba1ccc2410b8a0b2c3a691ee866f18746e9422b84564a12199c453238d0a7611d822d1f450a462a08f7484031034121869b0b42172416486ad100a1ff4404875b0f7e1f4c7b586ed062e0a745168b95066e4a3c1b7836b01b6104410e8fae831b02b4057802521ad062e3388096823b15a4305405b8cc61a4a02cc5691885015e07a8458807713540024007846a0cba002cfbf101e1dac37386a70c3a3d4a001c43f0d49000608e800109a6133c4154001823a23040008003105a3cec987883c8007191441585ad107e3f2c3554001823a2304001800100ae016c0198039006a1914922880510061ff44038789203e1e7c7b5872f24fe00ec23e818b031a188431484ad096206ec3d687a70e921df43bf872702e2399400a88410522168400385c3000a016429a8fe30aa21a5c19290550401001e003805b072a0e64245883f11c90a4602d80590aba0ccc2be800500b21604121853684d3169c28d8f9684cf0d6c7f8411d9182233408e8037007200d4590858b0b7a16d42dc829110da21dc32490070aa61eec3e184d70d523cc479a87b90f42221c43a901708f61e6208ec75d0dba00cc01b8039023a23b416582610ea21edc26b82690d32239a08ec6dd0c9e1ae4019803704ce047480386e90f8a1d5413082cb106d047636e84d70d320974019890111ba0b2c1a4883109a204745f042678b621b7401980370482099c3a887b7200e413445e48678dba413242fc5b70dc22c8c00b905290b30b2c019803704c12116165826084d319241344407806600e41f185a3087e101a421c1c5038e020a377c6ef0ff110b62b4842c8917199c8a5447b8906122c23d48418b4e1d4c28dd0490a3520fe0198039249d146e01b80390c86146a032c1570352019200bc017176920ee00b8d7a9073005c53e4833802e2ae2417c0172041209600b92b89047005c955481f802e490240ec0172239070600b81c08993005c26443a7802e0e9a40cc01723550bce00b82f29003005c81d4713802e1c4a39bc0170e6d1fbe00b8e168fcb005c9074217802e085a3edc0171ec91ce600b87388fb3005c7eb4597802e165a3e5c01720891f2600b90308f57005c3f24791802e200212dc01704b51db600b8fe88e9f005c79645d9802e3e1a018c0170061020e00b8082866b176419a46fb896a199c457914b035242443fa46ef9fa2202a372c211139608c434b46d58c7618dc31892a28da3071476c46b1a5f6374a352c5ad25b10fd61fa87168b0f161c3d5429785d60a5a32cc0dd1fb1028e2d480a280e710fc039447f827e11fa160c0ef058100fe1f5803e8c37171452d46198ca641da18dc6530635024e02280928b9f197437d457b8b66394a2bcc5a5230d0a4e32c82928a931b848b4454589a6424a295c5a324e90f7600b83dd047640c2255d125206e0ba223fc101023102ce1fd80b2866715ec19944778cbe38f2230cd59033a31a21fbc051009a128a1fac0170bba3dd43328563227246c43ed865320410ac6141826f05610c7e329831e86bb005c919434d891a40d21a5c033248d0c0611787d485d3066c0e142dd8066035437242c18852032a14ccc33015209fc0474291921e16f443f42578a6a1f2420e4213802e18dc347838b047a42aa0efc0c70bd20d5c16040c9802e17a433683a90a9e4b243b682091fd2118409884aa816703748ec409782be452203ac5c70f7e419421f8f3880e70f8c2e3841c80e333640bf8bc080df055c032c7d50ca6499a020c145025100fe12b80c5012d)) (q (ReplayFast.packedGroup 6 0x4362009c6630d6e1b5c85080e900263e142c982ef0685004e36b80e9205e05940fa81f109ce243400941f18dae1adc0f881f50d1a17b4817816505be063c17d88c30e7907d633186d7214216242c786b703e20afc2f6902f02ca0b7c0c7868d0ca603a4861890b05f642947d3890709ea226c59d8b2d0f86040c0bc80890bda0b7c0b7872b0e5a1c54381847f0232017492c88db03ea34da15fc68d07aa429c53f8311226d059636b86632142163c35b8653121603a481781f1065605942c485930bda0a3c2f390ed107e03dc0d741f18dae03a485086b71f1a16447b340e98d6e194c36b902f2186198c2f680e905be0d1c1af801d038e240a074c6b70dae42842c985890cc642942f680e9097a07c4354835283eb223c45941f18ca60a3418581f103ea15cc34840e98d6e0bec36b90a10b1e16448528fa7120e40bc86186630c320d6c1a38ce7097a000485388c9098e139c46182bf019e238c074868d11621cf2074c0e9127e2c7447788ce81d303a418c42bf91860bec0c988ef057e1a3439e42bf857e233e53788ce91931b5c45ad0a10b2213ac26340e381c622d235bc6d72142164435b87678c62132a35bc6d7214216442f684bf158e133427587670536132c233863d026e2d1c4818fa721862324850859306860a6c2c486b7205e267c52b4903897e40bc331890301da00725a3c6d7214216242c9828f0dae40bc0094767958e135c3b34b219a1e06646db4a15942a05d40b98b4e920742842c7866322ca06ba3b3cac709ce13ac36b90a5097e12f485085911f4e241c2658467214e04dc852800121421624861902f0cc617b41a8835506b6240c3b3893f12362c76164827c920712fc7ee8275003a1a442978e368ecf0c642c985890ece0a343468f5711c603a645e8cc901d2328a00ec4bf097a007218cc90319060c646b5490392060c640ba8b569207240c64c4ac78dae296c850427d84fa493253ec02720391cf63e18a7d0e7a2cb2454c1d50415225e0b98d92858f0b1c83a476794fa1f0c58e8173164103a66fa8b9b1b9e35d40748766857f230c5638897057e0b1c20a8dc48fe31fc41c2817703062d1a071c0e311512d8e0c28b7696bf05e45e04b5b82fe2e1245cc5f31dc922b645c88ac8027004c4974b55985a0be40ec82ba803b007403582e4969b25cc5a0c43f12f911862308db291930ab440648b194fa1f0c0c888b1119217cc6af4b3f846a427259ec17319ad2cde59b8df296772ebc5f285f317ad2cde8308d9e90cb05644324b2d997a33fc2f98cf0917f3c5c74885f31e4d065e7488cbd08e639fa0c9c8bf032630740cb8d0e96573cbc0b74b2785920c5a0c9c1930322301a592c0ed00390afe45e82be964332f42f98cfe919323246bf4a57923e168c590438594ae0e12590c917123a24ac14b8918963f37fc67881731b510afe16388971a220afc6b14b1d8f8629f40b98cf09637159c0414b1986820d4a563cd79196e05cc6e34ab9997a05cc6bf4a7d9c1e373a49bc553126d00360a1800c8a2314442ca8a77804a1d3a480cde9120239ba48ac915191605fc5c14a6f924210fc48f431982e605fc5bd41f99f1a07e418c4a639a36382c0cf8d728bcf179c172890e94b71644263421991d6086413e48e987aa429a13ec8e9033206446be426d84fa09b252bc7f1190e05d45ad4a1596ea05fc63e499f97f6227248ac17302ea2d7a489ccb306d232fa11dc23b107d0b7616e8ddc9223333c0b98d8a921f162494e490d921a37840c0818316a124365c6913319292356143923e917b22f446a490b82b24592484cca1173205e46b94907879e0ec2482c26f2171240e0bc8b9092030da474f48f99ce60da46f742858b8a3c22138c28504e123d62c5929091e716842d292c091e300d401c803316a9230e46188f091ab235463781431925230e07188c291e3230c07380df172123ae4758191032a356a475cd0d033236d23afc19f1a2d08662f988ea81d3089410c8dbe811b03a4046875f225523ae4758191032a353a0cdc19b17e90b7616e8e9891df0b244cf48ed886e0f9e21983e7075d23ae6d381991a0d238e02288e29173038c45c48ad915a22e2474cd03032a34b2473c1910332367245ec147117922b607388ac8cb3066432c48e5844208a471142dd86d2398205cc2dd0e0e02e2471c049008e348a470c221045236ea46fc04f045a020a46ec8dd198e088c65348dd844208a465748db9a520fec69548c99b9e064469742798e3223220b4c27902d123560a48147027e344a467c8cf196d20fe025883e816735fc5d780b31cfd07360e690dc919f39c469548cd833e44b2463c65306561a52461c8c301ba03945d548c3971203846e348b5916a307c06a8b889183230446180e101b62cea461cb9101aa308a460c0dd01ca035c5a048bf9aea30a40ce8d1c917b05340a08c709173415c8168c38916b037406b8b3c91670b2c1648a0e81fb030407e48b19b5237fc0c88d50915b036461143cb80a20f2c04148ab83ae3dd47bd48a981b2037c59d409f813e48b2095c10102551d7e3af80cc877b01241de467d8cfa04d2453c5bb114719447ae4767877e1d9a450c8a11146089c10c8e449147228471d821d1cad228610d8229044a390214dcd6711d5003614d800c913f05d40b98b6090ef227443b8191032a301244ec89d10ee) (ReplayFast.packedGroup 6 0x3f7c21f8805092a1e24165852b07064bbc1b9409b954e2b040c78a9b0b8e168433284d51fbe10fc40284950f121efc164852b0bea0e0c2a8809b00ea16242f188a325de298204dc4d51fbe20143c4852b0b8e168421f87bf0bea0f0c1f184090136101c24a82cf05920b34832853108ba4bbc2ac87cd0f6a1c1c05a841f0092120c031811508f1091e5e7865f0cca091c5678ad50ba2136435f881315921efc2d1843f00ea28b42f18a48848f2afc0c78aa51532136432f8fc1102e1bb4408902310261efc83287890b060f8c2d1843f080e01cc7fd91fd062e4b0c36382cd059e091c05a870b08ba0db48a343178f7e1d6c12182c9145a4aec208831697cb197c5e64bd58ba219c25e8c1ef24152f3e32f8bcd17962a8a5e6c5a10b8a232a5e5c6e910152ed67e0880f0dce45e25d5c4ed06312ea61658494974718e43494b9fa5a61fa47e44b9da37a3fb23a5c0db0e9644625cdc357173346b440c4b979d8e34ec2438ecc9723192477440758b4601d212bc39704ad2e3e2f1842a97174a943fe469b8d36191422e90592489285633286512305163e50a858e971310342124b3d9b222cf46f249138bba0b4c8f0489799b2225c6f34327922605cc1934b53a0fe373a437d0e9247a0c12420c86f10822e3c0b98b528fab1f540d742f186a20d4c17881eb063d2cee5c48de28b1f324c5c581791ac9096612c82f503b5143e0179224801b0364006443b8b1e143c21d4b2d8b1616443054511a2ca144409b45b18c6218dc34843238b620c8c713821f1cad22e645c8e7491ab235405748a1965a228459d4b8d8b16164491f46158c2a37ba5c4ce9b06d2399a5c1cb6f1ad12e0636c902f22a10c8e113832296b72d6c6f4409f813e37aa5a4c3d3214d1e561e9921a87cf0f9c5a487948c1f162c2c8860e87cf176c21b87950ac60f9a052c0e7044a02925bdc0490086316a5bbcc4d1b3a06746a14725828a052c0a88c7085830b0401487248c2b18545bac8e71a092dce6278f4d08661784232925307c904660a5811896df067c68a410b8206042c9404b638ce619fc0ab922896b7365c0c88d3c864f0c9c6bb46158322350a23dc47b0c2a481204fcd3f1b31021e043809e96ab0bcc7c64b4987a210ca58fcb1f1d6d2d1e7648ec508da3352592d03722312c862b286650746427a58fd30508d611b46664b1d87260e4404091fa95e719ec337863e95b321ac36148778b5e21da53bc209057529be4eb838913a1298e2d085c50af9239619688e494af18c431b868e8edf005c347422384461dba49bd0e11fb90bfe66f8ea105fe38b240ec3571039245e2c585910c212436124921c921736dc5f1817919f9241e4838c9f172e05e46b84907920e32240ba8b5c920f05fc0b98b809207355c6338db08b2b165479e48f98096014421942d785b20d5216ac2d505ae020a16dc35305b30b6416d80829133134c44c48eb87061e8a3d7c7af101d2396195808291b71cfc40e489d89a6418c7cb8a1c8ee340e43e08771102e405c55d48778b4e28722e7c2410b9d1e860258b2485470a8c157859a89570aa417244958b4212548ba43b7811612aa1cec377076e0e723b6c76d24d1066e43b889d0f4206640cd48a182f21f0a191c223045222841918e1490db02a4048c0911e791d7e07781ae85170a2c17c85f30ebd0ba606b82e88957039425546b18b8a1ac2069c3b901a5180e2688d4684f3051c13c41698c0605a2314c86d151d0cce2ed833287eb168c314404f809e0fd2046c0f1011904ae09f812a8b6308944724525846e1492245c4b5091510b6370842c8adb18dc04b442f8cce10ba0f9c56d03e5157e2d8855e8b5719242d542578b9a095a1a5c0dd0695034e07080d28383194c0e048238ca6208a467cd411b36067c76f48b991723b6a23cc6ad0c8a11e245fccfd117e3aa2464cb5506c111ee045847a918749e47dd84c6917f0bfc71c48b39e363ca47494401880223d498048b189a613444f244c9916222fa15ec2bd099122c659681851675227e67e818517c5226e1e3855887f30fe478a8bdf07f63bea447c8f91d411fc67e08fc30bed100647a828d0b2610c21fcc401179a0fe45ea440187fa100477842f99c1637342f98dfc8517358c6b985f31ad5076665d8cfb0be633ba0e9c1d305f207641454385870a1fc44478b6f030a31da447c17d02f62d221f5c3eb03d107ce0f9800e8e7b45b42fd472d926e2872366c17b16c51ade01380a883e307c46ba8d1d033e38320f8cb21032206546ae408da39a456200ec3d903e1004e00986d72142163c33180968027004c0ac804d0dae428409b8591005629da009c6d70d9a02342f68013205e03cc16f827b0039023635b84e70dae3e9c0098663011a1cb40c990a5120e40bc366873d124e248c4908917072e0b2461b8e83082e3a0239ec6d71f4e004c331808d0e5a4294483902f0d9a064c39e89ad059220fe55c8dce8e7b223c58f46b780261b5c39686b70a0217b425e8fa708b11cb600980f102c61b340e4472b911e2bcc56c401d8cc640bc850801d0b2618cc1a18f848e070d4c1a88281063d1b3e06d80e718791b360099161119206ba35bc0f50a01179e1ec92f088ff23ac531434f86a63cca15fc0df01c23a2a038c0711bcd07d6835889f16b632320f8c0ef08b105961a7835081d30d6c36686cf0c72))))) (q (q (q (ReplayFast.packedGroup 6 0x3d340d7802525420e2a0b4d2d500a2031c1f4843b0bd213b49768251106618f47b792cf04a60824930921f02d24ada210c5e91642081c421440997923b840c28ce0840b494c21940598076016410284ef24f102fe54c8abf24a2288a02cc03b11f2016405f83e9040a071c0e28361081210843728479002e45442268f4d0c6218dc1c5851118da06dc8bd80c30e9d11e652b8f4c889b425c1a98e5a884313ac93c440989e249e2102c361036606c40a99161108102fe2f08665252602fc225820510861022102c3a30bc219949498567040a4834419822f09da1a5a204c0bf08a2112c1b0844f07d2178433292930a1a0b940d9842922c24314215878f0a9e1c5c454859b0b7e0a241a888e5063e46d40d843a38bc2199494984e70fca081441940bf87d217843329293189e10c406183a30e9e081442185e1189e02fc1f484310746199494980c30e9e08143e583610a061b848b084090d1206c48da82f10535102617283e90bc21994949850d241a1c5c454920b0b3616fc14483510ca6239434a42058cca159c102920c840f081c2b3921e83d707ac930405980763cec02c42a184862c9a02cc03b00b2113c939836105410f9e22780c70ec623e437086d107ce113416a42a1889e23e437086d110be3d8a02cc2a115820a8402c8a8e880b14fc81492fc80b30a8401d8059156102e6472869280b3168420788d311ae134c8ba8015040220145228789018e17a454d92d524e60de421e845100b21024125923b156e14fc1c492fd0aaa155c25784050172315a204c353015e42a4512405988ba134c314835114e62ccc766811700b21a6a201c15722c90a8601d82a108062b4417b86e91ff9100e1f484210bd249cc21e8aad0cbe2a5c32284d30b5a0014353857f100a1e242048403013a0e24510850b156510863b48a40854300ec1508be51509103640786e709250a862d0811505424b549398a9300a210f422884d51fbe201432287bf23124b0c32d886b0aa248341038f4d24f218c427682a38f961a3a150c5a1095228f208ac65f176901662428478807700ec36c803b022a2a3408a8ac300b2045455786e10bba2a6455285d109b2202c1f18813101e412c832901f0ed629ec8e082a3081a10841a98a1d16620a82210c5dd0b6e0b4c89c9067245615443fc8b12881b381c2a8913914450a8e758842106a5016608a8a8d06c2045456186e1155e290c52c824315322a9440584d907c6204c59a92bd0eb64aec8e0859d20da1dc455a80591445091e8538706822b045454786e1150a197c151824709aa1ebc405424789aa16b4123864508ba4914351854510062a2453a879f0bae18d43298475095a46ca151cbd51589091e1c183890f462b3208ac247022a0a8c55842cfa5fa2c1a151c6e1152616b43228fe7153a47f455582410ac644e450d4115848e04543708a9b0b5a135432286ab100a2a9c151901f157a14242e687f92382154489c8a24854717742b18665252644e44178a25059e2ada150c5b30ad21e8c915860b0f2a0a8a08ac2470dc20a8426a81150cbe1744002411589aa16b432f864508ee00147f3858114d62a8432985630cca15ec89c81148543197c5ea8a90848f091c51e82470ed22bdc1508ae0848f091c2068a44884b0e242a2440d848e197c5ea8a3a859f09042d542a18c8a026a123c2470ed22a9a142d2fd15f1091e3b4864501362a6a08aca91153e16ac50c409b89aa2e2201dc03b01362a3455f86d718c217042c88589214a1a6426384cd14860b24121869f15762a9454c85090b4610fc1b686eb0fc20e0c1c485f9156a1544451409b8076026c08a8ad11596171c34c8a470592134c4158494822b1b5c6308699214a16442e08001155a168426384cd0d5a20143ad8a3d05920a84100409b8076026c54586d7214a2a2463085910cc6004c26384cd150645d4402901f0ff24bcc2a88a870ca21a3a04dc03b0dae453404d8aa30c8a134c2068a41084a2a5a04dc6d7214216448528001229a198c009809b098e13348ba88050ffa407c7b581150ff215443b3868e822b28fc1678a948137134c45b8201147500ee04d811500762c2c2848b11161e16841428af715a6134c92288050f121efc570843f25de470429585f5160e0c5c518403b822a2abc08a809b150a2aac2e5865d048e00ec56e4247953a16842e5850909a6491440287890f7e2a4c21f92ef2382091c29541158d8e0454561437ba4b63d64014802f06f61d3a08ac09b0d8e2b0455387ff0a12198434d8629022a2a6a3ffc5a1050a134c922880515d21e243df843f25de4b4c29585f5162a0c5c51946c78d8e2afc363809b0ffe2b3c544839709b2405c409906500e62b223ffcaa509b2202c409880f102e1b2c832901f0ed61bb455d83970dde4bcc03985510ffe284475e835118862b923ffc7ff1451284688088a715c91c1e90d84ca8d8f026c363865f17aa2bec2e586708d8f197c14284068b0719148c844078b42232a04dc09b15622abc2038aac8afb196c0024407950a17142d0857d179a185c6e988050f121efc54e8a1b1526134c21f92ef0a564b0c18b8aa886e716845288a11149a134c21f92ef0a564b0c52e831787060c5a123d2c315520e0c18b8a1a8137091c04d8ac286db3dac53d929e862f154445342cf887e168c5168a7b253e1f8208ac5c709aa) (q (ReplayFast.packedGroup 6 0x377229bd2231b1914460ba8bbc801b311469a800d1c8d142e29d85ea864f0c9c16e8b3b082e3082284cd81197e05cc6e844b997da05cc607412d8242047c87d812c892b24dc8dc832e89270f142584059822a016223ec35b244d11e60bc8cd287cf03a401d43e180f218aa1d1c15b2429060e386922c80b301640c18872860b1984441424d8a2a156208ec5b3023907ce126874e83071b740ef41818302330c6eb817f176d0606857818103062d3a0efc0bf022b0c8401d40bf8076000c05f86e1022902fe01d800300b2077c92180bf060a0e8c84b82df0a6e21ac55f92791e9a23cc7df87f11026205c2a887bf0dda17ec21e81f306d613a494343a3a486143433285e125260fa43ed890d20e2166c3a78bd10b7d0c160ef8ac28493176c48641f386de09243e141df83be00ec02c8003060a07cc08ac115089e2e647a69113091e1194970908283e7000c01d81f3000600ec92183e106621ba41d18a3c87c30cc493c8a27099a1ab423e8492860b077c02c800300760f841f3842d24860c1444e43e1807607cc29c83e0849306e455c8175236a2ebc12481ae87c349e42668a270d5a3fbc1f041df80b2005401d82ef00061b849218479017f0d5c06388c5017e077a23cc00308f200ea249caad0a1245d223cc6e108f111f67da83a288f30cc493c8a27099a1ab43fe8f35074614242bd85c514bd0e8e32f8fc108f907ce1ab80c7118a077c25c80bf845a4b6c0d9405980b2000c01d80bf08f22afa05fc03b173600ec0018059017e2b0c0f990850bda3d3431886370c763f0493d88170dda34e42f6836f11a206e455c881f21ea07d20f9c5e10cca4a4c1d1850d0bda0fa43ed881f1e9a166c1aa863124060a1c93d8d3910e102fe3708059157e0164557803b173600ec0018059002a124c32f86e114862aec807887910262ad436580bf24f213c427684e903e5124e5388511074619942f0850d0dc2093c7e78d39156a2a641f4850b24aa3d341368631022e0e2493d8cb488f3113c47c8b9d04230d5440f405980b2000c2a28495007611e42498b9b0421124e2aa803b22861ff479a8493173621ac8078a3c8927191c2a74479892a00ec23c8493155911e601d8003092a11e42aacbb50cbe29b223cc5a10bc2191c8a1854f173628f41f485091f6e11e22a7c5c50b42113224ac059000600ec24a8545889e176c47c86d110be04841aa890d095f33645af8d92892b2e6c560849514720fa47a684c70b920b242668645248a3f1c40485510dda20842d844959e9a29141708f470aa20c942d84115889e469c31a85630b6e1d8c8b7861280b300ec5cd86e100b200ec08a801504230cc4435849508fa403c52f411580b20454558886b14da191c8c44115822a00520f9c8f91e9a18f41f481f304220ad43a780c30faa2dca02cc03b00b21b8455686e1002a124e198849508fb0bdc7fe4059800600ec02c83a386ae031c1d181b280b300ec00180590a2217847e785a108f329b45498aa91e9a116c21240598076000c28885e10a1a093c33285a107d23d34285927904da3e2431884f109da1914143927b06320b1c2f8844d0029000e01d83210076000c5cc835700b22b0c9218b9906ae2a94557865f09b2288c521886f153101665618aaf154a202c25788110f3e2a6453884d108ba124c32688eb1569000e01d800300b20bbc92191e7248a0c1640286cb144a29141828a9a87c328dc16f836f1afe05d455c818d175d016601d80590006490c17791e708f211f42e883e08a1320143658a93060a286a23eca9d08f3197c5ea924305de479c2aa924509a619c440284790b02172c3c486cb1496283c2d58a550abe294a001c00300762ac45cc8aa706ae29cc85a880510061efc3cf85090c8e2a6c56084d5022e11f41c183890f462ada284ca9b25be2912001c059007614245cc83571796000c1aa88bb103d000e2e88a6d04ba000c55685b7152616b433886210cb615147d48389155114265cc8357147611e62e98a9d0cbe19c202cc4790076153c00a82ef2486479c52c8aa50a12204c3708789212e0b7c2ab8a1314ce016452745578f7e1b2c34e857f15be155c26c8b2e8aff0c147fd8a348aaf1efc3ad8a2915d627e411f85a52519153e00a803b08f20bbc2a785570ba22f2c2bdd1e707c319c430b8a1b152628f404e83e08aaf2a7432f86e10aab0cc4513864509a6462443e454f88f214e6921803a88f300ec23c851186aa3fdc80c881f015a13c43f6829a8a17406440f90f709e2474c14d447988f22e6400a8357154a142437084ae8a13202c55744af90261efc55f8a991a723fea249c45d15320e24268864c88f32e641ab83310dc211e424982f7092a3f3400a4495901e1b9c29c910a89272e641ab86e108f2097430d800300290dce5d583848007124c2699175100a1ff43c487bf1e6a0dcc7e08a930c2e000a249c5a10c8a113223cc645002a2a8c30d85a1153a113632f90a28877038490c42638ba60b1482888ff04c500ee4f7803a884316d436f86b480b313447e4403b80b23cec01d41699bce2f040ba8d9280b300ec0b4805884a7094c53b43a38bd21994949842082d349cc1f4816909de131a0b4d27325aa01441f4844b0bd2031c0b483af16fe00bc3a74169a4e605a422883a3087502e632980b8887710ec06381af02a607d221dc0c70152) (ReplayFast.packedGroup 6 0x2d6281867b040a09c42c9868922c202d42b0852f1a4e12c4219809106fe132a258d161099a1d84193801509621f42193c92b064e27c2258c6452312181432f89f6816b140c10282710b26458426684cb016a119404840b58d12052436b866f0cf64584265881f0c7a119c7c681710dd21ad429c8509077a14dc2a280db016a159c2f1853d06ca3eb409d800c816b42f40218c651c6e17ac91480a9052a009c04280b50e161ea437a84b1042a08843b0848703f6347a374c01513ba276c26c876084e342f40f1808f04e245c43a742058a0619ec265863d0aee140c26586990b2611948b08091040a1b36366819a8da30e242cf43458c8a16b497e8fb12146201432f87bf160a2e5452e42058d121a642e086d70cf613341a285610a5e0a0410286b70dbe005235bc813101e1e243738fdf140e24ac4f88fc91349081600a891f13ca21ac3384091812208121a2c5930aa2132c31e8703068a1b4400a86b70bc60d9a35bc5c10d6e1b7e4358fbe8da300544ee89df13c6279432f86492311064e0c986cd827249f409d46c794064bf450546b79026412c80f8e0713ea27fc3fc89ea8d6b2494495892925de2482351c923124e2484377892c8d3342f413981e284e342f413881e28c530f1c314466d91f21db2326c19516dd021e06a808689cb1b7427242538bc6094a103c5e3040d0af661882bc8c770bbc41d462b8c5a20b2111c0370445084e31882128be303ec1ec87ee8bdf069c083435d930a13644bd40f581ea474c1ae459786160a32010c02100d2046a079c0f32159156647789a28a9708a410d82211c250c8e1918e048a1b37ec6d2817319d512e66f58d9902ea2f12257cd1516ca05d468244a59766360a1dec4b9184106466ed8d35032236221d1c63b0be618aa134c6cd16a205f463f424d9b863db4659417190a609a442e40918a1a0fa4875406380f201f48e440598d6e3d2a005c05900c602440b0800b18da10ba005c0590cce018c0488161001605c425a81c7049a013409881a9034e31b42cb904f0c66008c1d1417180b205c4048424d8cce128c31684a500a21eec1094091812212d402c409180b2018c04882390ab2152a048c0630016016428183bd009603bc048842f047a0f6c1ae85591da610a46478459222e419a048c3bd00160164031824d01220a6c1a88355049e22bc09781ad18da0d14319904e877b002c41b805900c60934048829b0faa0d5411a88f51e79024600580590122140a10ec21d07790e8e1a883a3095d0fae6448da108de36aa061c0c307d5160606681ae80c7018c005887289cb199c25a90ce84f737646c381751771018e2f7858109ca018c2f8835504f6002c2c0878703e917c62c0804d103e17be00580590b0217bc03180f706a21e1c43684ae8bdf002c2c0878706a2225a2c0c05900161602031c00b00b2018c33384b50b021a4c0d48633004617361a88eb289cb06a45cc41859d962f040c28cd8825b364c66c817b1d95018e02c800b09ca0d440318889012207d2031c12d0c72479c03145ab8ae22092272c00b1e65060e27281830f65018e3c3812100c643ec09690010b56128a13ccc3104f117262e48b928b6b245448445ab8cda441a2cad0811ce9160625a90788ab7163482e44959a1e05d45b6437387760f0477543239b5e05d45ee427581e648fa0eac1d50bdd0936333812c82ff0da472d400b8dc2002a006ce97001a396a048c091224505c6078886c80c71e1c0d7400b80b23e6c02c845f0902063c27884d709d213b41fb8667115e122c2ca812d026204bc1bc858100c623c479e829b06e6241c2c5859907da0fbc1a8803106622e6440e87d905ee06b424a8af3118205242c782b902e20b1c13a85ab0a62093400588dd045208840bf8ba0801723c435186b5001616d444d8ce30a2a32b2126cb9311c21a620b8c5f3044a1a8c2e6406380b2165403180f3171a3cf2031c05922c2160436b848b06f222bc0988667025a13a41fb859509da13c422f8481031e22b43268f3d0b220fb41f78b8d006201ec1f087f5029214c450a825306c20cc440f87d905022bcc6558323057217c435186b50016156c1268eed0be639ea005c7cd0f6a1c9c03180430012002c0b88c14849b156c1268e350be6387a35ac4b10c0e1eb43d380430012002c3be872702e2302c1268c128d471a8c6d6817319e91a8e25886070f4e010c004800b0e4e05c460d45f1915a17c42e686991bf6380434dc5f305ed1a6625886070f4e010c004800b0e4e05c460445cd984e1734701464da2c213c40d9458180b2135c333812d09e20d54965829a850f16045c3427384e60a1c2cd462d8c5a18c42524479977e11e46c7463b9e1e33b42378eee8c5733e4790846f1df909e6125827905191566097832e878735a40bd8c9685730ae42ac8f1307863bb2314c5f3089117c660f8dc90b9b010c30345c98b6a2d640ba8c848b6b05fc0b98b7c8b0316045a5817518f116060bf817316e10ae61e2858084f343347ab82b8829309e438c81488a6f14dc6ef45119bbe14446c64149829237522d5c7b7051905260a4814d193516061df83c71df115fe20b8c588af7153c90f455f8e2e3d5c7dc455987820f24779455782ce153a2aacddb1b1205cc665454f8aca2c6a0a7c14f192a052c6ef4545878a0efc75a414f829e051c66845399222))) (q (q (ReplayFast.packedGroup 6 0x4f47cc927b0dae074c0a988af0aa21334006805901220bcc8b0911f00fa0c6c5d88511014a158409280151d5a031430a81bb170503160b884b11399029603f8c65212a3d640f78f2b0cda04940c888ef174d01f685e86d70cde19ec93d921707d2054c4578091223e458409e81d30aa20c541a987b91eb231942f0843104da1f5c8bd874f007e129425c84af024a0054480888f05ea06645c1405987d20bbc048881f0fb6206418a8367018a0acc448400da17a023c28181e30cf619bc90b813d00ee01f493d86d703a6054c4578551099a0bcc1b180a50ac207cc18d800d032205c40ba400d86c6054c8b08271031a09dc02c800c83e742f42b085030dae0d8c33d866f242e04f403b927b03a6054c4578551099a0c540f987b902ea08ae30a8b8311ce12ba0bac363002a129425c81251386142c4348175178507ce85e8551099a09c446a80150b8204944e186d303e6080632f89c683e73efc409880f20961b9c70386ad140102961b1815318ca3d641a981910149078e85e867b0cde485c93d86d702a622bc26686190982207c3ed9243062a0b840f185610bc642220f1d24318ca1e142ce80a5002a147c4358ad9101e1b9c35681250ef2288a052c015138621ac05286b71f821f420bac1751bd1074e85e86771651064e1a881688263181c1b4856a81873f14932409187d23d3421b876308ca164c04840b583ea45840c940a58d6e1b0a047c4cd011e0294281866f0186078c0e090bd0a061b5c457866f22960a6c00a867b22d6207c098839511e215440e992731ea202d20e9c3950aa20dfc29d827f074e074c0d688c90c2e0b0c4ac8fc712b5078e05280c3103e140c36b81e324e60d841d341e3814a140c36b80bf002a133405dc27f0aa207cc2b080bb0cbe074a061d0bd014a140c337867b011e0a0c36b86890aa2133405f801503d20d4c1a882f11eb202ec32f81e307d2030c3a741e38aa213340e9c27f1f7e074c32281e283d320641ab893f080204362e9888b1f7d02960868f3f014904ee41a820112850296086808f0a061b5c09d8015014a207c7a6816706c61b5430a864d09ba21a44b540bb92d6261c97e8980814b42f404785030dae04ec00a810d07d21a240a483d106a60d44178825d1eb21d3c13781e9007e02ec18f854106ca0b9448282b10bc208ac632857302720ed447181670c2a2d6c326827d10d22de40528d8287a342f4281801507d219bc344867b0aa213341988f4d0fb2059c220893f0b0a17a43b184310daa03041e88557212911062208401901e10043738973090b45d44b844418ba61b147df92e305ee185c88189868803204c40787bf0dce3f7c96b8998845710c420085e10455059e491892b17ca24a209dc10d011e0a6c28186d70d1204ec1f482f10e9e00fc1b28840827742f41f485030d121b5c337867b10323d343ec846706ce04ec2c285e902ce1d8c21880c107a2153c84a42f5896227ec4f28c47090a168c3f8410da17a023c28186d70cde19ec2a884cd021a11048a588af22d6458c14d801505ea0d8c1d3cccb1d5611bc75742f5872a3fdc17a83a706ff09fc882853d06fe264a29ecfe512ad110608685030d1215442668441002a2d5413f852f0a7a078a220c10d011e0a6a086d0bd0a0619bc33d810d050745ac137c7d905e60d42086c08f0a061b5c2208015217a1a242a884cd05ba0d4c1a882f11eb20bcc18f810d15e60a0c137846508ce13042cd803103d2151436a86150acf137c26e89768a8b0adc1b242dd84fe14bc40781e30dce14f492182dd03a514f61bf89990c8e252a297c6c51f7e197c49184df12ed110604785030aa223c434484408a3f137426f8a9c8883140c26680150292241c2e483190b1e1f441e285c50a16137426f8ad715ea23dc22086070c8a08947e3450b896214264f8843f13c912c62e283c50b4245d440287fd0f7e3cd42fb8fbf01ce089432f884f0c0d0dfe40786e722ea074a193c2eb0fb90b7651386ac84ff17142e8897a84e718cc5d1408fa2c2023c2c4858b04fe0c9c28187630d1209cc3448c611e7a02fc00a8b3b05ba0d745a683458c8a222c8c44273a17a162c2c482730b7e0d5428f82f3063d0c9e04784cd0a061a241a291610ec609fc2c584cb103e116c31e845f1f1a1b3428186e9064e3f7c3b0864510061e7c93f837f002a2474491847712310dfe0a488ad0a72093428483bd0a6e15141128043082e181c00a89d308ee26ea1a2d0bd0d12162c2c48273099616fc1aa863d0a3e0c7a13fc27f1eb50b861b38b18840b264497e897483c7203c37386a703a708144b941b38d8e279a086c6b5123d023e85e9161011e16442608b8d04ea31840f1850315e601e434487d905e60d4435d81d3227a04342b081af0336075c1b1800c811f3cf404740b5a20a250c5448835132608044ca408f8a061b5c05a80bf002a1a248b081b3099606bc31e846508ce0dfc7c6808f0b2602442e091610aa212c450a85e30a760d141708940896317040f9c6df101e1b9c0f98fb1040b08144cc41f392d225ac377896e811f42f40f1808f03e6166a1bfc6d7017e1a248b085510d321c0c2c985c106ae24fc04881370a1617ac03b8a15015e0d1c1708015068b0d144c786d112f90b864b9897105c2252205acf3d016a09c68b086cc840b168c409880f0f7e1b9c2fa8fb11681) (ReplayFast.packedGroup 6 0x42f489a409fa17a3e62040d01715f9010e33380b8801f45148ba400d808600341bc848b099a0034007811f02920de41c185030dc2020404f8973130e25944cc865f1f82204c3c4875b0a5625f49398433128a02c4150409f80fa20143fe87891e6a027c13f86c51f7e0d7432f814e813f0fa493984310bc200047f2813b1325020685e86e1099a05241bc838302d6059c20783e91e9a10cc21890a706fa0f942f085e90a8a01ec04090ed16c600048f9827d0c2a2e0c5ad88e3013e11fc1138219088d05ae13f852f1026203c3c486e700fa25cc4be852b1331053e4b5852b12ed047e0f1800f12b600340078503002a0de42458331099a047c13782f6823f031426681f2818b16842d6897080fb3f7c24240738b1a164c305400f801e010e36b8502801f140c039800d099a1b841bc848b03be01f408f816b06a203140a79255005e0a6c15885370a72144c1c6804301b60f141eb8b3d001e349c12685f3044e215c888418da4b60e420b5c37b24a9047e28186e106f2122c0ef8015024a02ec4f289a507ea276203ec3310a061b84039800d023e093c92180c500fa18f485391ff06fa0d0c03d800f03ee0a04163890706321a6c2da407da48603141bc848b03be005437084cd1e9a049405d807c823f140c370800d023e18c4853837d057201ec04080af05ce0c642da82c70be60a2a08fc50300e600341bc848b03be1b8408f8211217a133417791af063e077409289cd21a22014365818c823f03142659255005e207c2c58315052501ce0f18072805f00a401783ed0e9d031608f8121005a0b72039c00d05e206ec039850305c20de400a848b018a2b54586816b09ba35c2062c3790916063c1768467214e0df403f83e5026a0312039c1bb05e20034198850306f20054245807305ee2c347008dfd1bee197c24486c3102a1cc40d280b1082a10cc5804073801a0de4245818f00e6119c853837d00fe020440c813502e901ce00682f10a0600541bc848b05da42f40c7815302e2194c17782b90c7e2bcc32d81e90ef2204c8328073055d0bc60c78125001a0bc428184cd22ea20243768e63064a0bd41be83e485eb0de424582ed00290bc685e818f001a133428181710ca60b8415c86190cb604948ba8b8b00290bb67a684cb07de486c03d80a90a3e241a170c18f02a622bc1b1827104550b7603f838c857342f431b837d16521a52158c29b22c20ef20f9c9530c8a1d42056d161015a02bc0cd802500ee04d2006c00d03c71b84281419193ce26e44e8832713b9042685e835503223ecc084827305360f8485640f3a17a458407980ad0c2629f415d41918b260cd41a0413b82762a22084cfb321fa042425d8272818b11fc0cd9161063208ac2f9817504720b1a006c00d12b205240628153115e00340f9417182a6048408f8077004a119c7a680cb033500360a4800d018a054c45786bd02e100360068149802a140a006c00d018a054c45781490d7a02fc0c881e3155d0abe9218a2e83c7171432f84dd0d7e204c832807389ba1af40dd8def05f234647008367055a0abc2448c4f153201cc552419182a622bc35e80bf1399052635e80bf099a05241b181e3017505260a984cd056245d440486ed0d7a271c0a481908563197c26682a7971645d2145c33105ee241a143c45f04e10a0e1a9899e84ef13644de427587d20bb2062c0c512b2003406282751e7a3cfc2c5895b114625444a792ef12a909d628180c503e60052137d1750ffa3cd4136c88b1f8107ce1a2895a829305241b341d9a5c6254a0a4c47f03361f6482d814882eb11fc0cd91d5029309f410c828a818b0524062845f0cce132c35c800b024905262818015217a03144578667001a07cc0c781490ca64b748b18da2829342f40f9818f018a117c00685030dae0ae479f84cb0b16164445181750da60d441378355103215dc8d7864106ce09b40a482a703b2137c55241d987d60be40b981d8829342f40a4845f0996164479f848b0902487c3fa800100f63eec5c692b30b1e172414388c103ee152c023860684db171435890a309be2a7c5488621084a29aa0f9c0c50cce117c00681f30d72132a0f9cf3f0016117c265858b1146270c4e689c525de27220bad0bd053614e459e82750be60932062c503018a05d20f7c271120d05d636b8171817e0492062c00d0a061b5c05f80c502ea07bc0b841e3a2ea078c40441ef9e9a09c431b86d5063216d4463819b045617cc8ea82c682e305d4062800d0a061b5c05f817083d317149718aae83c71bb40c8c1bb1bd24a546f84171a17a0fa47a6846507ca05c45b1835108fe066c40c9161063217cc13e823923a905d628186d7017e13340ba8014831b270c4d0809d108905d605d89cc82e30a6c29c8b3d22c217cc21b8433049a1f3c47d40c58a061b5c26680c4822f45d43fe8f3525e9031605f80c504e2241c28f8014818b02fc00a80bb13e227ec28484d90a1a33bc2378ef0817743443fe8f350b8a08047df408f89be423203ec9f1137e27ec284811709b233ba02cc6150c9a137426f886915ad003604781530aa21334457800d0a061b5c05f801503d2114c05d400da17a023c0a988af0a0619ec33786d724f6003400a807d00b203140b3407d80fa059c0a980c586c6029630a864d16ea2e0a03ec551099a0b72006d0bd011e140c33d866f242e)) (q (ReplayFast.packedGroup 6 0x4c35084cd0212077c0794109800212d402c84e90212339c00981f1139d04262668645254e1ff479a85c501ea339c0f889c681fb171407ac65f1f7d016602c8001096a1a8409281df12b102ee02c8001096a13a435084cd01ea429405d81df01f902ee02c800101ea049427484b5214a339c2668363017602944e740bb966e02ea07ac059000212d435084cd01ea077c07e801312b103f6079895881eb0004274807d00b2000425a8125099a03d443582a681eb00041b184b5139e339c05240f384de2572071c5ad0b4e2b8a02cc0590c6a175c2b186650dc2000427384b5097a12fc8d386130b6e0a7416a916f04161d8c28740b58bb623b204dd0a7024d016604d881900b1026e00084b5097e12f404d82d500b21b6427386e10d420d9c40f82d70ca6038c59684cb0c6e1e8405a40e38cea08ec05ac2b1035d026e02c8819000212fc27386e10c26005c48b86d90136217c124833301fa0d9a04dc001097e1b8427386130cea05ac25a86810562154497286d90d42133404d81df01c6081204dc6130aa2156c19a836723c203cc0f881f50d45016600084bd096a0164247802f075d016600084b50db212fc25e84e70dc21a8426680b500b20b6c16a82d901362cb465c8f5b0d4202f434282dd0f4206c4141802f1386426c5dd40bd8b62132a04dc6a10db215442b485710d021a3433a823b056205ac14181b503f2026a02cc6e10002139c25e84bf0db202d425a86130ae21a0433a82b102d620e49728613230a1a342b885510ab61a8436c84cd017a244c02c835125ee4a5c89e811f050e026a02cc68d0db22d5434682f30e06210448d805912b902f6350834e816b0d8c1b085dd12260b54309855b002e03cc05e409b8322026c97e89d6813719140c892fd124a27ac04d89b0811f10fc29587e90bf101c617585ce8087189c4aa400189ae000436c800d09da0004852804321861bec00684ed0002010c850859100e2198c79d92c7011e132c799863122a60b743af8458808700342768001008602d4276807c816b207c36c92c7011f42943318c610b121644265863107162d2434791530f8e31b43c2903c80fb198c7c2407181f62e02021cf3b0003010c000895a808701f400580bf001a010c411800b0ca613b4333904f191e06ec34980f500e1010e03e800b017e0034276844b08a2010a03ec00112b6023c00684ed08be122c45783cd02a601f422b8109008604d2047c00d000204cc276843d099a02d404789e513e227ec2e883e310161364409878920ca028c20e8a01072a0e5c8628a04811f023c0fd819302e207ba0c9c32d032507ee09c8271120e08f431b816a8327023c34b887b1ffd02d600089cd001a114422584ed032605c405a4193817218dc7a6407d88be3cfc963845900ae4bc403c807c82670004561403f8cc2095a000c00d007e0004099845508ae13b402188af0b5604bc34b8fdd25623cf2099c001001a00fc22a845709da04cc1b180430b9904ce00684ed007e000422b84550086122c40f88190fea04cc1aa41098086042209ac3510996397c14d410990321fd4084813386ce158c89c4001800200fc006844f12ba253c4a885ad0ba21914027c88b2145000605f8001001a00fc22a845709da013c34b91bf02660d441b185548267206440f836722720d52098c8991359013e2fe824d009e3e4c0988351053504c634186770fb60b8426087d9030d013e2fe86010c120e2c26585990f4a064c40c810906ce4acc027828c800300fc00684ed089e115422b843d099a194c4728d250d2e15442b480010262038e09980e3130641f44c0413392d24bf44bc413192fe26444ba864507120f8c28b40e39016204c407901f0dce1fe47cb898a8003003401f845709da11544728697002e04f42fe824d0ad2180480a86090ca63494000844f076202e431b80bf09961e9407181f5064609ec5a9849f02a60dcc1128130807f00fc099800d09da133409a848b079a199c22f80c5087a3cfc22c81fb07c209cc34b8693024e154432086ab100a1efc961897125fa26320fdc0c512ea266c4bf917525de171c40289910f7e19442fa8551209d04d633381c0826700fc00684ed091622bc1e681531e7e015c0fa407180e2199c3298693060e084203ec13303ee00ac14d84cb0ca619440fd88f506a900fe266803f026a25644458b8b00f904d64ae803f817e00fc11584cd0176049201fc0bf001a13b401f92c7026908ae05f800d087a133411582b513ce28244f985ad1fbe2e7c40289a725de1e243df8a030a420c5c93242b5801a08ac96380bf09da04d60f88107026908f626587a5033508ae05f89cf007f02fc01f83631e9a09c436a822a807f003427680bf08a2112c01787d9103e20647a6827106ce18c431b84670daa0e2c2f4803f01721a3c018819b222a0d5411e82b50582430209ac13509e607d2170d0bd22a90b7685e8402858f42f48d742b9a17a48a2158d0bd22c90abe85e867c854b42f444a42a1a17a124214cd0bd0a69019685e8064831742f40c5406fa17a01ba145d0bd053109ae85e826a84fb42f42b64097a17a025a126d0bd2159086685e82a4842342f48b541f7a17a499a0f9d0bd0de507a685e926c83c742f430c41bba17a485a0d2d0bd062105ae85e921282cf42f42ff414fa17a12720a4d0bd22c504ee85e9166823f) (ReplayFast.packedGroup 6 0x1f62034c0030f95019e00187c880a3000c3d5404d80061e42025c00304b500c60018030803f020c001c0030096014400f8433031a013442686dd00cd013600f80510096013439540679052002c001873f21ce00ea026c6dd0007012c028801f08661cfc0c6882900d2019c035806d0006045405f8851109a2184431804d0c5e202a08ac8290e7e06340c1811503be21420c1c8290e7e06340258051003e10cc0ef884c822b000c39f80130bbe063400f8051022a21541cb81831e0e10fc4254183803e014402581fb090e093208ac8290e7e0452001c04b00a2007c21981831052063442d873f000501360c68286803f20a4034806700a2013400f84f509de13e425181f90391007e0c6882900a2007c025804d0536448c27684e7035e128c428832304e215ac24384948537060c033806d24f211620cbcb6b033a2d0a0c6c18f032d060e0338183105201a436c818d0d42003405f81c88307060c025804d0336211a143c82909aa212a141c35b007506360c682870eba20a4034806700a2012c0e4803b20e61e2c14188fc850f1d74034806700a2012c0c681c920e623f423e828380ce20a403481c900a2012c02680bf094613d427b872a831b1d74025804d031a06bc43042818b62130a13dc5c50e7909c6028804d04df3c8c9868f0c84af354c0ce8c62849b15fc78242319026202a099c5dd0265086690087e11ad907ee028804b009a352c20b8bfe832f019c03481c9031b012c026819a8307012c02681ae81df46846d180ef06c5049e22f8667024d05de162893882db0b2449f414da0aa0dac30e86230eed052e3298737030d05262a98b9082830ea4862413587d2444c2ed821920d104a61fd843a82470b7c01040ef8cd60522072c5c5029a3f4a05bc177206902ce1e29156815f121c44040a9a4f207ea050c6670d260fcc1c3405d81ae2c94174405781de230a010c0571f360084697805700ba3a34043c159009a04dc015883280bb0084697805d197a46d402b8f9a80e30f6c118405d80ae11b4748405780ae3a3427584e71d1600846978153197a017461e883f1b9e0394126814703861cd481984e71d1613ac6e780211a5e01340179161213602ca02ecdcf1d2635fc0a38173076d015e0108d2f009a12b400084ef1d26015c24084831d0a46d40108d2f1afe3a2c1e28e9302aa12b465e8035029601745d780f122c2127c61e86cf082e068488c870b0dea08541e58d3080bb00d40108d2f1afe3a4c7458155057e05e402e818f038e069c24f8c3d082e4464917870b1cfe1bd410a83ca80bb00848788d2e80af01740108d2f009a12b400084ef0142015c6bf8baf1d160f1474980211a5e05542568cbd029611c4698846900e230f407581a7039101c60818089082e06847618087245a060c1f883ff0e161c241bc877b0e2a1ca4742928102da01c41cf40a19afe0084697804d095a00042778e8b1d26458461e86cf082e022c0d080b70e161ea40508cbd0296124a050c0211a5e01342568001020e06a473a405d804234bc02684ad000213bc74583c51d2601740789161093e30f436784171afe022c0d080b70e16492c057802522b232f40548035029639647358281111a1bd202ec87100af00840a98d2e8043048c02e8dcf00ae09340108e8b09ce3a4c74684870002012c1fb81af10a1008609480a100ba015c0108000825304a461e80a100ba373c7498d7f082e44842468e8523ea025c1e7802d242104a68b0805d175e2d4c02e8dcf01ca050412681c30e6a40cc09492391cfe0de47428e93069a35fa094c0891afd044e0e187330e364772050ccbd00ba373c0728d7f02e647e202ec05d09d63a346bf81051d26121c12b8e8b078a067c28d405d822632f40ad8e911afe041412b8e8b1d26067c0508baf01e204a402e848122c235fc61e86cf09c611ec35e8135039104a67458417031901760cf810509c21ec43d9871f0e1a04a402e92050319044e6bf82571d163a4c0cf81131d0a104c246826e8227044c1bc819684df44243f3425789ea13bc7468e9104ae11ac73f425789de1e5426340579b9e093427f85011afe04146e782571d223a4c02b8baf0cb2022459540579b9e095c6bf83d91d26015c227826f069a07ec742426f9b9e035c0c6405780ae103c137834d08f63a142148c3c84df04140a080d7187a1474742848d119a00443a340a1857e05f404483fd0dfa028212bce9102ee35fa126ce93032a35fa0c6d161187902a60b080f1197a35fc0bd8e9109d607240058d31015200a40c680ae8483177440082d50c2108f622b91c4841716cc3708fa8801b12d433386e1047a413c31884a70416003495880011e61003610584b50cce1b8411e904f0c62129c34b842f047222bc0ab88010019082e11e86e104164ac430984ef1e61082e11e86e1209e194c25a820a847b158c2b787f5091508ae4f986d11405003600685048443167c674846f021d082e8ad8696840b12d496e41fb9f4213120fcc3e7026907d625a801283df000427f41b5a0de0ae20c9c1270ca214b45f99299034a2cfa0a6c3f5029906461a4800a826b04d405f414d8b8a1694120839905961f7c2bc836b0bf60dbc11083c7029a0d2a0b8c00109f905ae3b586e7066e1f0209ac00b0eaa00ea099c55b0575042662784330bc24b82079cb2d0995016602c8001096a)))) (q (q (ReplayFast.packedGroup 6 0x5ac75980650141064e2778f9b014d046616682cb036d029e87881491d9a069c0d491b51d8e046427780a6823333642368eca814f364c66c81031d8e31240c78ec101b6105c88c870b0e2a04640058951014e475a08cc2fb217600ec08c4149829205ae0d48eb28293339c2758f9a8283229475f406580ca01e47c0412384ba048a097c153112d03d68b08c48819308cc03340c3a23610e4244839c8147065448d408f845a019a03acb7700ea06840cf8bfc80eb30440d18d04803b023c061804b003a25440648813101e1e2480f86e71f6201d405184cd1f35028e22f86670b46028c290898f070612d48a58193072a15442b08799132901d640786e7102600744a880c91f62261c26c8669132a199403a80f514b5030e00e80c912a2171c2d1899d0c8a4bbc7d880c3099e12dc4c888050aa224f43c4901b114d043626f84db131103d607e82f51e35030e2d180c31f61023e00e8ac705ea40bc49f90a10b1203d427781f50cc603244a884cd214a0f8c08689950592023c0a4898e811f171c2d186510a4e1a3c349813b0aa2014465b808f08de3a1a086cac705ea40bc49f86a512a1007626b8655003a1acc35780c91d8203f627382da803b162c2f686dd01fa007427a80f908b20f6c52b84c2803b03f42f686a90b7216f42c4895107c603242d1812f096a12f400e85e71ebe050449e810d09b224d20a0c95100860b2c4c883891cfa30d420d8251075639da097c6dd09fd04362e3893d0096204c83287bf083a4b0c1ca855108561cb207ec5bd0b721b7428090f309f61b7453f889281eb07d400040e5a05e24fa064c0e51f620322072c43f01ca25fc36b843f100a03d421e80e512fe004c06481710f7e40bc2f6893f05920e6c010855121da014434b40f5887e03943a2897e81cb02ec064c43f12fa1aa44bf843f12fa193c36e8043126616f47bc40bb9f621ff43738f350175012e05d876b008624bc025894d019224fc0b587eb12b6195c4a340c98b8a3efc445853d040e03d42e28fbf111614f405d86e71faa246c457812f049a0cbc4a384e52286256a025c26d0096039449f404b84da1714164853d009625440a090d512aa15443de894e809709b42408fd51236012c4578f9b096a06a400040bb8fc6032405d893f145a168c4a740bb817609b4072cfc10cba255c170891b1faa3d444a840bb81ca02ec48d8fd512a102ee2e2826d01ca03243f1878d0a7a2544245894f072a0e942d18ffb25be0f8c20f9265058624fc058855104a6081c217825b05ce02ec4ad40e581ca09b207ac95101cb3d4429e40c98b8a3efc4458f3f12a210fc4a7404b91b6254a021c10d12a6197c2d2825d0192010c49f8123047e403c17a88130d961d6c035804b04c6096a021c0c900860c62064c0c901fa204c40786cb0f7e1dac07240c98b8a1dd479a80f5021a254a021c10d0b8a010c3ba8f3503b1010e0868953008603244ad85c525c6203c3738813203e1b2c2d282cb0cbe137413d83c722861d4c1b7836b10b206f40df822906521d943c181e10ded08161b184dd1dc5010e433818f021a03242a882cb0b8a1af41b7836b03720c9436e90130d2e196c6738fbf1026412c10289470086253a102c6dd031e0be41b18b36821b0b2c0648551021a154c7f288170dda171440987bf1f7a10f410c842f131e1944102832506e206e41884219821a3f9440b86ed019215442d282cb1fce0dac32083250409043608680c90aa20b2c2e2829f04320c6c1b7836b03720c941888205087a190425b431b8b8a1ddc3ba86e71e6a478c843429f81921544217421992fa43544ca410d821a24fc12e85ed05be03242a885c50d3a10bc10c88051026403c30b908712b5086611f85a505961d6c3df829f1f7a104420b8b2f0fe50436086891b1faa203c37380c90aa210bc886895a81cb209c072894c821b0b844a683f5129d03262d282cb0bee08643f08f35021a03247ea891b06360b844a6431b9016254a064c10d0b4a0b2c2fb87e11e6a1f8c37385ed0fe23f9430b865f210e254c25a895b12ae25440a086dd09ca081c064806f0c5504362d282cb0bee04343f08f35127e403c3fd81fd0eae171411f829f21a61a7430f862508320c6c29e410d8fc23cd4086893e86373f844a843199736246a18bc1050f890c5600080fb0a090a767fa829c85b713bc00042d385a6092c94d41b7a2ee1bc2066c1b7036203ac0664129877e04a205cc0b900fe0b6a091c5ed0596048a107c20f201a0f0a188c4b502e108662e28218855f13ac02c415982b20aba17cc6dd21cd0bd627684f109d205c2179cfb1123d052e1648020813f027c25d40038006052a0f7c00303dd05c600181708483000c12041c18006070205dc00301750006001800080b3000c02c402f800600ba178c0030be102e600180b885db000c44242e9800615ea151c00305450b9e001884285c3000c40e42db80061dba16cc00311c90b5600182d485af000c16c42bd80060af2162c003105d0b060018886857f000c41842b98006217a109c0030425032600180c8856b000c2a642a780060f7200bc003002d0a76001863a8537000c35c428780062362138c0031031096e0018832849b000c41142178006207a0fdc003100107e60018736831b000c3f741838006436a08ac0031ef9020e001821680db000c39c406b8006) (q (ReplayFast.packedGroup 6 0x1cc58440b1a096407c3c98b131c0e2b9a047c6e1011e115c27d408f811a0584370801714ae036c261408d8dc207ba00cc6e1003202e422b845505b246fa00cc15d0dc2003404691bf03a63e5408d8feb065642fc1878d25005a07ec00c83910c262cb40288cb1240e0f7c7b783b280331b8405890b3003207ec06a408188aa1b8443d82d5097e1a5a039c80b0101018e26686e101ba02f403180730ae20134280407381ba12f425f84cd0dc201cc30992b10c1a115c02680e304b6130c2ec8235255901ce37080dd00e60bc42d884cd098901ce06e84cd017a1b842808063897a12fc26686e109ea071c00b861300e6096c064808f00a2018c0ed40e38dc24ac414040bd81ba133419f86d901ae003496680bd016a137406c40dd899a1b8427d84ff08ae115410984c481b713ec22a84ff0582014495840d99f3e267206bc8b112350356309860b0b6e32c2061c01b046a1e8c370922b023a03ec22a879502ce0b6413581d0817b02f405a8097097e1b84280912f240e1b8404b86d9067e184c9728563230a0fe44b6897312de41f44ba40bd812e12fc3708457002e02f425f80170dc24ac404b84c6817b0bc42d884c4816b025c25e84bf016a481c16b8f5b01560e1205ac097097e1b8405a8457002e4ac426340b58dc2025c48b84c681631b842ee9139047a005a04bc4d7012d02b60c8803a812f13ac02c84e7099a12f425f84ad0dc2003404b80b1130e25cc05a845d05ae02b2058c0bd012e13ac02c84e7099a12f425f84ad0dc200344c3897308ba1364056897d05aa0b5c216874d127e24ec4c780b10ba619241c489f908ea1e743ac40bd812e13ac02c86d91339025e27580590db2139c25e84bf0dc200340ef80c305ae025c05e908f14162c4426d8b02817b1d341f4823b01da063405e40c3801a077c27580590db2139c25e84ad0dc24b9430985510d1a158c0618fff00b20034847848f005e0eba061caed162221d458b40978dc212fc27384eb00b2133425e84ad001a025c05ac6d9133a261c49d89730cbe117405682d5127e1fdc2e990e903fa204c40886350eb6408c4ca89f9060a02c405a897c815b4b943098797131d025e37084e7012e13ac02c84ad001a077c4838f5b015a4b9430989fb140227942a88874812f025c13e867501e502e60008504816f016428040b3a1f2012a057c3510021029e122893e814725cc00e899880fb01f41b140a1927e05b40bb40918ca602e2045c2c9029901c679f809080db039c31440658b42038a031c2730c6618e4153869080c30a9c03684fa80bf1374137405d84d211e202ac2a91019010638d80b2807303ac461402981d6069c7c7401f87c20722008cd9300223b1c00f8ebf077601740508d3a803f0044014837923ad004602e8d3b0052336409f80111bce029c00f81130052004444b401f81ae004602e8d3b1d9a00440cf8d92802313ac014812d0072058c0e3802919b213ac76584731d760f5400f82151d9a13d4760805d1a76040409f8d93002202a475f40398072246a008c3b9119a104c24680110e8e3dc201cc4eb02c600a47bb81848053364c02e8d3b0052067c766402980ba34ec082806501463b0401484f500ba34ec0208ec6805300a47638065014613d4760402980ca028c760802909de3b2a014c71d00523124394803922c22f0201cc05d1a760414044817d02dd00a602e8d3b020a01940518ec101f2056c045803900be018402a80d501b22f04735806d00e23aec1e99123003e43cc031802918860e3a038c0a31d8201940ad806d1d9e1c8c3be87410e921c7407c805d1a7601c472480af1d7e0f3400f805104663a7471481cd0a2a079414a81230ab902be29980c280e301940518ec101f2056c02e8d3b008a237c11683cd1d7e0ddc06186e30a62072c10682ab051500e6045805d1a760514390870d0e3a041403280a31d8203e40ad804523ca0a540388e6b00da3b3c8728e290466007c1e983cd1d763afc01c83770186087437185311c92072c106407180ba34ec0a2870d00ca028c76080f902b601148718e4900e23b3c1e4822721ca47a48d48e291d7621fc5e040a380ca028c27580a3015709f42624041972e0102051cec7078a017469d8d9301433b340cf8316810b067c057406583de057c02e8d3b1bce3b340cc80a700ca120408d8097005a03fc6c98497239602dc75f87211d961e04273909b1d823aec20981e680cb3b340f78de7014e057c02e8d3b1bce066408d8097005a009407f8d9300ca3afc1a6848d02d2472c891872121363b043c080ab1d75019633292e080bb0284051808500ca379c76680dd01b6339c8da8cd91b26051c02e8c49035a3aca06dc06501af379c07a8ecc814701946f380d719b2051c051850309323afc76084811d9a037406d80f5832a364a06ec065025d036e04280651bce449c399877f03ce48d475d83752135035e05180650a06126c04b40a380ca07bc2738f9a810b054c0328897010a379c76680a31b2502160c780651bce054c66c8147112e035c05381c30e661c9c66c8d930206019444b816f010a02248918bc081af01942078ecd1d82140c2098140814f037406b80f5178102860f780659d9a064c76080650142105c2f78c48814301940838d9303263b0476680a70902063c0d38c4901b64464387877309c101960a480a723ae) (ReplayFast.packedGroup 6 0x131c0b88795163d04c64f782f524f23e6c0588953002a1314263865f04fe162c071812f014614a48b884d910ee160a08fc2f502621b8434586891f361314263927908ce038c2c58d4d0dae04cc0f688a30f2a05c4058894712a6044c08f41338d162c7458f413185ea4062086c567021a25fa071c38108ce038a08dcdb705ea36c208bc29506ce3b82005c9ef1446002c49784d5142d002e00581011435002e4f7800b144a120408d8a21144604c44d084dd022d04c64f780bf125d046e4f7800b144a288c0988133023615d42e585d1143e286422786ab0ffa3cd47a88a1b23da49cc4d0413393de191451141318016289450685d3023727bc0058a251446040450d865f0ce224ba005c92f02361b5c8528a1f0202286c00589a11f4e00bc50c83b303fd002e36b82670015046e36b80c28017002c17791e71442046c506412f92d200744bd40c393de030a057c9ef015d04b66d58cf302f22f6a093c15703ed048e6ed817f1d2d0486260829a808726140218988823f266c2e18962823b27bc1aa4043808624d2030c50109f6245c596816300c1044e00e811282370b7c0a5411392ea010c49841118ad2025c0424105812e0002081c2f5004102d605a80dc8203040407e8f9a8203040417a8f9a8203040480080b50cce003418881c1001e2562080c0b5001a049205ac8af08be3d34080810302aa117c26583ef0cce02d400741039f3603f41884101803a253a07fc19f0342300a07dcc41033a34ca07ccd8514d23a9a07ac3c5103501fe11684aa80f7164c2c48597051d00c62b2807f00f6178c5c782e90742082401840f38e0248da071c3ef0061037600981ee806b04fc01a40db8cf2061a06bc0011e61030e1a98010806b011401a9098810316cc2ee8569085a1b84061922b0102182a058c161016102d60178002810b1b8400b869680ef01dc0aa84f116da058c03b84f117ba01dc2788be300ee13bc278808517ad01de0e280d702b6058c06d80dd00ee2f4c0aa8b69010a2f7a03bc0dd01ae056c03b891b02f602d44618b38816b056c0bd8b57078a035c41e84170169037606b815b02c6036c06e84f917c103760ad846d09f22d8206dcbd916b205ec48d40d781ae058c0ad80db033e2d745ef846d17b5036e06b815502b6058c5a28b6708da2da206bc15501ae13c45b640d7833e4ba206ad0ff23aa0ab42db81f2816b13443a5408d8342067c603405d833a31aa02dcc1703463422007c00b039202c400786d7116a1b5c02d86970ca21b648528e36801f048400591f10406060c007805d004713c4008400f801647c41018183001e008c278883c804702c405a838b0d2e002c90391f1040607240c180eb01f2003c011808d0ca210d41aa80f901d6244c71b8f7f0a4623d4265408d8d2e0e2c1a88355049e1a4c332808d1c6e16ec1468291086a3f6c15d408d922610d2011c64f0dba1a4c34b866509ae193c21092211c6d003e05880b500160354278869704e60724075920709ae0d441aa800f070e003409385431c6e008c7bf8366801f002c06a84f109ae02c405a84cd039203e407591f10406060c903813901ae273c005808d06a20cc41aa800f1562136c553400f964609d417b800f14890236588808d1415035e34b80f901d601c41a88355049e002c1c5827301d6035c14680db06ce044401784cb0b220fbc15d81d50061036e13c855f0a3e16544d440d78b16132a06ac0b50016072407c80eb23e2080c0c1920709f61b741a88355049e131c12884c508ce09c42c883ef11ea036c1b340b58016072407c80eb23e2080c0c1920709d613dc09080d501ae0d8c1b3833104aa06141aa80b5067220f417b88a1023e131c12884670b220fbc47a80db8576073c01840d789ee13ac0c280d504e20d4206ac4f709d640fa04dc09b072502f6278890a8163002c00f40ad82c2001a047d08f01ae134c2b3408d89ba2b0a039c225043638fa00cc3b324ed005e0468019002e03ac88940178bb6113c0b086e1002e07245968ff901a90066046808f02c2006427786e1002e2cb452b84ca80bf077c05686da8033023404780f7038e03ac039805f0032246c00686e1011a13bc36c861325ca158c8a7813301621a0c33b81b50e561b84006826f13d102c626b918501621974847872b026102c611589e68033023407b86e101d6023c2778613001a158c8a7855125ca1b6400c80bd01b6136c26f84d701622c4206dd185044102f604680f70dc2023c27786130aa24b9436c80db09ae02f458140db811a023c27786e101ee184c2a892e5001a036c26e84d715262bbc97e8af481b7017c32e808d01ee1b84075808f09de01cc09986130d06071c0068677036a158c8a7855125ca156c07880db152625dc5288aef10de1b0c2d48a2b102616dc147929b2096077418585190c9629e206dc6e104dd017e04680f70dc203ac04784ef00e604cc3098683038e003433b81b50ac6453c36c80dd01b62bfc02f8af081b7036c53283131615036e1b384df17d101ce046808f09de1b8407b86130d06071c00686770ac6453c2a892e501d601e403d86d902c206e400c832500c607f40eb82a518da1b9445582410b3a1acc03980db01bb1cac4f640dba61206ca039c073158602c405e80c989b6088205ec28515b502c61678a9280e701cc86586ac80e7423c0588813202e))) (q (q (ReplayFast.packedGroup 6 0x5e370853f080a12b400b40bb801a027a05bc06300160d6440287fd100e1e2479a872f0dc20034008811d0ca6002c48d86d9016e2a4c4f3865f04ca202c7f289ab138a278488986650ac6081c06082a2816f1b6400585af1236018c006809d017602dc4e283e30c06102c1c187a313ea202c50140b78016027437080632226092405b81b901d6072403b8188817710f42278f69138902e63468016816704040bc409f9016271a048c101017d022e6ac8f25033e36ca00cc4f90031016e33f80ee809b0c84025c03b003500fe48180ff00b5006e0b4801b002a006c4ae803f0cc6012c32980bb12b207d4349832501160392025c13900360054008401b809601342e880bb0dc2006c031857c80972564206804a8107174c06280050ffa185c353404d8106013409789590b4202cc26692788107257479d8950809b02ec370801b00c600fc32d866512ba00142e58956807f198c00dc00d12a6018c05d869f0036013404181530262024428385a9128e04e4175864b007e3cec0a6865f013e13ac53f8f40813f141c0a980170d2e154437c403f82a605741f1803e8107013400d800d12a602ec041896d0122251c23b86d91321024632980cb0191020e05c801b257e0134006895300c63e5c402901f0122251c32980cb01921a4c348896909ea15442b1809f0db2020a065c0170d1a0cac25e84f500ce184a048c06301763e5c3fe8f6b100a412c00d92bf001a254c23b8297227624fc04886d91279032600d8f550d261a4427584f50ae2045444940b9889e006c95f809f1e76257204fc0bb0952030c489893e809b013422780b9097e0ae4061404d803600344a98063009a25b40a989690b4e190c35587fd1e6a1c444058974809b006c0068953017601340ae83e30262141c2d4803f813e24fc01f86d9029900fe1f185d109b2202c40991c102d6244c89c843d0aa2158c01f815e813f1a7c12185d50db21f4c118814c8037194400d404d80c602ec2d6804d013e24fc25486d912fd027e2ee82c512f23e5c402904b0186024604f9181227101362d680630176004406186ad02721ff41b6893f0bba244c04f9139047a08dc026809080371e8c00d856921160f54348820b214e069205dc0cb12ce1b6405d80c8819702ec4b0810112a6202c40786e70195032606489628197059c7d8895e81773cec4b3810112a6038c05d8205123502ee79d896702ce038c06180cd019602ec0e284fb057213344b1862f0095038e17a9278819b032c05d81708197059c157927881773cec4b3844f12c6059c05d895e8193007454040c58486174c360402d86ae368c093806f040e46842318025005a199c1f090090d0a0c048ef80c51e7e032a062c255057617a41d684a081570474008409f8bba16dc489829905a5020e3fc899680d703dc8a840658d2a000c347405d89d602aa027cdb700ba3572021c1c9006302fc01d84f70679009e68781a31839006634982ed0d1d001e177829c8007001c195832d0d16000c000801909fa0afc08081770dc2009a00cc00700321a2c33f867300060004370832b065a05c415f81bb02021b5c0188027802a09fc4458027014500c69218363041d0066345867f0ce6001c00180010dc20cac1968031057e06ec00c8c330709006608086d7003100c6345800302e1009e06288ca8033028c00a811304fe222c32291bb1271000e003832b0ce61a2c344802707d20fb41f7829b03f2117c14380e30dc213e4001805101ee4b6c17281eb0031000e37086d7004e19cc003829b01c60fbc00183e924d604842c8858b065a19fc0fb8031042e3fcc1b182bd00ea156472d40318ce6001c013829b050e372c22f83ef00060fa493581210b32162c196830d06163ddc146803123e23e82018c4f90dc21b5c3458689006220f400a87d1011e0e8c5d640319236010c064812e804f13c4263400389e2131c36b84f90062001c33984f104a2096c0138003050e0fa433f832d0656457410886890c1e05dc09780a3002a17443228065009d00c6003867309e2094412d802700060a1c1f4867f065a0cac8ae821105ba00ac345868900a203dc27c8019006232c417280cd248646da003c11f028e01ac31e80830676027c0b0800709e2096a04fc147013e01ac1f0845f08ce4a8431e91e705ea49e426383ef0b0101ae0a3806b058d023e4f7808e82f327bc84740d993de0362051c9ef014505de4f781de817f27bc05f416f93de0d4a0b6c9ef139905ae4f7893a82d327bc4ad416793de25920afc9ef132905764f7897c82a727bc4b9414d93de26720a4c9ef15d904c64f7898e813f19fc3398147023e052419c809f0422049c098868b029a02c40b08f8122fe13c436b91f10dc249e407584c70152486c097810d044105360cd82f5098e49e41f783e101950526138814793de0d4408f414181be410a09cc9ef06a104c64f7811f02620d42003c0072462076a098c67f024e04c2099c9ef116104c608f813120121a2437082f5002a22bc93c82e3255e0ce41638fa1171e1b7c40786e713de246c92289cc826327bc09889b50c8a1b5c37089ef136e26d417a89b3115e49e430d85a1089a26ba098c9ef06620c943708015115e0bd493c813105ee423c7a38277137504c64f785d321a6108c4078c470dce4914179411f8dc20bd433f8673013e047c34586890262) (ReplayFast.packedGroup 6 0x427a004c00b002a007c5ed8f1101c200cc10191f1008a110c20783b10012043c01490c7226243bc76e8d53006e3a9415980d500e61bd2022c3b9077e3c2c7d28ef68083002c27c8f22804f00540058003003e354c096819d218e318a00fc20323e2000c0c1916102aa095a00ac00b002a007c27b84f900b6046c6d58da7004e35f42f98db50cf619bc236813b1911009e00a800b003e13dc6d5811b240e056c2368c88803f36dc00ac015003e000c013803d8016009608090f0802b007c005820322c203ac01490c72262072409e8163004203f46cf80d50029007e00582f50072007a010c0390015007e001801305ea00fc08086d705ea001600180050021004e17a8012802b36bc0108d0f170a361c6d48c8d090e011409582250081004693c810c800b134c563927901660012005c0110016000c000819b002713147cd86d48023002c001819b0202339a005c1010022004c0058003002a140427e805b0d0e01bc03c88c2802b0bd40f840138022339c0b8401181fa015a006c095084e1cea005c0a50362000a003c07100c9001606c84d3003d000e0b6800d000a004c4e780030202002c003865f1379002e0b6864704024622003c5c5080e05b2001c003000b00144e04003809a000c31b8f4f138a011c080891b02da00342699175100a1ff43c48f35013e00544f380111f920d1c00540038202013448d82ef0ca605b40f1845b08ce134c003800b21a2201440186cb0f7e1e7c00682cb10b2009400a80031ada17142a88ba900ca12b427b8159031622f418f81dd04c2026404e8d610302212454984d9045204a43228474804b0b2c0128ba500790136080816d05ea004402c804d068e002c012800c809b00140b689d5005e030c540925b0722275c537853f1e02121c8788d48804b0b2c03e8020800b001435e8015205e0132002c0a10136002c0b689cf0202271c32f918900aa0014099891a800b05b40418005135217441258024814319140b6409b82da0284531801501350286006816c8137097419880c2804b07a44e240138bda004a006c00d0049025e0828024811f4ad4012406180c2009202fc05f0049021604280248103025c012407f8bda028a03ec5ed241101ee2f692c680df17b40ba406b8a920092031c6d9004901762f690c080b71b8401240558b6e0092029c571004901462b78024809b467c1af80478cc61c440094043927e0c840484013808e198c01286d701d217940538043233a085c00990a5005e080c8f885890b221d9c03286930ae602c41858292809334b46be819d1875011e36b8295004a07d4164802100d60c548a8401989ea0062003c347000d010e36b80b4805b0f9c05f400980122dea012c1250202013405f8958802f12d406b4009802e0094049802d004a002400b80cf004a002400b805501260acc021888e805b08bc0374017804a024c0d381ad002e0aa4049888f1dc60c0433986530126055c0248ed51d620c1c0234017804a1c5c00b80091f06024c0d6818f00a6012476a8d9d178e38b40168e7304be1bfa00bc093034e01246fb8009035a00940168017111e0c044e581570ca60c1c2a38047829e0ac2016d02b01da45bc03f85b70b0d00960048093005a00940d390ee804b011c049805b008e3704004802d101a034471f8025008e024c6d18050805b011c049802d00b706b4725402d808e392c0238093055a38fc02e8dc100b60da4721802d065601ba02dc04700ba0ab471f804700b6370202ec0090126010e021926a80b7011c04983691c86016c728405186d2390a021c025216d002679f8051012600240298047236a010c0c781a7018e3d34318863705ba337c6ce8e4b1bde1c5c0b982ff0215014604981ad1e7e010e36a8f4c807737e429288be806f050c09f8cc48063134c047801f89a20522007c4f709d6058c007801f006200dc101818300ba061400d4037801e007c018803709ee13ac0b181c7015e17648bd825a806312cc8f880310035007e10b800f801e12f400f81c705ce13ac0b185d9046a096412d401f806e003c1a38163003d003e25a805d0d0a003c27b84eb02ca006c195804300761022021d12f056a12cc05f400f80a200dc27b800f047208d43a190a0801f040401b84f702c6018c10b801b001e010c32980f10512243c18486c90c6e036a031c0f700d10146031919f00a201ec00d835b040501ee01b816300360d1c1974051a33e040401b84f702c6003c1418653060e3ddc06d807b255100de27b8037015a0c2c0084037820213dc27a868d097a19e401b805d09d6058c01d805101560cac0f1818311d2224c4a7405186620144309800f0656060c26482f7107900ee00d803b00f900de01b806381ee08e4034403789ee13d401b80b90c2500de031829500ba13dc27a80811c5e3384010821f006e3b6c07383250d0a19e434682dd11723b946a283c7008a04fc01a911104460b4417e83028103467c02e84f709d613d40b180bf001e47c410191310186060c19882ef0cf21a34264809b05ee227c2224063a33e017427b84eb02c6018c05f91f10406060c2044063996213dc27580211dc2018c05040178022000c091400d816e16dc48d86e1001a1b6409a89c5002e2a4c5e589e6802f02dc2db86e1026a271436c891b00c6003496887fd1e6a02ec4fe8017140602040888117136d)) (q (ReplayFast.packedGroup 5 0x14c1738004800f000400184c5098e18c431b805b00320182000c005020200040258177008e001a001c1010006002c031400380060024002805f00362e6c00780fd001a131a007c00902e2020402d8500801300140008091000f0074549815317ca25d2001c009000e000a005c6d701b9001e003819a801306bc003c0050002001c17a802d00b201fc04b4007800e021c0b8400781fa096c43284ff04b600ac000813700f6016a000c3e91e76001c00b8001097e12f4004800524f23d34017809101fa0bd431886370212006c93987a10296010a004c001000e016c040808e8003001c0009278800f3cec003801b01220012003c00517323d3493c81ab0c6218dc07e84eb000d001600a80030012067c0058005001e004401490c709d647c46aa8c7508de091c6a44011800a000c00a8009033e068401e8c06801f0014005820323e2000c00a80090042003c0468713096a13ea007c021000a00240058003158e131493c80110c6218dc01882a108c1001600582f50072002c17a84f700060054004819f0342004c01f8c01000a18b4333846d02762f9a002c6d705ea0014004c00b004a003c00180750012002c8638cdf003e11b4467401f801e002c2788ee2801f002c001800f0046007c278804e803f024c00480150016000c01f804f09f2009c0cb803501c20ff491b87050f3611b400f815b240e0124036803302a2051407d86891ab500ce1fe83c501c248dc382879b089200cc08c403598be06746a74027801200540058003063a11b400f4023801e00540058003009e0bd401f817d02f6065c18e801f97e20674639400f80164584863800f017a20f2007c00b22c2005407581c900ee080c06a9131218e0024001800f003e008c3928093037213e401a8037004e31cc2368d56806f32ec2368e8e804f08940134035998a11b407c402781be00cc0138cf719de0ff407a80f2804f037c0448033004e09740a083c508da4a0a013c16f023a0ce417d831f006a0f241e083c51e321494778402380160024863800319fa11b4045401f802a002c8b080eb039201dc04480092262431c3928093095a13c407e81030d2e3574754822501be00cc2568f1b19fa0f140a0803504ba00ea007c00b0012431c01184ad168d0026005820323e2000c00484f5001e13dc03484b500ce03ac00f86750d020a84027401f916601aa004c0150016007c0048027020e04b2004cf2305ea3e6c0058015003e2f6c0208f1101c23c8c17a8f1f07fa48dc382879b0e02016c8f88009015219940058015003e2f6c07092370e0a1e6c10191f11e160ee4069844318c6103c89890ef1dba285415982b700ba) (ReplayFast.packedGroup 0 0x30002001c275808500a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26527 : (runProg 6 (evenMask 217) (s26527,get4 s26527 0) p26527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h42 h64 h77 h78 h91 h96 h102 h109 h111 h112 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u106 := (R u42 Z2136 42)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s26527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),Z5045,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1942,Z6912,Z1942,Z1942⟩,⟨Z2897,(R Z7480 u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z173 68),Z4174,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R (R Z5419 u27 27) u91 91) u102 102),Z1119,Z1119⟩,⟨Z2189,(R (R Z7059 u31 31) u77 77),Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7667,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4677,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1308,Z5748,Z1308,Z1308⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7173 u77 77),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3375,(R (R Z7816 u64 64) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z665,(R Z4870 u78 78),Z665,Z665⟩,⟨(R u65 Z1703 65),(R (R Z6776 u77 77) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R (R Z7343 u30 30) u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3984 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5098 u27 27) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2001,(R Z6936 u30 30),Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z7508,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z250,(R Z4266 u102 102),Z250,Z250⟩,⟨(R Z1154 u31 31),(R (R Z5459 u27 27) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2236 u111 111),Z7080,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3158,(R (R Z7702 u31 31) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4740 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R Z6222 u111 111),Z1339,Z1339⟩,⟨Z2600,(R Z7212 u111 111),Z2600,Z2600⟩,⟨Z3427,Z7844,Z3427,Z3427⟩⟩,⟨⟨Z720,(R (R Z4906 u27 27) u91 91),Z720,Z720⟩,⟨Z1794,Z6804,Z1794,Z1794⟩,⟨(R u53 Z2755 53),(R (R Z7374 u77 77) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4050,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5218 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2046,(R Z6989 u111 111),Z2046,Z2046⟩,⟨Z2946,Z7576,Z2946,Z2946⟩⟩,⟨⟨Z317,(R (R Z4349 u27 27) u91 91),Z317,Z317⟩,⟨Z1181,(R (R Z5505 u27 27) u91 91),Z1181,Z1181⟩,⟨(R u109 Z2326 109),Z7123,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7758 u30 30) u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4772 u78 78) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1497 u77 77) u125 125),Z6725,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2648,(R Z7261 u31 31),Z2648,Z2648⟩,Z3495⟩,⟨⟨(R u32 Z770 32),(R (R Z4952 u27 27) u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1833 4),(R (R Z6847 u30 30) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z7420 u111 111),Z2806,Z2806⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4116,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1097 u30 30),Z5302,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2123 121),(R Z7026 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7646 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4402,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,(R Z5679 u102 102),Z1231,Z1231⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z7144 u31 31) u64 64),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨(R u124 (R u112 Z3307 112) 124),(R (R Z7793 u31 31) u64 64),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4815 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6747 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2694 124),(R Z7294 u77 77),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3568⟩,⟨⟨Z882,(R Z4997 u102 102),Z882,Z882⟩,⟨Z1871,(R Z6880 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R Z7449 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,Z5053,Z956,Z956⟩,⟨Z1948,(R Z6917 u77 77),Z1948,Z1948⟩,⟨Z2904,(R Z7485 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z180 1),Z4186,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,(R (R Z5426 u27 27) u91 91),Z1123,Z1123⟩,⟨Z2198,(R (R Z7065 u77 77) u111 111),Z2198,Z2198⟩,⟨(R u124 Z3096 124),Z7676,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4690,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,Z5809,Z1316,Z1316⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7184 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z7822 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R Z676 u30 30),(R Z4875 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u42 Z1729 42),Z6781,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2737 117),(R (R (R Z7353 u30 30) u31 31) u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z5136 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2010,(R Z6945 u64 64),Z2010,Z2010⟩,⟨(R u57 Z2928 57),(R (R Z7530 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4298,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1161,(R (R Z5475 u27 27) u91 91),Z1161,Z1161⟩,⟨(R Z2240 u111 111),(R Z7085 u30 30),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7731 u64 64) u111 111),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z515,(R Z4747 u78 78),Z515,Z515⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6454 u30 30),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2608,Z7230,Z2608,Z2608⟩,⟨Z3443,(R (R Z7852 u64 64) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z737,(R (R Z4922 u27 27) u91 91),Z737,Z737⟩,⟨Z1808,Z6821,Z1808,Z1808⟩,⟨(R u53 Z2759 53),(R (R Z7387 u64 64) u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4075 u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨(R Z2056 u48 48),(R (R Z7000 u30 30) u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7596 u30 30) u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z328,(R (R Z4355 u27 27) u91 91),Z328,Z328⟩,⟨(R u32 Z1191 32),(R Z5530 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z7127 u64 64),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7763 u30 30) u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4787 u78 78) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,Z6733,Z1533,Z1533⟩,⟨Z2660,(R Z7271 u64 64),Z2660,Z2660⟩,Z3505⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4960 u27 27) u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1838 4),(R (R Z6855 u31 31) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7429,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4126,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1102 u30 30),Z5309,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u42 Z2140 42),(R Z7033 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z3036 121),(R Z7650 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4490 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R Z5701 u102 102),Z1235,Z1235⟩,⟨(R u112 Z2492 112),(R Z7155 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3333,(R Z7800 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z600,(R (R Z4838 u78 78) u102 102),Z600,Z600⟩,⟨(R u32 Z1623 32),Z6760,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2703 124),(R (R Z7298 u31 31) u77 77),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3589⟩,⟨⟨Z890,Z5003,Z890,Z890⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6886,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2848 117),(R Z7455 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u91 91),Z5064,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1981,(R (R Z6923 u31 31) u77 77),Z1981,Z1981⟩,⟨Z2909,Z7495,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z208 65),Z4210,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R (R (R Z5443 u27 27) u91 91) u102 102),Z1127,Z1127⟩,⟨Z2212,Z7070,Z2212,Z2212⟩,⟨(R u124 Z3100 124),(R Z7684 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z436 u77 77),Z4714,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1329,Z5816,Z1329,Z1329⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7190,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R Z7834 u111 111),Z3412,Z3412⟩⟩,⟨⟨Z706,(R Z4893 u78 78),Z706,Z706⟩,⟨(R (R Z1763 u102 102) u106 106),Z6787,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2744 117),(R (R Z7360 u30 30) u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4025 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5164,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2024 u111 111),(R Z6970 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2933 121),Z7540,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,(R (R Z4314 u27 27) u91 91),Z281,Z281⟩,⟨Z1165,(R (R Z5480 u27 27) u91 91),Z1165,Z1165⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7094 u64 64),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3200,(R (R (R Z7738 u30 30) u31 31) u111 111),Z3200,Z3200⟩⟩,⟨⟨Z532,(R (R Z4756 u78 78) u102 102),Z532,Z532⟩,⟨Z1447,(R (R Z6558 u30 30) u111 111),Z1447,Z1447⟩,⟨Z2613,Z7244,Z2613,Z2613⟩,Z3465⟩,⟨⟨(R (R Z754 u77 77) u111 111),Z4931,(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1816,(R Z6829 u30 30),Z1816,Z1816⟩,⟨(R u53 Z2763 53),(R (R Z7392 u77 77) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4088,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z5259,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u112 Z2065 112),Z7009,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7631 u64 64) u111 111),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z333,(R (R Z4364 u27 27) u91 91),Z333,Z333⟩,⟨Z1205,Z5555,Z1205,Z1205⟩,⟨(R u42 Z2366 42),(R Z7132 u30 30),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7773 u31 31) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6738 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2666,(R Z7282 u64 64),Z2666,Z2666⟩,Z3530⟩,⟨⟨(R u65 Z843 65),(R Z4967 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),Z6863,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z7434 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4143 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,(R (R Z5325 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u42 Z2152 42),Z7042,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3084 124),(R Z7656 u31 31),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4499 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),Z5720,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2496 112),(R Z7162 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3351,(R Z7805 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4845 u78 78) u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6766 u77 77),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u124 Z2710 124),(R (R Z7304 u77 77) u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3596⟩,⟨⟨Z901,Z5010,Z901,Z901⟩,⟨Z1928,(R Z6898 u111 111),Z1928,Z1928⟩,⟨Z2869,(R Z7459 u31 31),Z2869,Z2869⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z5091 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1992,(R (R Z6929 u77 77) u111 111),Z1992,Z1992⟩,⟨(R u57 Z2916 57),(R Z7503 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z228,Z4240,Z228,Z228⟩,⟨Z1132,(R (R (R Z5452 u27 27) u91 91) u102 102),Z1132,Z1132⟩,⟨Z2224,Z7076,Z2224,Z2224⟩,⟨(R u124 Z3104 124),(R Z7691 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z461,(R Z4735 u78 78),Z461,Z461⟩,⟨Z1335,Z5970,Z1335,Z1335⟩,⟨Z2582,(R Z7199 u111 111),Z2582,Z2582⟩,⟨Z3418,(R Z7840 u111 111),Z3418,Z3418⟩⟩,⟨⟨Z712,(R Z4899 u78 78),Z712,Z712⟩,⟨Z1787,Z6791,Z1787,Z1787⟩,⟨(R u117 Z2751 117),(R (R Z7365 u31 31) u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4034 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5207,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2028 u111 111),Z6976,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2938 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z304,(R (R Z4334 u27 27) u91 91),Z304,Z304⟩,⟨Z1176,(R (R Z5499 u27 27) u91 91),Z1176,Z1176⟩,⟨(R u124 Z2276 124),Z7114,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3207 u125 125),(R (R Z7745 u30 30) u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4764 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1474,Z6713,Z1474,Z1474⟩,⟨Z2639,(R (R Z7254 u30 30) u111 111),Z2639,Z2639⟩,Z3472⟩,⟨⟨Z758,(R Z4940 u102 102),Z758,Z758⟩,⟨(R u4 Z1825 4),(R Z6838 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R (R Z7397 u64 64) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4106,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u102 102),Z7017,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2981 121),(R Z7642 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4368 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1221,(R Z5659 u102 102),Z1221,Z1221⟩,⟨Z2418,(R (R Z7136 u30 30) u64 64),Z2418,Z2418⟩,⟨(R u112 Z3298 112),(R (R Z7784 u31 31) u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,Z6743,Z1594,Z1594⟩,⟨(R Z2690 u60 60),(R Z7289 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3538⟩,⟨⟨(R u65 Z854 65),Z4977,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),Z6874,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2834 117),(R Z7443 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4166,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,Z5364,Z1115,Z1115⟩,⟨(R u42 Z2159 42),(R Z7055 u77 77),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u124 Z3088 124),Z7661,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4538,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),Z5742,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 Z2500 112),Z7168,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3357,Z7810,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4853 u78 78),Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z6770 u31 31) u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R Z7337 u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3619⟩,⟨⟨Z913,Z5025,Z913,Z913⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,⟨Z2882,(R Z7473 u64 64),Z2882,Z2882⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),Z5046,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1945,Z6913,Z1945,Z1945⟩,⟨Z2898,Z7481,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z174 68),Z4175,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1120,(R (R Z5420 u27 27) u91 91),Z1120,Z1120⟩,⟨Z2194,(R Z7062 u77 77),Z2194,Z2194⟩,⟨(R u124 Z3093 124),(R Z7670 u111 111),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4678,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),Z5752,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7176 u77 77),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3376,(R Z7817 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z667,(R Z4871 u78 78),Z667,Z667⟩,⟨Z1712,(R Z6777 u77 77),Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R (R Z7344 u31 31) u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3986 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),(R (R Z5100 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2002,Z6940,Z2002,Z2002⟩,⟨(R u57 Z2922 57),Z7510,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z251,Z4290,Z251,Z251⟩,⟨Z1157,(R (R Z5460 u27 27) u91 91),Z1157,Z1157⟩,⟨(R Z2237 u111 111),(R Z7081 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3179 u64 64),Z7708,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z493,(R Z4742 u78 78),Z493,Z493⟩,⟨Z1340,(R Z6234 u77 77),Z1340,Z1340⟩,⟨Z2601,Z7220,Z2601,Z2601⟩,⟨Z3428,(R (R Z7847 u64 64) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z723,Z4917,Z723,Z723⟩,⟨Z1797,(R Z6805 u64 64),Z1797,Z1797⟩,⟨(R u53 Z2756 53),(R (R Z7380 u77 77) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4054,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5220 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2052 u48 48),(R Z6991 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2951 57),(R Z7585 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z322,(R (R Z4350 u27 27) u91 91),Z322,Z322⟩,⟨Z1182,(R (R Z5508 u27 27) u91 91),Z1182,Z1182⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7124,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7759 u30 30),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4779 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1498 u77 77) u125 125),(R Z6728 u111 111),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2649,(R (R Z7262 u31 31) u111 111),Z2649,Z2649⟩,Z3498⟩,⟨⟨(R Z780 u48 48),(R (R (R Z4954 u27 27) u91 91) u102 102),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u4 Z1834 4),(R Z6850 u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),(R Z7424 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4118,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),Z5303,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2125 121),(R Z7028 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7647 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),(R Z5694 u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2425 u45 45) u48 48),Z7147,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3319,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z590 68),(R Z4822 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6749,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 Z2697 124),(R Z7295 u77 77),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3581⟩,⟨⟨Z885,(R Z4998 u102 102),Z885,Z885⟩,⟨(R u53 Z1874 53),(R (R Z6882 u64 64) u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),Z5056,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1949,(R Z6918 u77 77),Z1949,Z1949⟩,⟨Z2906,(R Z7486 u111 111),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z186 1),Z4190,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R (R Z5427 u27 27) u91 91),Z1124,Z1124⟩,⟨Z2200,(R Z7066 u77 77),Z2200,Z2200⟩,⟨(R u124 Z3097 124),(R Z7677 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4692,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,Z5810,Z1325,Z1325⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7185 u77 77) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z7824 u111 111),Z3385,Z3385⟩⟩,⟨⟨(R Z677 u30 30),(R Z4889 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1735,Z6782,Z1735,Z1735⟩,⟨(R u117 Z2740 117),(R (R Z7356 u30 30) u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4001 u78 78) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z5139,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2013,Z6953,Z2013,Z2013⟩,⟨(R u57 Z2929 57),(R Z7533 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z277 u102 102),Z4306,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1162,(R (R Z5476 u27 27) u91 91),Z1162,Z1162⟩,⟨(R Z2241 u111 111),Z7087,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3183 u30 30),(R (R Z7733 u30 30) u31 31),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4749 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u124 Z1435 124),Z6469,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2609,Z7232,Z2609,Z2609⟩,Z3445⟩,⟨⟨Z739,(R Z4925 u102 102),Z739,Z739⟩,⟨Z1813,Z6823,Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R (R Z7389 u77 77) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4076 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5247 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u112 Z2061 112),(R Z7001 u31 31),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2955 57),(R (R Z7602 u31 31) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z329,(R (R Z4356 u27 27) u91 91),Z329,Z329⟩,⟨(R u32 Z1197 32),Z5533,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R Z7128 u30 30) u31 31),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3259 u125 125),(R (R Z7765 u30 30) u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4795 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,Z6735,Z1535,Z1535⟩,⟨Z2661,Z7272,Z2661,Z2661⟩,Z3524⟩,⟨⟨Z811,(R (R Z4962 u27 27) u91 91),Z811,Z811⟩,⟨(R u68 Z1848 68),Z6859,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),Z7430,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4130 u27 27) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z5316 u27 27) u91 91),Z1103,Z1103⟩,⟨(R u42 Z2147 42),(R (R Z7035 u64 64) u111 111),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z3037 121),(R (R Z7651 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4491 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z5703 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2493 112),Z7158,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3337,(R Z7802 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z602,(R (R Z4840 u78 78) u102 102),Z602,Z602⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6761 u111 111),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2706 124),(R Z7301 u77 77),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3591⟩,⟨⟨Z895,Z5006,Z895,Z895⟩,⟨(R u117 Z1913 117),Z6889,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2857,(R Z7456 u31 31),Z2857,Z2857⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5071,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1982,(R Z6924 u77 77),Z1982,Z1982⟩,⟨Z2910,Z7499,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z213 65),Z4230,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,(R (R (R Z5445 u27 27) u91 91) u102 102),Z1128,Z1128⟩,⟨Z2217,Z7071,Z2217,Z2217⟩,⟨(R u124 Z3101 124),(R (R Z7686 u64 64) u111 111),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z440,Z4718,Z440,Z440⟩,⟨Z1330,Z5855,Z1330,Z1330⟩,⟨Z2560,Z7191,Z2560,Z2560⟩,⟨Z3413,Z7835,Z3413,Z3413⟩⟩,⟨⟨Z707,(R Z4894 u78 78),Z707,Z707⟩,⟨(R (R Z1764 u102 102) u106 106),Z6788,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2745 117),(R (R (R Z7361 u30 30) u64 64) u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2025 u111 111),(R Z6972 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2934 121),Z7546,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z301,(R (R (R Z4322 u27 27) u91 91) u102 102),Z301,Z301⟩,⟨Z1172,(R (R Z5495 u27 27) u91 91),Z1172,Z1172⟩,⟨(R u112 Z2273 112),(R Z7108 u30 30),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3204,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z540 u91 91),(R Z4757 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z6565 u30 30) u64 64),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2623,(R Z7245 u111 111),Z2623,Z2623⟩,Z3469⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4933,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1817,(R Z6830 u31 31),Z1817,Z1817⟩,⟨(R u117 Z2780 117),(R (R Z7394 u64 64) u77 77),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4097,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z5262,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2066,Z7010,Z2066,Z2066⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7633 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z334,(R (R Z4365 u27 27) u91 91),Z334,Z334⟩,⟨Z1212,Z5558,Z1212,Z1212⟩,⟨(R u42 Z2367 42),(R Z7133 u30 30),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u112 Z3293 112),(R (R Z7775 u31 31) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6739 u31 31),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2667,(R Z7284 u111 111),Z2667,Z2667⟩,Z3531⟩,⟨⟨(R u65 Z845 65),Z4968,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z6870,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z7435 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4146,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1110,(R (R Z5326 u27 27) u91 91),Z1110,Z1110⟩,⟨(R u42 Z2154 42),(R Z7050 u111 111),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 Z3085 124),(R (R Z7657 u31 31) u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4506 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),Z5721,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2497 112),(R Z7164 u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R Z4847 u78 78) u102 102),Z653,Z653⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6767 u77 77),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2715,(R Z7305 u77 77),Z2715,Z2715⟩,Z3613⟩,⟨⟨Z903,Z5011,Z903,Z903⟩,⟨Z1929,(R Z6900 u64 64),Z1929,Z1929⟩,⟨Z2878,(R (R Z7460 u31 31) u64 64),Z2878,Z2878⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z5093 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1995,(R Z6930 u77 77),Z1995,Z1995⟩,⟨(R u57 Z2917 57),Z7504,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z237,Z4246,Z237,Z237⟩,⟨Z1135,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1135,Z1135⟩,⟨Z2225,Z7077,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7694 u30 30) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4736 u27 27) u78 78) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,Z6077,Z1336,Z1336⟩,⟨Z2585,Z7200,Z2585,Z2585⟩,⟨Z3422,(R (R Z7841 u64 64) u111 111),Z3422,Z3422⟩⟩,⟨⟨Z714,(R Z4900 u78 78),Z714,Z714⟩,⟨Z1788,(R Z6792 u64 64),Z1788,Z1788⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7366 u31 31) u77 77),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4035 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5211 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2029 u111 111),(R Z6979 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z311,(R (R Z4336 u27 27) u91 91),Z311,Z311⟩,⟨Z1178,(R (R Z5501 u27 27) u91 91),Z1178,Z1178⟩,⟨(R u124 Z2278 124),(R Z7115 u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3209 u125 125),(R (R Z7747 u30 30) u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4766 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1475,Z6716,Z1475,Z1475⟩,⟨Z2645,(R (R Z7256 u30 30) u64 64),Z2645,Z2645⟩,Z3489⟩,⟨⟨(R u32 Z761 32),Z4941,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u4 Z1827 4),(R (R Z6839 u30 30) u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z7409,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4108,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z5267,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z7019 u111 111),Z2083,Z2083⟩,⟨Z2999,(R (R Z7643 u30 30) u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R Z4374 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1224,(R Z5662 u102 102),Z1224,Z1224⟩,⟨Z2419,(R Z7139 u31 31),Z2419,Z2419⟩,⟨(R u124 Z3301 124),(R (R Z7786 u31 31) u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1595,Z6744,Z1595,Z1595⟩,⟨(R Z2691 u60 60),(R Z7290 u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3540⟩,⟨⟨Z859,(R Z4991 u102 102),Z859,Z859⟩,⟨(R u68 Z1863 68),(R Z6875 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2835 117),(R (R Z7444 u30 30) u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4167,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,Z5372,Z1116,Z1116⟩,⟨(R u42 Z2160 42),(R Z7056 u77 77),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 Z3089 124),Z7662,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4540,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5743,Z1288,Z1288⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z7170 u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3359,(R Z7812 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z659,(R Z4855 u78 78),Z659,Z659⟩,⟨(R u65 Z1692 65),(R Z6773 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z7339 u77 77),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3620⟩,⟨⟨Z914,Z5027,Z914,Z914⟩,⟨Z1937,(R Z6907 u30 30),Z1937,Z1937⟩,⟨(R Z2883 u64 64),Z7474,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z947,Z5049,Z947,Z947⟩,⟨Z1946,(R Z6914 u111 111),Z1946,Z1946⟩,⟨Z2901,(R Z7482 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z175,Z4182,Z175,Z175⟩,⟨Z1121,(R (R Z5422 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2195,(R Z7063 u77 77),Z2195,Z2195⟩,⟨(R u124 Z3094 124),(R Z7672 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4679,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),Z5803,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2506 112),(R (R Z7179 u31 31) u77 77),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3380,Z7818,Z3380,Z3380⟩⟩,⟨⟨Z670,(R Z4872 u78 78),Z670,Z670⟩,⟨(R u42 Z1717 42),(R (R Z6778 u64 64) u77 77),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u53 Z2735 53),(R Z7349 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R (R Z5101 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2003,(R Z6943 u111 111),Z2003,Z2003⟩,⟨(R u57 Z2926 57),(R Z7511 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z254,Z4291,Z254,Z254⟩,⟨Z1158,(R (R Z5462 u27 27) u91 91),Z1158,Z1158⟩,⟨(R Z2238 u111 111),Z7083,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7724 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z500,(R Z4745 u78 78),Z500,Z500⟩,⟨Z1394,Z6377,Z1394,Z1394⟩,⟨Z2602,(R Z7224 u111 111),Z2602,Z2602⟩,⟨Z3430,(R (R Z7850 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R Z730 u31 31),Z4919,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1799,Z6812,Z1799,Z1799⟩,⟨(R u53 Z2757 53),(R Z7383 u77 77),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4062 u27 27) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5221 u27 27) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2053,(R (R Z6992 u30 30) u31 31),Z2053,Z2053⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7586,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z323,(R (R Z4353 u27 27) u91 91),Z323,Z323⟩,⟨(R u32 Z1184 32),(R Z5521 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z7125 u111 111),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7760 u30 30) u111 111),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4782 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1499 u77 77) u125 125),Z6731,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2658,(R (R Z7264 u31 31) u64 64),Z2658,Z2658⟩,Z3501⟩,⟨⟨(R u112 Z791 112),(R (R Z4955 u27 27) u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1836 4),(R Z6851 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),Z7427,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4120,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1100 u30 30),Z5306,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7030 u64 64),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7648 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4477 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),(R Z5696 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2426 u48 48),Z7148,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3325,(R (R Z7796 u31 31) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z592 68),(R Z4824 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1603 u96 96),(R Z6755 u31 31),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2700 124),(R Z7296 u77 77),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3585⟩,⟨⟨Z887,(R Z5000 u102 102),Z887,Z887⟩,⟨(R u53 Z1877 53),(R Z6883 u64 64),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2846 117),(R Z7451 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R (R Z5058 u27 27) u91 91),Z966,Z966⟩,⟨Z1950,(R Z6920 u77 77),Z1950,Z1950⟩,⟨Z2907,(R (R Z7487 u64 64) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4194 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,(R (R Z5429 u27 27) u91 91),Z1125,Z1125⟩,⟨Z2207,(R (R Z7067 u64 64) u77 77),Z2207,Z2207⟩,⟨(R u124 Z3098 124),(R Z7681 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4694,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5812,Z1326,Z1326⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7186 u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R (R Z7831 u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z678 u30 30),(R Z4890 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6783 u30 30),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2741 117),(R (R Z7357 u30 30) u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4005 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z5147,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2016,(R Z6958 u64 64),Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R (R Z7536 u31 31) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4310,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1163,(R (R Z5477 u27 27) u91 91),Z1163,Z1163⟩,⟨Z2242,Z7090,Z2242,Z2242⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7735 u30 30) u31 31),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z523,(R Z4750 u78 78),Z523,Z523⟩,⟨(R u124 Z1436 124),Z6471,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2610,(R Z7235 u111 111),Z2610,Z2610⟩,Z3446⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨Z1814,Z6825,Z1814,Z1814⟩,⟨(R u53 Z2761 53),(R Z7390 u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4080,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5249 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2062,(R (R Z7006 u31 31) u111 111),Z2062,Z2062⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7604 u31 31) u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z330,(R (R Z4361 u27 27) u91 91),Z330,Z330⟩,⟨(R u32 Z1200 32),Z5536,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2348,(R Z7129 u30 30),Z2348,Z2348⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1544,Z6736,Z1544,Z1544⟩,⟨Z2663,(R Z7275 u111 111),Z2663,Z2663⟩,Z3527⟩,⟨⟨(R u1 Z814 1),(R (R Z4964 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z6860 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),(R Z7431 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4141 u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R (R Z5318 u27 27) u91 91),Z1104,Z1104⟩,⟨(R u42 Z2149 42),(R Z7036 u64 64),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z3039 121),(R Z7652 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4497 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),(R Z5707 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2494 112),Z7159,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3339,Z7803,Z3339,Z3339⟩⟩,⟨⟨Z620,(R (R Z4843 u78 78) u102 102),Z620,Z620⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6763 u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2707 124),(R Z7302 u77 77),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3593⟩,⟨⟨Z897,Z5007,Z897,Z897⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6891 u30 30),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2859,(R Z7457 u31 31),Z2859,Z2859⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z5072,Z970,Z970⟩,⟨Z1984,(R Z6927 u77 77),Z1984,Z1984⟩,⟨Z2911,Z7501,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z214 65),Z4234,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1129,Z1129⟩,⟨Z2219,(R Z7072 u30 30),Z2219,Z2219⟩,⟨(R u124 Z3102 124),(R Z7687 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u42 Z453 42),Z4730,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1331,Z5856,Z1331,Z1331⟩,⟨Z2576,(R Z7193 u31 31),Z2576,Z2576⟩,⟨Z3415,(R Z7837 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z709,(R Z4896 u78 78),Z709,Z709⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R (R Z7362 u31 31) u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z5188,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2026,Z6974,Z2026,Z2026⟩,⟨(R u121 Z2936 121),Z7552,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z302,(R (R Z4326 u27 27) u91 91),Z302,Z302⟩,⟨Z1174,(R (R Z5497 u27 27) u91 91),Z1174,Z1174⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7110,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R Z3205 u125 125),(R Z7743 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z541,(R Z4759 u78 78),Z541,Z541⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z6589 u31 31) u111 111),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2634,(R (R Z7248 u30 30) u31 31),Z2634,Z2634⟩,Z3470⟩,⟨⟨(R Z756 u111 111),Z4935,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1818,Z6833,Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R (R Z7395 u77 77) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4104,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),Z5263,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u112 Z2073 112),(R Z7013 u111 111),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2977 121),Z7637,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4366 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1215,Z5582,Z1215,Z1215⟩,⟨Z2368,(R (R Z7134 u30 30) u111 111),Z2368,Z2368⟩,⟨(R u124 Z3295 124),(R (R Z7779 u31 31) u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6740,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2678,(R Z7286 u64 64),Z2678,Z2678⟩,Z3534⟩,⟨⟨(R u65 Z849 65),Z4970,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R Z6871 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),Z7439,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4153,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R u42 Z2157 42),(R Z7052 u64 64),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 Z3086 124),(R (R Z7659 u31 31) u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4510 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2498 112),Z7165,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3353,(R Z7807 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z654,(R (R Z4848 u78 78) u102 102),Z654,Z654⟩,⟨Z1659,(R Z6768 u77 77),Z1659,Z1659⟩,⟨(R u53 Z2721 53),(R (R Z7306 u64 64) u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3614⟩,⟨⟨Z908,Z5023,Z908,Z908⟩,⟨Z1931,(R Z6901 u77 77),Z1931,Z1931⟩,⟨(R Z2880 u64 64),(R Z7467 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R Z5096 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1998,(R (R Z6931 u64 64) u77 77),Z1998,Z1998⟩,⟨(R u57 Z2918 57),Z7506,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z248,Z4250,Z248,Z248⟩,⟨(R Z1151 u31 31),(R (R Z5455 u27 27) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2230,Z7078,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7696 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4737 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z6098 u64 64),Z1337,Z1337⟩,⟨Z2598,(R Z7201 u64 64),Z2598,Z2598⟩,⟨Z3424,(R Z7842 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z716,(R Z4903 u78 78),Z716,Z716⟩,⟨Z1789,Z6798,Z1789,Z1789⟩,⟨Z2753,(R (R (R Z7367 u31 31) u77 77) u111 111),Z2753,Z2753⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4045 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5213 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z6981 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7568 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z315,(R (R Z4345 u27 27) u91 91),Z315,Z315⟩,⟨Z1179,(R (R Z5502 u27 27) u91 91),Z1179,Z1179⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7117 u64 64),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨Z3211,(R (R Z7751 u30 30) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z4767 u78 78),Z546,Z546⟩,⟨(R Z1495 u125 125),Z6719,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2646,(R Z7259 u31 31),Z2646,Z2646⟩,Z3491⟩,⟨⟨(R u32 Z764 32),Z4943,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u4 Z1828 4),(R Z6843 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),(R Z7410 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4113,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7021 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z3010 57),(R Z7644 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4397,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R Z5676 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2420,(R Z7141 u31 31),Z2420,Z2420⟩,⟨(R u124 (R u112 Z3302 112) 124),(R (R Z7788 u31 31) u111 111),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1599,(R Z6745 u111 111),Z1599,Z1599⟩,⟨(R Z2692 u60 60),(R (R Z7291 u64 64) u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3550⟩,⟨⟨Z864,(R Z4993 u102 102),Z864,Z864⟩,⟨(R u68 Z1864 68),(R Z6877 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2836 117),(R Z7447 u30 30),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4170,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,Z5407,Z1117,Z1117⟩,⟨(R u42 Z2161 42),(R Z7057 u77 77),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 Z3090 124),(R Z7664 u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z384,Z4548,Z384,Z384⟩,⟨Z1296,Z5745,Z1296,Z1296⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z7171 u64 64) u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3372,Z7813,Z3372,Z3372⟩⟩,⟨⟨Z661,(R Z4857 u78 78),Z661,Z661⟩,⟨(R u65 Z1694 65),(R Z6774 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),(R (R Z7340 u77 77) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3633⟩,⟨⟨Z917,Z5028,Z917,Z917⟩,⟨Z1939,(R Z6908 u31 31),Z1939,Z1939⟩,⟨Z2891,(R Z7476 u111 111),Z2891,Z2891⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z5052,Z950,Z950⟩,⟨Z1947,(R Z6916 u64 64),Z1947,Z1947⟩,⟨Z2902,(R Z7483 u111 111),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z176 1),Z4185,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,(R (R Z5425 u27 27) u91 91),Z1122,Z1122⟩,⟨Z2196,(R Z7064 u77 77),Z2196,Z2196⟩,⟨(R u124 Z3095 124),Z7673,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1315,Z5806,Z1315,Z1315⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7182 u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z7820 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z675 u30 30),(R Z4874 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u42 Z1723 42),Z6780,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2736 53),(R (R Z7352 u64 64) u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z5134 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,Z6944,Z2007,Z2007⟩,⟨(R u57 Z2927 57),Z7520,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4294,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1160,(R (R Z5463 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2239,Z7084,Z2239,Z2239⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7727 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4746 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1406 32),Z6425,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2607,(R Z7228 u30 30),Z2607,Z2607⟩,⟨Z3441,(R Z7851 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z736,Z4920,Z736,Z736⟩,⟨Z1805,(R Z6819 u30 30),Z1805,Z1805⟩,⟨(R u53 Z2758 53),(R (R Z7385 u77 77) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4064 u27 27) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5226,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2055 u48 48),(R (R Z6998 u30 30) u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2953 57),(R (R Z7588 u30 30) u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z327,(R (R Z4354 u27 27) u91 91),Z327,Z327⟩,⟨Z1186,(R Z5523 u102 102),Z1186,Z1186⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),Z7126,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨(R Z3237 u31 31),(R (R Z7762 u30 30) u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1531,(R Z6732 u77 77),Z1531,Z1531⟩,⟨Z2659,(R Z7269 u111 111),Z2659,Z2659⟩,Z3503⟩,⟨⟨(R u112 Z793 112),(R (R Z4957 u27 27) u91 91),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1837 4),(R (R Z6853 u31 31) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7428,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4122,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1101 u30 30),Z5308,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7031 u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7649 u30 30) u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4489 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),(R Z5700 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2491 112),(R Z7149 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3331,Z7797,Z3331,Z3331⟩⟩,⟨⟨Z595,(R Z4825 u78 78),Z595,Z595⟩,⟨(R (R Z1604 u91 91) u96 96),Z6759,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2701 124),(R (R Z7297 u30 30) u77 77),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3586⟩,⟨⟨Z888,(R Z5001 u102 102),Z888,Z888⟩,⟨(R u117 Z1909 117),Z6884,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z5062,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1977,(R (R Z6922 u30 30) u77 77),Z1977,Z1977⟩,⟨Z2908,(R Z7488 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z207 65),(R Z4206 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R (R Z5430 u27 27) u91 91),Z1126,Z1126⟩,⟨Z2210,Z7069,Z2210,Z2210⟩,⟨(R u124 Z3099 124),(R Z7682 u111 111),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4713,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5813,Z1328,Z1328⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7187 u64 64) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,Z7833,Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4892 u78 78),Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z6784 u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),(R (R Z7358 u30 30) u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z5163,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2022,Z6965,Z2022,Z2022⟩,⟨(R u121 Z2932 121),(R (R Z7538 u31 31) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4312,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1164,(R (R Z5479 u27 27) u91 91),Z1164,Z1164⟩,⟨(R u42 Z2246 42),Z7093,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3198,(R (R Z7736 u30 30) u31 31),Z3198,Z3198⟩⟩,⟨⟨Z526,(R (R (R Z4753 u27 27) u78 78) u91 91),Z526,Z526⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6481 u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2611,(R Z7237 u64 64),Z2611,Z2611⟩,Z3456⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4928,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1815,(R Z6828 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R (R Z7391 u64 64) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4087,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5256 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u112 Z2064 112),(R (R Z7008 u31 31) u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7620 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z332,(R (R Z4362 u27 27) u91 91),Z332,Z332⟩,⟨(R u32 Z1202 32),Z5540,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2365 42),(R Z7131 u30 30),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z7768 u30 30) u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6737,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2665,(R Z7280 u111 111),Z2665,Z2665⟩,Z3528⟩,⟨⟨(R u65 Z840 65),(R (R Z4965 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z6862 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7433 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4142 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1107,(R (R Z5323 u27 27) u91 91),Z1107,Z1107⟩,⟨(R u42 Z2151 42),Z7038,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3083 124),(R Z7654 u31 31),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4498 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),Z5719,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2495 112),(R Z7160 u111 111),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3341,Z7804,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4844 u78 78) u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z6764 u77 77),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2709 124),(R Z7303 u77 77),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3594⟩,⟨⟨Z899,Z5008,Z899,Z899⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6895,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2865,(R (R Z7458 u31 31) u111 111),Z2865,Z2865⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5090 u27 27) u91 91) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1986,(R Z6928 u77 77),Z1986,Z1986⟩,⟨(R u57 Z2914 57),(R Z7502 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z225 u77 77),Z4238,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1130,(R (R (R Z5450 u27 27) u91 91) u102 102),Z1130,Z1130⟩,⟨Z2223,(R Z7073 u31 31),Z2223,Z2223⟩,⟨(R u124 Z3103 124),(R (R Z7688 u30 30) u31 31),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u42 Z459 42),(R Z4734 u78 78),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1334,Z5862,Z1334,Z1334⟩,⟨Z2581,Z7196,Z2581,Z2581⟩,⟨Z3417,(R Z7839 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z710,(R Z4897 u78 78),Z710,Z710⟩,⟨Z1782,(R Z6790 u111 111),Z1782,Z1782⟩,⟨(R u117 Z2748 117),(R (R Z7364 u31 31) u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4033 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5189,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2027 u111 111),Z6975,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7563 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z303,(R (R Z4327 u27 27) u91 91),Z303,Z303⟩,⟨Z1175,(R (R Z5498 u27 27) u91 91),Z1175,Z1175⟩,⟨(R u112 Z2275 112),Z7112,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3206 u125 125),(R Z7744 u30 30),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4763 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z6598 u31 31) u64 64),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2635,(R Z7251 u30 30),Z2635,Z2635⟩,Z3471⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z4936,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u4 Z1822 4),Z6835,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),(R (R (R Z7396 u64 64) u77 77) u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4105,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),Z5264,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2076 112),(R Z7015 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2979 121),Z7641,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4367 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1218,(R Z5654 u102 102),Z1218,Z1218⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z7135 u30 30),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7783 u31 31),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1593,Z6742,Z1593,Z1593⟩,⟨Z2679,(R Z7287 u111 111),Z2679,Z2679⟩,Z3536⟩,⟨⟨(R u65 Z851 65),Z4973,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z6873 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),Z7440,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4165,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R Z5359 u102 102),Z1114,Z1114⟩,⟨(R u42 Z2158 42),(R Z7053 u77 77),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 Z3087 124),Z7660,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4519,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),Z5724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2499 112),(R Z7167 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3355,(R Z7809 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z656,(R Z4850 u78 78),Z656,Z656⟩,⟨(R u1 Z1663 1),(R (R Z6769 u30 30) u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R (R Z7333 u30 30) u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3615⟩,⟨⟨Z911,Z5024,Z911,Z911⟩,⟨Z1933,Z6902,Z1933,Z1933⟩,⟨(R Z2881 u64 64),(R Z7471 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5097 u27 27) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2000,Z6934,Z2000,Z2000⟩,⟨(R u57 Z2920 57),Z7507,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z249,(R (R Z4254 u27 27) u91 91),Z249,Z249⟩,⟨(R Z1153 u31 31),(R (R Z5458 u27 27) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2235,(R Z7079 u111 111),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7699 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4739 u78 78) u102 102),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,Z6110,Z1338,Z1338⟩,⟨Z2599,(R Z7205 u30 30),Z2599,Z2599⟩,⟨Z3425,(R Z7843 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z718,Z4904,Z718,Z718⟩,⟨Z1790,Z6800,Z1790,Z1790⟩,⟨(R u53 Z2754 53),(R (R (R Z7369 u31 31) u64 64) u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5217 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,Z6986,Z2033,Z2033⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7575 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z316,(R (R Z4346 u27 27) u91 91),Z316,Z316⟩,⟨Z1180,(R (R Z5504 u27 27) u91 91),Z1180,Z1180⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7118 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R Z3232 u64 64),(R (R Z7753 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z6722 u31 31),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2647,(R Z7260 u31 31),Z2647,Z2647⟩,Z3493⟩,⟨⟨(R u32 Z766 32),Z4950,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1831 4),(R Z6844 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2805 u102 102),Z7412,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4114,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5281,Z1088,Z1088⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7024 u111 111),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3011 57),(R Z7645 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),(R Z5678 u102 102),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2421,(R (R Z7142 u31 31) u111 111),Z2421,Z2421⟩,⟨(R u112 Z3304 112),(R (R Z7791 u31 31) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4814 u78 78) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6746,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2693,(R Z7292 u64 64),Z2693,Z2693⟩,Z3566⟩,⟨⟨Z873,(R Z4996 u102 102),Z873,Z873⟩,⟨Z1865,(R Z6878 u111 111),Z1865,Z1865⟩,⟨(R u117 Z2843 117),(R Z7448 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4173,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,Z5411,Z1118,Z1118⟩,⟨(R u42 Z2162 42),(R (R Z7058 u30 30) u77 77),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 Z3091 124),(R Z7666 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z387,Z4608,Z387,Z387⟩,⟨Z1302,Z5746,Z1302,Z1302⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7172 u64 64),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3373,(R Z7814 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z663,(R Z4858 u78 78),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6775 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R (R Z7342 u64 64) u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3642⟩,⟨⟨Z924,Z5042,Z924,Z924⟩,⟨Z1940,Z6910,Z1940,Z1940⟩,⟨Z2895,(R Z7478 u64 64),Z2895,Z2895⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26527 ok26527)
