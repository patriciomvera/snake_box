import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 981879282806931500) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 138001327194160) (lf 130306155323533) (lf 130306155323533)) (lf 62129454063665)) (node (node (lf 1646761) (lf 94566926254124) (lf 1646761) (lf 1646761)) (node (lf 1080961228892078224) (lf 1144013269855109172) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623764) (lf 6493974566855176880140) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089207)) (node (node (lf 3422773267) (lf 126450683084805) (lf 3422773267) (lf 3422773267)) (node (lf 11585104749883086422042) (lf 1026938370838528086) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 990879889018322966) (lf 69825364451415) (lf 69825364451415)) (lf 3260687)) (node (node (lf 2214764557) (lf 113263388508236) (lf 2214764557) (lf 2214764557)) (node (lf 98531217785703672605851654) (lf 124807187431444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 855787295105073200) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1026915279752134700) (lf 1417261) (lf 1417261)) (node (lf 52232104534031) (lf 107764756799556) (lf 52232104534031) (lf 52232104534031)) (lf 958563)) (node (node (lf 1155085) (lf 8053440517) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530148) (lf 1135009369001033786) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270019068102) (lf 972880883000999948) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2089211)) (node (node (lf 83572884127876) (lf 113261241024556) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100906021037) (lf 1080990361923141728) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 1044938477978583066) (lf 811043) (lf 811043)) (lf 3178789)) (node (node (lf 2617548835) (lf 131955220676686) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 124809334931478) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 120958897029176) (lf 1941675) (lf 1941675)) (lf 3391829))) (node (node (node (lf 1613957) (lf 12080685108) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 117653516222510) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 1022425980218163268) (lf 62127843434573) (lf 62127843434573)) (lf 2023635)) (node (node (lf 9961448974183116652550) (lf 102263507648570) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819308723) (lf 8412679181188222074958) (lf 12819308723) (lf 12819308723)) (node (lf 119311374549144) (lf 720654012013346830) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902529118)) (node (node (lf 5972893719) (lf 14362001454) (lf 5972893719) (lf 5972893719)) (node (lf 3825606689) (lf 124807187365900) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 7969786161343779700768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359023)) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 1022408385615937568) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 8560226107782356140102) (lf 7315693613) (lf 7315693613)) (lf 3539291))) (node (node (node (lf 598041) (lf 15435874311) (lf 598041) (lf 598041)) (node (lf 3288719405) (lf 918833286473154612) (lf 3288719405) (lf 3288719405)) (node (lf 1080978823360118928) (lf 124809335472216) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7852564565)) (node (node (lf 5436219409) (lf 8926462036) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270038) (lf 117655797940308) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1126020867820175514) (lf 7231952420594004721684) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3416479)) (node (node (lf 14564139161) (lf 131953475846196) (lf 14564139161) (lf 14564139161)) (node (lf 55531042054213) (lf 103363623280654) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 990899680899006496) (lf 62129454243941) (lf 62129454243941)) (lf 3473723)) (node (node (lf 1035920284480454790) (lf 17046683744) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 124807187562532) (lf 14698504387) (lf 14698504387)) (lf 8523751535) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 810742497369554988) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 1022435874480783408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312604388730732592)) (node (node (lf 1812045835) (lf 94566926450732) (lf 1812045835) (lf 1812045835)) (node (lf 3959840787) (lf 8855473082258443518004) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 990879888347234316) (lf 52232775721031) (lf 52232775721031)) (lf 66528440295481)) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 9372081014206750490710) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690018385) (lf 846764701210902554) (lf 53332690018385) (lf 53332690018385)) (lf 3195157)) (node (node (lf 1318945) (lf 13690994764) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 1022435872601735188) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 972880885416919088) (lf 893027) (lf 893027)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 11068532857727317475340) (lf 8855464070661142249516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912858300615) (lf 114361826566224) (lf 114912858300615) (lf 114912858300615)) (lf 974931)) (node (node (lf 5167521805) (lf 837768495663366196) (lf 5167521805) (lf 5167521805)) (node (lf 103916265447573) (lf 112156629172300) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270018969750) (lf 990899679556829196) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1711436586065756268)) (node (node (lf 1252013892092182534) (lf 11543511084) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150198956) (lf 1035953266674679908) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859747) (lf 990906277566218266) (lf 1859747) (lf 1859747)) (lf 3309861)) (node (node (lf 11476983971) (lf 14362001492) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 1022413882771505178) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 972881985733853246) (lf 1859787) (lf 1859787)) (lf 3539285))) (node (node (node (lf 581639) (lf 13825064965) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 1080981565829988398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 124807723860036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1859795)) (node (node (lf 113259362508934) (lf 1135009369605242938) (lf 113259362508934) (lf 113259362508934)) (node (lf 16577454265) (lf 981897974907617358) (lf 16577454265) (lf 16577454265)) (node (lf 14564262040) (lf 5903633724897170210836) (lf 14564262040) (lf 14564262040)) (lf 115457101795695841518534718)) (node (node (lf 3825475609) (lf 15435874350) (lf 3825475609) (lf 3825475609)) (node (lf 175925618933792) (lf 1022435872064864268) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892455) (lf 7231952427191074488352) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 6641602578041397330052) (lf 14630518874) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 124807187529760) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 120960238469200) (lf 16175177957) (lf 16175177957)) (lf 3408225))) (node (node (node (lf 1253511) (lf 1106040) (lf 1253511) (lf 1253511)) (node (lf 7583703087) (lf 98962489638964) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 15235514462) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 14026940559) (lf 1035945570965700694) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 126450683084884) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 936852086518841364) (lf 138553297944780) (lf 138553297944780)) (lf 3383707)) (node (node (lf 6107389979) (lf 112162668904506) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 1022431474152505358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 990906277968871456) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 3825541159) (lf 139653278580836) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 1044959919126413348) (lf 44535388872717) (lf 44535388872717)) (lf 7449927759) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 918828888426643500) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856721)) (node (node (lf 11476770955) (lf 102263507337262) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 1026922976333430842) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 6789194529629104635916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466033208)) (node (node (lf 12013756563) (lf 1080990363332509798) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 1144034160576036954) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 990883187821690906) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211543)) (node (node (lf 6509830161) (lf 138552156323916) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 1022405086409916438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 990896383437815856) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 981883680853491758) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 14765490275) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 679987)) (node (node (lf 112711552868493) (lf 98964972765236) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 1026932871938179148) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 120955675066380) (lf 66526426882133) (lf 66526426882133)) (lf 1711436586065756268)) (node (node (lf 118207768879251) (lf 11543707692) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 1022398488668962828) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 6789140497428692369440) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260711)) (node (node (lf 55528357437477) (lf 15435874388) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 1022424877887946778) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 972891881338503248) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277145))) (node (node (node (lf 1630343) (lf 1106004) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 131948912312366) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 124809335324742) (lf 132505178595533) (lf 132505178595533)) (lf 2007157)) (node (node (lf 2214731791) (lf 112159112495180) (lf 2214731791) (lf 2214731791)) (node (lf 12819259559) (lf 1035941170838765646) (lf 12819259559) (lf 12819259559)) (node (lf 12765696389844702937114) (lf 846764700808249364) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17114833137)) (node (node (lf 10805780631) (lf 17046683694) (lf 10805780631) (lf 10805780631)) (node (lf 14161584323) (lf 1044959917515800588) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 855787294031331360) (lf 131407277777063) (lf 131407277777063)) (lf 3473717)) (node (node (lf 8412526040113757855876) (lf 14630715482) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521035) (lf 1022435873407041568) (lf 6107521035) (lf 6107521035)) (lf 16980484325) (lf 3514795))) (node (node (node (lf 1253509) (lf 17046757502) (lf 1253509) (lf 1253509)) (node (lf 91882494582086001678942224) (lf 981883681256456244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 5903597691702104670220) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 11879587985) (lf 117656670634070) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289616048152) (lf 981902372954128470) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16913244364) (lf 990896381558767636) (lf 16913244364) (lf 16913244364)) (lf 3260681)) (node (node (lf 119857170497674) (lf 119859250413626) (lf 119857170497674) (lf 119857170497674)) (node (lf 918844288368394372) (lf 1044959917650018318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 120957017243680) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506497)) (node (node (lf 7046766629) (lf 139653412798566) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 124807187578918) (lf 114912724082885) (lf 114912724082885)) (lf 7449731119) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 981879283209945132) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 1022435875017654328) (lf 44535523139599) (lf 44535523139599)) (lf 132506789224625)) (node (node (lf 13624270987) (lf 119855693643822) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 8412697184591615311930) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 7674674273965792755724) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 5704458261) (lf 11543101484) (lf 5704458261) (lf 5704458261)) (node (lf 9224218816401005428890) (lf 1035953265466703968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401054597152) (lf 855787293628678170) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326231)) (node (node (lf 1319064) (lf 119860592590926) (lf 1319064) (lf 1319064)) (node (lf 1646665) (lf 124807187447830) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 990910677089189936) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211601))) (node (node (node (lf 565253) (lf 11543085063) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 102261024309294) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416623758) (lf 127555966140515) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007267)) (node (node (lf 918828891447050372) (lf 1135006071070359604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 963883575726997582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 6493974567954688507918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16980484285)) (node (node (lf 1253401) (lf 12482723886) (lf 1253401) (lf 1253401)) (node (lf 17047216314) (lf 1022408384273760268) (lf 17047216314) (lf 17047216314)) (node (lf 134705812644037) (lf 6494001599448057430048) (lf 134705812644037) (lf 134705812644037)) (lf 3391789)) (node (node (lf 88255274378863047984037892) (lf 17046683732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 124809334964250) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 14765490270) (lf 7584194637) (lf 7584194637)) (lf 3391835))) (node (node (node (lf 204817) (lf 1089632) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1144052852273938478) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579089) (lf 124809335406672) (lf 132505178579089) (lf 132505178579089)) (lf 8121131061)) (node (node (lf 3288473613) (lf 6443139077) (lf 3288473613) (lf 3288473613)) (node (lf 16577454231) (lf 9298194954321929224270) (lf 16577454231) (lf 16577454231)) (node (lf 121510733373595) (lf 846773496901402644) (lf 121510733373595) (lf 121510733373595)) (lf 2064624)) (node (node (lf 12416393365) (lf 12080283700) (lf 12416393365) (lf 12416393365)) (node (lf 8338874188302428700867) (lf 1022407284896333838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 103364831199264) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326265)) (node (node (lf 10847144904496058220550) (lf 15435874400) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 1044959918857977888) (lf 13758980235) (lf 13758980235)) (lf 16980484269) (lf 3457381))) (node (node (node (lf 1384593) (lf 94566926155820) (lf 1384593) (lf 1384593)) (node (lf 131953275011240) (lf 1035926877187604532) (lf 131953275011240) (lf 131953275011240)) (node (lf 981902380672499858) (lf 990873291277369356) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800663)) (node (node (lf 1543675923) (lf 119855693889626) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1080981565830070358) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 990910675210141716) (lf 53332690001999) (lf 53332690001999)) (lf 3244301)) (node (node (lf 981886983751221386) (lf 131953878499386) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878649892996) (lf 1022407285298987028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 846773498109362214) (lf 132506789388489) (lf 132506789388489)) (lf 3195205)) (node (node (lf 11342766245) (lf 16912449656) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 1044959919260631078) (lf 121510062301381) (lf 121510062301381)) (lf 17114718439) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 94564442816556) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 1022424879364341808) (lf 130306960629957) (lf 130306960629957)) (lf 13577312605488510992464)) (node (node (lf 7379454317793767374980) (lf 94564442800135) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 8486529193584326639668) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 846764700271378444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577781975)) (node (node (lf 10134659219) (lf 126450683084807) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 8855473100950141190230) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 720658410059857942) (lf 69825364451407) (lf 69825364451407)) (lf 3293455)) (node (node (lf 156132798840852) (lf 13690896460) (lf 156132798840852) (lf 156132798840852)) (node (lf 98531217821732469624815622) (lf 1022424877485293588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 882808892869345328) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1080958476085887020) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 124807724630084) (lf 52232104501263) (lf 52232104501263)) (lf 958547)) (node (node (lf 1140957195) (lf 8926461998) (lf 1140957195) (lf 1140957195)) (node (lf 11363716797751741530132) (lf 1144016568389992506) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 972895731106496662) (lf 120958896668684) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056411)) (node (node (lf 810731505810817156) (lf 11543412780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 1144040757645852768) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 990896381961420826) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 11208532131) (lf 13825409102) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 124804636852246) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 990896383974686776) (lf 1958115) (lf 1958115)) (lf 3424597))) (node (node (node (lf 122887) (lf 12483338298) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 8053751854) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1022431477776384068) (lf 62128917192783) (lf 62128917192783)) (lf 2023603)) (node (node (lf 9961593089371192508422) (lf 1026922978548154426) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416606359) (lf 8486466157483194499150) (lf 12416606359) (lf 12416606359)) (node (lf 14564376728) (lf 846773496498749454) (lf 14564376728) (lf 14564376728)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 14630469678) (lf 2214797333) (lf 2214797333)) (node (lf 175926021652528) (lf 1022424876948422668) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 990888685782564896) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408175)) (node (node (lf 125905692598437) (lf 14362280022) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 1022413883174158368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501005) (lf 972886377472131142) (lf 8389501005) (lf 8389501005)) (lf 3277151))) (node (node (node (lf 598057) (lf 15436144742) (lf 598057) (lf 598057)) (node (lf 62125695688749) (lf 918833288083767348) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080978823360086160) (lf 118753900347480) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7852564533)) (node (node (lf 9731956877) (lf 117654187327493) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675349635222) (lf 1144031961552699476) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224362949183415074970) (lf 990893083023835156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 7969822190145161576596) (lf 12080578612) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042086981) (lf 124807187382286) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 7674737335355692335136) (lf 66527500755045) (lf 66527500755045)) (lf 3506491)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022424878559035428) (lf 14698504331) (lf 14698504331)) (lf 7584211023) (lf 3211625)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 8855247897879028072492) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 120958091026480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449)) (node (node (lf 1812062219) (lf 1135001673023848492) (lf 1812062219) (lf 1812062219)) (node (lf 1482931) (lf 1035926878395613236) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 6789140486433576091660) (lf 52232775720983) (lf 52232775720983)) (lf 66527500640313)) (node (node (lf 10403111059) (lf 1080989263820882020) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 1026940568519573594) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018337) (lf 7010483408616565243930) (lf 53332690018337) (lf 53332690018337)) (lf 3277077)) (node (node (lf 270361) (lf 126457528238156) (lf 270361) (lf 270361)) (node (lf 118211393151171) (lf 124809334915092) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 120958896963632) (lf 893003) (lf 893003)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 8855473077860397006892) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 124808529936464) (lf 131405666967751) (lf 131405666967751)) (lf 974899)) (node (node (lf 5167751181) (lf 918833288956182580) (lf 5167751181) (lf 5167751181)) (node (lf 101716973625493) (lf 963882476886474828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 990900779068473356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756268)) (node (node (lf 10256777027746147745798) (lf 125355869110316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 138551150149804) (lf 1144052852273938552) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 990910675612794906) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 8338730055520019054755) (lf 14630469716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 1022418280818081818) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 120959031279678) (lf 1859755) (lf 1859755)) (lf 3424599))) (node (node (node (lf 1171591) (lf 13825064967) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486540) (lf 119853210615854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 1044959921273897028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1859763)) (node (node (lf 113259295359110) (lf 963882479369502796) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416508055) (lf 8412697195586731589710) (lf 12416508055) (lf 12416508055)) (node (lf 1794139) (lf 846761402273316884) (lf 1794139) (lf 1794139)) (lf 17114783935)) (node (node (lf 5972959257) (lf 16107044910) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 124809334849548) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7674674284960909033504) (lf 57731273252903) (lf 57731273252903)) (lf 3375413)) (node (node (lf 8412490009117514285188) (lf 125358956118106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302214723) (lf 1022424878290599968) (lf 5302214723) (lf 5302214723)) (node (lf 16980517101) (lf 120960775340120) (lf 16980517101) (lf 16980517101)) (lf 3440993))) (node (node (node (lf 1384583) (lf 16912523388) (lf 1384583) (lf 1384583)) (node (lf 7583703085) (lf 98964100251700) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 16846127198) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 10805715085) (lf 1035945571099918422) (lf 10805715085) (lf 10805715085)) (node (lf 8120639541) (lf 138546787385428) (lf 8120639541) (lf 8120639541)) (node (lf 14832845004) (lf 972880883537870868) (lf 14832845004) (lf 14832845004)) (lf 3178761)) (node (node (lf 120409073868947) (lf 113262180548666) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 1022435872199081998) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500738633) (lf 936836689732173856) (lf 66527500738633) (lf 66527500738633)) (lf 3408193)) (node (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1022413883576811558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7449927727) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 1135001672419541036) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 103366441852984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177937)) (node (node (lf 13624254603) (lf 112159112134702) (lf 13624254603) (lf 13624254603)) (node (lf 1532083) (lf 102262635135034) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 846773496364531724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543862660726840)) (node (node (lf 14161240211) (lf 126452763656294) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 9371972930014716657754) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315872) (lf 846773497304055834) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227927)) (node (node (lf 794657) (lf 139651667968076) (lf 794657) (lf 794657)) (node (lf 8486430125394151096454) (lf 1022408384944848918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 7969930285327948841008) (lf 909355) (lf 909355)) (lf 3490125))) (node (node (node (lf 106501) (lf 8926265351) (lf 106501) (lf 106501)) (node (lf 103915460059277) (lf 98962489376814) (lf 103915460059277) (lf 103915460059277)) (node (lf 936862535504150670) (lf 15235514556) (lf 936862535504150670) (lf 936862535504150670)) (lf 111830139851395718072385586)) (node (node (lf 774698310208405636) (lf 1026919680013271092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 1035940071327137868) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 1044956069225103372) (lf 66526963769431) (lf 66526963769431)) (lf 16980549853)) (node (node (lf 14429659287) (lf 138550008840236) (lf 14429659287) (lf 14429659287)) (node (lf 8523341871) (lf 1022399588180606988) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 846766900636844064) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 55528894308389) (lf 16107044948) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 1022425977399590938) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 114361826525264) (lf 1941613) (lf 1941613)) (lf 3293529))) (node (node (node (lf 139271) (lf 14362402902) (lf 139271) (lf 139271)) (node (lf 26941189316623) (lf 138546787385390) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 124807858077766) (lf 132505178595529) (lf 132505178595529)) (lf 8389599349)) (node (node (lf 3288473615) (lf 963883579015348302) (lf 3288473615) (lf 3288473615)) (node (lf 12819259543) (lf 1144027563506270286) (lf 12819259543) (lf 12819259543)) (node (lf 12765696388194831515674) (lf 7969714097152671875092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2081020)) (node (node (lf 12416393367) (lf 102266661453876) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 1022398488803180558) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 936852087324147744) (lf 135805324288199) (lf 135805324288199)) (lf 3522869)) (node (node (lf 1368103) (lf 138553095848026) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 124809335013408) (lf 13893214411) (lf 13893214411)) (lf 15906676941) (lf 3375461))) (node (node (node (lf 1384581) (lf 94566925844524) (lf 1384581) (lf 1384581)) (node (lf 132503030833321) (lf 8486484157588052852788) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 7674485122781442850828) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 14027071633) (lf 117656804851798) (lf 14027071633) (lf 14027071633)) (node (lf 12416622761) (lf 9371927891819419615318) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 891794096388620308) (lf 53332690034775) (lf 53332690034775)) (lf 3293449)) (node (node (lf 119859250946194) (lf 12483035194) (lf 119859250946194) (lf 119859250946194)) (node (lf 8412634141899923931268) (lf 1022399588717477908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 1044956070567280672) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522881)) (node (node (lf 3825606697) (lf 16107110512) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1022424878693253158) (lf 114912724082829) (lf 114912724082829)) (lf 16175194343) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 8412697176895033917484) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 124809335210040) (lf 52232238784583) (lf 52232238784583)) (lf 16174948529)) (node (node (lf 11476885643) (lf 8926265390) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 1026922976333529146) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 990893082486964236) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 5704687637) (lf 98967589650476) (lf 5704687637) (lf 5704687637)) (node (lf 9224227823600260169882) (lf 1080989262411497568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 936852086921494554) (lf 827491) (lf 827491)) (lf 3375389)) (node (node (lf 1319056) (lf 13825212494) (lf 1319056) (lf 1319056)) (node (lf 4899528773) (lf 1022424877619511318) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 972874282844225584) (lf 1958125) (lf 1958125)) (lf 3244369))) (node (node (node (lf 1155205) (lf 11543830572) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 112156629106734) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071970524325265550) (lf 127558584074344) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2007251)) (node (node (lf 918828891648401540) (lf 1144013270325116980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 113256140800078) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048106303450790821912) (lf 6789122473134578204686) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 16980353213)) (node (node (lf 1677910037) (lf 13690830894) (lf 1677910037) (lf 1677910037)) (node (lf 4228325425) (lf 1022413881831981068) (lf 4228325425) (lf 4228325425)) (node (lf 134705812644005) (lf 990883188224344096) (lf 134705812644005) (lf 134705812644005)) (lf 3440941)) (node (node (lf 88255274414891845003001860) (lf 119861129461846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 138003474497562) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7969930293024530235454) (lf 7584194605) (lf 7584194605)) (lf 3440987))) (node (node (node (lf 335889) (lf 1106016) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 8043618184630142189620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080978823360118984) (lf 138003474939984) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389566565)) (node (node (lf 5435957261) (lf 8926265428) (lf 5435957261) (lf 5435957261)) (node (lf 16577257623) (lf 117654187327572) (lf 16577257623) (lf 16577257623)) (node (lf 120410684874907) (lf 7674638249566820237332) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 14563877013) (lf 117659824472116) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 1022408384407977998) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7969849211738563002400) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359035)) (node (node (lf 10847144907794593103878) (lf 16107044960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 1022408385884373028) (lf 13893198019) (lf 13893198019)) (lf 15906480301) (lf 3506533))) (node (node (node (lf 1646737) (lf 981879285692973100) (lf 1646737) (lf 1646737)) (node (lf 1080961228892078224) (lf 1080962874132398132) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972369429) (lf 990874390789013516) (lf 48933972369429) (lf 48933972369429)) (lf 7986798679)) (node (node (lf 1812111379) (lf 119855828107354) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1144031961552781398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 120956211937300) (lf 69825498701911) (lf 69825498701911)) (lf 3162383)) (node (node (lf 2214813717) (lf 12483231802) (lf 2214813717) (lf 2214813717)) (node (lf 1630279) (lf 1022413882368851988) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 846777896827027504) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227973)) (node (node (lf 11879653543) (lf 17046683768) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1022418282294476848) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 94566053429292) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 1022425978875985968) (lf 121509793800333) (lf 121509793800333)) (lf 13577312605488510992432)) (node (node (lf 1138699) (lf 1026915281966759980) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486509076) (lf 7674566187574735667212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2023655)) (node (node (lf 10403094675) (lf 8926462048) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 1035945570093285462) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418639) (lf 846773497035620374) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 156132798840844) (lf 117661435084876) (lf 156132798840844) (lf 156132798840844)) (node (lf 98531217821735768226848774) (lf 1022425976996937748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992018976014504) (lf 891816092124102704) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1135001672419639340) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465414) (lf 108864268427334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958515)) (node (node (lf 5167489035) (lf 8053440519) (lf 5167489035) (lf 5167489035)) (node (lf 101716973740197) (lf 8486430127586663841868) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 103363489021964) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2056379)) (node (node (lf 98966046916740) (lf 117659287601196) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916332548268) (lf 139646433427552) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 990899680496353306) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 11476967587) (lf 138552290541646) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1022405086678351898) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 990899682509619256) (lf 1958091) (lf 1958091)) (lf 3473749))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 138546787287086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412305) (lf 1022435875822960708) (lf 53331750412305) (lf 53331750412305)) (lf 2056419)) (node (node (lf 79174434898054) (lf 1080966174076698682) (lf 79174434898054) (lf 79174434898054)) (node (lf 12819308711) (lf 9298122896727891165262) (lf 12819308711) (lf 12819308711)) (node (lf 119311374549144) (lf 8560226076996030562318) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544902398014)) (node (node (lf 3825410069) (lf 786478) (lf 3825410069) (lf 3825410069)) (node (lf 175926021652512) (lf 1022425976460066828) (lf 175926021652512) (lf 175926021652512)) (node (lf 8707908163813707907236) (lf 792721501656055840) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440943)) (node (node (lf 125906229469349) (lf 138552827412566) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1022418281220735008) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 990910679236673616) (lf 8389500973) (lf 8389500973)) (lf 3318163))) (node (node (node (lf 79791760605869320014184452) (lf 16107233392) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719401) (lf 927840485727911988) (lf 3288719401) (lf 3288719401)) (node (lf 1080978823225868432) (lf 124809066037336) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7852433461)) (node (node (lf 10805715087) (lf 117656804655190) (lf 10805715087) (lf 10805715087)) (node (lf 1107989974287171734) (lf 119853210615892) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020317460381850) (lf 8560117993903508357140) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3514795)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 1022424877082640398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498665) (lf 990900780410650656) (lf 57731273498665) (lf 57731273498665)) (lf 3522875)) (node (node (lf 2751782949) (lf 15301804132) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 124809335046180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584210991) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 124809335144496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194321)) (node (node (lf 9597722763) (lf 1144008872278605868) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 1080962874669400116) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 990882087370522636) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 125353252028516) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 1035947767908532314) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 990879889286758426) (lf 53332689952801) (lf 53332689952801)) (lf 3326229)) (node (node (lf 6509830169) (lf 131955086458956) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 124804502634516) (lf 127007486173379) (lf 127007486173379)) (node (lf 892971) (lf 103365904941104) (lf 892971) (lf 892971)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9372080991117006307372) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 118759873077336) (lf 114912858267791) (lf 114912858267791)) (lf 811091)) (node (node (lf 81000834017446539126980612) (lf 927840488210939956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 981896875395989580) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 990906276626694156) (lf 1777753) (lf 1777753)) (lf 208915598884980)) (node (node (lf 1252047977019793414) (lf 126455380754476) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1564735) (lf 16845865059) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 120956614590490) (lf 59930430971973) (lf 59930430971973)) (lf 3211559)) (node (node (lf 1351717) (lf 786516) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 103364428587034) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 972885284268736580) (lf 2056363) (lf 2056363)) (lf 3473751))) (node (node (node (lf 1237127) (lf 13825531982) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1080983764853276718) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 1022431477910601798) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1728691)) (node (node (lf 1187857) (lf 112156629106693) (lf 1187857) (lf 1187857)) (node (lf 16577405095) (lf 9371927887421373104206) (lf 16577405095) (lf 16577405095)) (node (lf 12765696389844703002698) (lf 990876590349172756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 17114718399)) (node (node (lf 5973155865) (lf 983086) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 138003474382860) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 990893083829141536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 126458467762266) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1022425977802244128) (lf 6107553867) (lf 6107553867)) (lf 16175177933) (lf 3473761))) (node (node (node (lf 1646727) (lf 16912539772) (lf 1646727) (lf 1646727)) (node (lf 62125695672337) (lf 963869282746941492) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 127558584336488) (lf 6107619411) (lf 6107619411)) (lf 138554908639412)) (node (node (lf 11879456909) (lf 1080981567373705302) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 139646433230932) (lf 66524279119913) (lf 66524279119913)) (node (lf 16913244378) (lf 120958896734228) (lf 16913244378) (lf 16913244378)) (lf 3211529)) (node (node (lf 120409073868939) (lf 12482936890) (lf 120409073868939) (lf 120409073868939)) (node (lf 125907571876035) (lf 124809334865934) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738601) (lf 990910676015448096) (lf 66527500738601) (lf 66527500738601)) (lf 3440961)) (node (node (lf 3288670245) (lf 15436021862) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 1022418281623388198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8523735119) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 963864884700430380) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 124807187726392) (lf 1695823) (lf 1695823)) (lf 16175145169)) (node (node (lf 10403045515) (lf 8926167086) (lf 10403045515) (lf 10403045515)) (node (lf 1466531) (lf 963872581281824826) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 990888684440387596) (lf 119311441748167) (lf 119311441748167)) (lf 13872496542763149099064)) (node (node (lf 7748434236364146507923) (lf 138547391594616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 9371981937213971415130) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457250336) (lf 990888685379911706) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277079)) (node (node (lf 10805772432) (lf 13825114190) (lf 10805772432) (lf 10805772432)) (node (lf 8486466154191170060422) (lf 1022413882503069718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 990906279042613296) (lf 811051) (lf 811051)) (lf 3457359))) (node (node (node (lf 172037) (lf 11543085061) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 1080962874132037678) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781587041621250719886) (lf 12617277534) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023669)) (node (node (lf 918813498284261508) (lf 1080962875541815348) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 1080976068271931468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 666610816484802574) (lf 66526963769429) (lf 66526963769429)) (lf 16980549821)) (node (node (lf 14429642899) (lf 139649520484396) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 990882088712699936) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247)) (node (node (lf 55528894341157) (lf 983124) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1022431474957811738) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 120960776110168) (lf 7584194661) (lf 7584194661)) (lf 3342681))) (node (node (node (lf 204807) (lf 14630469639) (lf 204807) (lf 204807)) (node (lf 34637904994319) (lf 139646433230894) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 1044959921408114758) (lf 132505178595473) (lf 132505178595473)) (lf 8121131109)) (node (node (lf 5435957263) (lf 113258624122958) (lf 5435957263) (lf 5435957263)) (node (lf 12013854871) (lf 1026933972792016974) (lf 12013854871) (lf 12013854871)) (node (lf 121510733439179) (lf 990879888884105236) (lf 121510733439179) (lf 121510733439179)) (lf 17047716080)) (node (node (lf 14563877015) (lf 112162266251316) (lf 14563877015) (lf 14563877015)) (node (lf 14161600707) (lf 1022399588314824718) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 972880884343177248) (lf 135805324288167) (lf 135805324288167)) (lf 3178809)) (node (node (lf 10846892702916925472774) (lf 139652607492186) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 138003474546720) (lf 13758980291) (lf 13758980291)) (lf 15906676909) (lf 3391845))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 1646725) (lf 1646725)) (node (lf 132503030833297) (lf 8855419039062914973748) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 6493920523659648335884) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 1026938369496318038) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 990906277163565076) (lf 53332690034767) (lf 53332690034767)) (lf 3326217)) (node (node (lf 119859250946186) (lf 125356808634426) (lf 119859250946186) (lf 119859250946186)) (node (lf 1026930679425286276) (lf 1022401787740766228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 846773497975144484) (lf 132506789404901) (lf 132506789404901)) (lf 3547567)) (node (node (lf 7046832169) (lf 138554572243056) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 1022425978204897318) (lf 112713566560397) (lf 112713566560397)) (lf 17114734831) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 8855419034664868462636) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1044959920468590648) (lf 44535523106831) (lf 44535523106831)) (lf 8892402629997261095088)) (node (node (lf 13624369291) (lf 125353251864622) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 1035930175722487866) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 8560117989505461846028) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 83418980840614172431630340) (lf 102266124582956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399665325) (lf 1135032458745249888) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 972880883940524058) (lf 843875) (lf 843875)) (lf 3490077)) (node (node (lf 10805772432) (lf 125358150811726) (lf 10805772432) (lf 10805772432)) (node (lf 5436416071) (lf 1022425977131155478) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 120958090985520) (lf 1941731) (lf 1941731)) (lf 3342673))) (node (node (node (lf 1220741) (lf 1089582) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 113256140750894) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1022424880303865918) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 1171471) (lf 918836587491065914) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8043744299713359953998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584074776) (lf 7674566188674247294990) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9335178535360133824700)) (node (node (lf 2214797335) (lf 13825065006) (lf 2214797335) (lf 2214797335)) (node (lf 4228325409) (lf 1022418279878557708) (lf 4228325409) (lf 4228325409)) (node (lf 128108474179749) (lf 846773497706709024) (lf 128108474179749) (lf 128108474179749)) (lf 3457325)) (node (node (lf 88255274414894044227608580) (lf 14362083414) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 1044959918455324698) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 990910678028714046) (lf 8389501029) (lf 8389501029)) (lf 3473755))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 837768493180338228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 941365585509941392) (lf 124808529166416) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389566549)) (node (node (lf 3288604689) (lf 6443139079) (lf 3288604689) (lf 3288604689)) (node (lf 855785096216887446) (lf 1026938369496236116) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126020867820241098) (lf 990888684977258516) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195139)) (node (node (lf 12416458905) (lf 119858847760436) (lf 12416458905) (lf 12416458905)) (node (lf 55530505150531) (lf 1022413881966198798) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 990896382364074016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391803)) (node (node (lf 15503532199) (lf 983136) (lf 15503532199) (lf 15503532199)) (node (lf 14698537163) (lf 1022413883442593828) (lf 14698537163) (lf 14698537163)) (lf 1957999) (lf 3359079))) (node (node (node (lf 1384601) (lf 981879285827190828) (lf 1384601) (lf 1384601)) (node (lf 131953275011216) (lf 98964100350004) (lf 131953275011216) (lf 131953275011216)) (node (lf 48933972254741) (lf 846761401736445964) (lf 48933972254741) (lf 48933972254741)) (lf 17114783975)) (node (node (lf 3422724115) (lf 125351037239301) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 8486529212276024311894) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 1044956069761974292) (lf 69825498701903) (lf 69825498701903)) (lf 3211535)) (node (node (lf 2214813709) (lf 138550948364346) (lf 2214813709) (lf 2214813709)) (node (lf 56630687948871) (lf 1022418280415428628) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461608) (lf 990893084902883376) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741)) (node (node (lf 12416524455) (lf 810742494416715820) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 103365904982064) (lf 114912724033677) (lf 114912724033677)) (lf 17114718415) (lf 3359091))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 8043591158634331406380) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 1022431476434206768) (lf 130306960629901) (lf 130306960629901)) (lf 13577312605488510795824)) (node (node (lf 1006739467) (lf 1080958477495304236) (lf 1006739467) (lf 1006739467)) (node (lf 3959840803) (lf 1026919679140855860) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 7969714092754625363980) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 12013707411) (lf 139646903238752) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 1144031961552978006) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393756520526) (lf 6493974574551758274586) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178773)) (node (node (lf 156132396138508) (lf 119860458373196) (lf 156132396138508) (lf 156132396138508)) (node (lf 98531217821735768159698950) (lf 1022431474555158548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909421) (lf 936852088397889584) (lf 909421) (lf 909421)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 1144008871808598060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929465358) (lf 124807858847814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974947)) (node (node (lf 3020038157) (lf 139646903238702) (lf 3020038157) (lf 3020038157)) (node (lf 103916265447589) (lf 9298086866831360507980) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 990896381021896716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 98966248267908) (lf 119858310889516) (lf 98966248267908) (lf 98966248267908)) (node (lf 138551150198964) (lf 1144052852273938528) (lf 138551150198964) (lf 138551150198964)) (node (lf 1859779) (lf 990900780007997466) (lf 1859779) (lf 1859779)) (lf 3260709)) (node (node (lf 12013838499) (lf 139651802185806) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 1022407285701640218) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 990910677626060856) (lf 1958059) (lf 1958059)) (lf 3490133))) (node (node (node (lf 319495) (lf 13691314252) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 117654187327534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 124809335308356) (lf 62128917192781) (lf 62128917192781)) (lf 2056403)) (node (node (lf 927820697673220230) (lf 102263507845178) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819308695) (lf 9371909873022863589454) (lf 12819308695) (lf 12819308695)) (node (lf 119311374549144) (lf 972855591146553358) (lf 119311374549144) (lf 119311374549144)) (lf 14093884496544365527102)) (node (node (lf 5972893717) (lf 15301640238) (lf 5972893717) (lf 5972893717)) (node (lf 175926021586976) (lf 1022431474018287628) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074083391570215076) (lf 846777895753285664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457327)) (node (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 103364831240224) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 972891875030270032) (lf 7315497005) (lf 7315497005)) (lf 3375457))) (node (node (node (lf 1187975) (lf 1089656) (lf 1187975) (lf 1187975)) (node (lf 3288719377) (lf 963869282075836468) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1044959922616074328) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 11879456911) (lf 1026938371845161046) (lf 11879456911) (lf 11879456911)) (node (lf 1107989973884518550) (lf 125351037239380) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 139103053766861) (lf 855787293226024980) (lf 139103053766861) (lf 139103053766861)) (lf 3547567)) (node (node (lf 3959644171) (lf 139650057355316) (lf 3959644171) (lf 3959644171)) (node (lf 97926681079912863791333380) (lf 1022425976594284558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 891800693458386976) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 3288670247) (lf 138553766936676) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 124805576376356) (lf 1679437) (lf 1679437)) (lf 8523735143) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 837764095133827116) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 124806381682736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194289)) (node (node (lf 10403029131) (lf 98964972404782) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 918836585008037946) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 990883186882166796) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164280)) (node (node (lf 14161207443) (lf 125352379449351) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 1080983764853325914) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 990882088310046746) (lf 53332287299617) (lf 53332287299617)) (lf 3162391)) (node (node (lf 270353) (lf 13691191372) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1044959918052671508) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 1044938479454978096) (lf 909411) (lf 909411)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 98961684070446) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 124809066807384) (lf 131405666967695) (lf 131405666967695)) (lf 811059)) (node (node (lf 112711552835723) (lf 98964972666932) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 8486484170782192386124) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 990910674673270796) (lf 53332287348821) (lf 53332287348821)) (lf 208915598884972)) (node (node (lf 10268893331) (lf 131952938975276) (lf 10268893331) (lf 10268893331)) (node (lf 4228341807) (lf 1022395190134030348) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 1044956070164627482) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 55528894275619) (lf 15301640276) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512069) (lf 124807187480602) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 120959433932868) (lf 1663147) (lf 1663147)) (lf 3178841))) (node (node (node (lf 1368199) (lf 1089620) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 125351037239342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 1022435875957178438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9224480056518695862450)) (node (node (lf 1140973581) (lf 112156629106695) (lf 1140973581) (lf 1140973581)) (node (lf 16577405079) (lf 1026933971449806926) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844703002650) (lf 6493974571253223391252) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1148555360443678910)) (node (node (lf 10268893333) (lf 16912449582) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 124803965763596) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 8560118000500578123808) (lf 131407277777095) (lf 131407277777095)) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 131956025983066) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 1022431475360464928) (lf 5302214667) (lf 5302214667)) (lf 16175177901) (lf 3490145))) (node (node (node (lf 1187973) (lf 17046741118) (lf 1187973) (lf 1187973)) (node (lf 7583703057) (lf 963869284357554228) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 127558583386206) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 14026940557) (lf 117655797940229) (lf 14026940557) (lf 14026940557)) (node (lf 8120639513) (lf 139646433427540) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944780) (lf 103364025892884) (lf 138553297944780) (lf 138553297944780)) (lf 3227913)) (node (node (lf 102264984453258) (lf 117660227125306) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840311491) (lf 124804099981326) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807456308923179341512744) (lf 972865486751203360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)) (node (node (lf 3825541157) (lf 138553901154406) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 103365233893414) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523735087) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 8855401020266358947884) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784587) (lf 1022424879901212728) (lf 52232238784587) (lf 52232238784587)) (lf 16175145137)) (node (node (lf 11476787339) (lf 117656670355502) (lf 11476787339) (lf 11476787339)) (node (lf 1466515) (lf 981886979791339578) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 7231952416195958210572) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 1220629) (lf 139646903238776) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1144034160576233562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738332016672) (lf 990893083426488346) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293463)) (node (node (lf 10805772432) (lf 117661569302606) (lf 10805772432) (lf 10805772432)) (node (lf 8486466157489704943750) (lf 103364160151574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 936845485825196080) (lf 614443) (lf 614443)) (lf 3178833))) (node (node (node (lf 303109) (lf 11543814188) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 102260219002926) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 15235252318) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056437)) (node (node (lf 7527046280383705464964) (lf 98964972961844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759972) (lf 1144026463994642508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 6125039686479826386958) (lf 66526963769417) (lf 66526963769417)) (lf 16980484317)) (node (node (lf 963853893275631750) (lf 12080021550) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 1022407284762116108) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 738678306127511584) (lf 130307766132901) (lf 130307766132901)) (lf 3375405)) (node (node (lf 88253503491431971867082756) (lf 16912449620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1022435873004388378) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 118759873036376) (lf 8389533805) (lf 8389533805)) (lf 3359067))) (node (node (node (lf 204805) (lf 14630838362) (lf 204805) (lf 204805)) (node (lf 34637770711055) (lf 125352379449390) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579145) (lf 1022435876628267088) (lf 132505178579145) (lf 132505178579145)) (lf 8121131093)) (node (node (lf 2214731789) (lf 117656670355540) (lf 2214731789) (lf 2214731789)) (node (lf 12819161239) (lf 1035941172046774350) (lf 12819161239) (lf 12819161239)) (node (lf 121510733439131) (lf 6789140490831622602772) (lf 121510733439131) (lf 121510733439131)) (lf 2081008)) (node (node (lf 10805780629) (lf 113261777895476) (lf 10805780629) (lf 10805780629)) (node (lf 14161633475) (lf 1022405085873045518) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 120958896832544) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 88859811084653856798556166) (lf 15301640288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 124805307940896) (lf 14698520779) (lf 14698520779)) (lf 16980484301) (lf 3424613))) (node (node (node (lf 1253521) (lf 837764097616855084) (lf 1253521) (lf 1253521)) (node (lf 97318323159184) (lf 1026919677798645812) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569875) (lf 846758103201513484) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 1204243) (lf 1080983766396960858) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 1035945568885276758) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 936830092662407188) (lf 69825498701915) (lf 69825498701915)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 126456320278586) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 1022405086275698708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 7010555471708161441828) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)) (node (node (lf 7046897705) (lf 139654083887216) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 124809335062566) (lf 121509793849485) (lf 121509793849485)) (lf 16175194319) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 9371927868729675431980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232238784527) (lf 104466221916222) (lf 52232238784527) (lf 52232238784527)) (lf 974965)) (node (node (lf 7453250302387237781643) (lf 131950321729582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 1080966172667281466) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 855787292689154060) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 112161729380396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021045) (lf 1144039658134208608) (lf 139100906021045) (lf 139100906021045)) (node (lf 811075) (lf 120958896783386) (lf 811075) (lf 811075)) (lf 3522845)) (node (node (lf 10805772432) (lf 126457662455886) (lf 10805772432) (lf 10805772432)) (node (lf 5973286983) (lf 1022435872735952918) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 972880885953790008) (lf 1941707) (lf 1941707)) (lf 3375445))) (node (node (node (lf 1351813) (lf 1105966) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 1035941170838618158) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 124809335259198) (lf 53331750412365) (lf 53331750412365)) (lf 2023651)) (node (node (lf 43433863553039) (lf 102263507550266) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424645268) (lf 963883576398102606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564376776) (lf 990879888481452046) (lf 14564376776) (lf 14564376776)) (lf 2089087)) (node (node (lf 3825410071) (lf 688174) (lf 3825410071) (lf 3825410071)) (node (lf 4228259873) (lf 103363489062924) (lf 4228259873) (lf 4228259873)) (node (lf 134705543946405) (lf 7674638256163890004000) (lf 134705543946405) (lf 134705543946405)) (lf 3506477)) (node (node (lf 99517413499043) (lf 125358687682646) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 1022407286104293408) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 990910678431367236) (lf 7315693645) (lf 7315693645)) (lf 3490139))) (node (node (node (lf 335897) (lf 15435874309) (lf 335897) (lf 335897)) (node (lf 1450033) (lf 8043699249423435006004) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 1044959922079203408) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566517)) (node (node (lf 5436088337) (lf 131950321729620) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974287270054) (lf 1035945568885194836) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1126020867820241050) (lf 846777894947979284) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326211)) (node (node (lf 14563942553) (lf 12080382004) (lf 14563942553) (lf 14563942553)) (node (lf 55531042021443) (lf 1022418280012775438) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 855771896439357472) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 15503515811) (lf 16912449632) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 103365099675684) (lf 13893197963) (lf 13893197963)) (lf 7584211047) (lf 3424615))) (node (node (node (lf 1646745) (lf 94564442800133) (lf 1646745) (lf 1646745)) (node (lf 131953274978448) (lf 1135006070466150452) (lf 131953274978448) (lf 131953274978448)) (node (lf 12544308436063486623812) (lf 990876589812301836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114783959)) (node (node (lf 1812127763) (lf 125351037239303) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 8855464093750886432854) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909938767) (lf 990876590483390486) (lf 52232909938767) (lf 52232909938767)) (lf 3244303)) (node (node (lf 1812111373) (lf 139650460008506) (lf 1812111373) (lf 1812111373)) (node (lf 98530627489893313900199942) (lf 103364025933844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855486620552901755048) (lf 8560118009296671146032) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509)) (node (node (lf 15637749927) (lf 963864884029014060) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 124807187660848) (lf 121510062301325) (lf 121510062301325)) (lf 1974385) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p26854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c2de8e898d2e3a2277ac65b0b7a1aae34b86aa8e7b1fec39e4ea1879a377a683c17f17491d067508740999f341c667817f19013bce6ed83448d5b1a5c3564de9842637a2778c1d304be09623cac7fb0f293bbe19983311121320e3b5834698fb31f4641817f1a1131f60bd818118f93a36746875a9ddb208c775c6e70685125624a864e8e7706d439d47d9850a0a823a8c2a10fb21fec3a8473b8cc6146c2e08261041e14cc11287d7101a1cea6f9cdf30c653ba60f28bf89a9f01bc03982769a9317cc2ad4d31807e01046988d4f0a5e3522773ce030ed11ede3db88270f8e1442772c29305bd3b8e3fd87d89dc31a8435283389dbf179c2a646ef900a1bbc032444d889a3b2676480649d97019476581b69dbb1f5c406881c9db7054c0414ed98f5e1c3e409870e8fff206c3ff863291a712344694709902a1c22569c0f902552b1e56984f309ea13dc5634ad39db22b4c27f8afa9db314042818abe95e72b242828af0959b2bcc27c8acc957b13ec27e8abc9003013402782e68f5b203440086328e9b206c3a646fb90261bea33dc67b09221eb42a64ed78f321bde40a86f69dab057c07880829da70134768c04f05c53b3e07980829d9b0d6c23f4ecb8e461bb2378c0650de21ec2764c6ef100a1e6a392c8050e493b1e07480829d8b376c1a14ec382c2020a3dfc6a30d4a05ca0bac6790a0211b426787bf0fa21d8c41782ff0b261b220b9c175004605ca760c21105fd1aa66ef865d0b161aa275fc0f3033a01fc2314ebd8326355a75dc5c50d5d1d963b287750f81118623087b68f5720343d54eb981ea020a722c7750ec91f863fd87e08b33166472287608d871a64361862b05f53ade3e485129d6b380c40b4eb38b9a1b62758c46d09e61332757c0f508ca02041404ead9caa16c2755c81b0f913aa607380c69caf16a432484e2897f12fc72b4ea78ac21812700c5c701563802752c57d1d47081c17b4ea1904e1da274fc45108693a7613083469d370eec0414e998b961b5a74bc6f100c9374635285af043608746e8449388da124a74ac5570b011ba637487369d2705f41134e918bc21b023f6c7ed0b313a3e2e783dd1d013996352864d05320a6c73284e48dc31b8440c4e8d8dd23a22745c769068d3a2640b86a89d0f209c3db4e578d36134426785911cad3a1635d8d709bff1a940b683e31bfe3a0a363c6990d8d3a0e352821d02da0c62412c07b00fe065a3e7c5ed0d8d1ee634b85c504c21abc1a3881910361daa372c5f71c3512fe34b882510521ba437088170f7212fa261c6e50f9d12fe26884cf0b16188c354427d897e01fc261427984fa01e413c44a98d4a0cdc6e644a3895219042514e818bee16c273fc3df07b600ba73ec6990cee179c3614e7b8a4a17ec1c786830ab939e61e98e509cef19745354e7583fe07e42a14e738a4a14a40f047e98dd21fa42cc4e718b32205c41387e89cdf173c70f81e09cdb1b943df4e6b90361ee2734c3e31cc9399e04e816b1ccb0f8401743d587b20f540174e63805605c2730c64f1cbf02741ab8113005d397619085d9048d396e13586049cb31f7c4154e578c521b0272ac5270a5200ba3c8c7fb0f21394e6ec87f29ca3176c70d4e4f8d321b0a71fce3f10491f7e40687de9c9b084c12c4e4b841e098c12c47eb8fd616623d6c7e10ff61eb2724c0ed04fd391e2cc87bd1c8b1fec3f646c18d321b02721c16105ed39063db8e3f904e205a3a3c7fb0e8d38f608181228de31fc43784e3b869a0e4a2a8c04f0aa2078215fc03f03f2068c0e642b5856a18f415f4e3981e2067a059c03b047602ca71bc46f09bd38d608481070c9d38ce14683129c631a1c09b4e2f8c8619342504d63873e0ea46b14e2d807a05640414e2b8346072c0e4866b057138a60d181ca9c4f0ae415a866b040a1602712c05106a60f4c1c84e23809e08540f04e219c3616c435181789c3f07ec0fc82469c3b2f341ce8bce9c371a9410b85b09c3300ec1218401016d047e082811e9c2f0f5c2d84e158c2a1192709c051076a020a708c5250d4219f43274e0f847e3812706c1050556047a705ce05016a176c1234e0981d60652703c3bf0c2a160a702c03b01651c8e40a87228f0705740ce4007801a001c000806506fe1bac371c8130f051ac60da86e28b1b0efc04145898b121ac440b86e90eb61ff417d85950c6516262c4858d0c660bec6f9c801101a1d7a3f7c10302491e3e3518df28dc70d8c33080ab0a3614d43eb86e30e761e3c114859707dd1e4e3c985990dca1fba6f2c46f0d46379427283e10725380e413875a9bef37dc2884461904e1f1a22dc45b00f61182700c43f078e0fb26ffc64d09c9066e0cd84e49baf09846eb42298b8e08a26fec28d0579150629185409bf71a1c3274773835a097c11246e78dce1dca6fcc2930c9d37de6ec87c69beb1a8c2378df387ba13726f8c6a31bc937be32f85c50d5537b63528293062537ae414875d90361d72114c0ab045137a614282fa9bcf0eec2c147978df6204c3cb4de587ba11bc27247eb90361faa6f1c4b30cea378632c82eb0d21377e34d846b0999377613085ef06660d0c3618ddb8ed2376641388249baf064c1a34dd58156320a6e9c0ab03093746271819b88ea11dc0174199833201dc0cd4dcf86a60e5a6e6c6810d9d15f603b807d050115ee2bd80810af9) (q (ReplayFast.packedGroup 6 0x1ab27cac6730f593e4e335864e9f2311ac267453586c614d27c7c1c705793e361468f0b1c653e2e295836686130c243274f899cfe16c2794c66b1e513e1e78583189f0b1a0c3274f538bf63d4a7c1c66b0a813e06046802e82eb05a40ba4f7f8cbe1aaa7bec4b108fd3dee0e385429ef30a3418a4e0b8be2382a7bbc55f0ab53dd632f86ac9ee71bcc40b4f718dde1bfa7b7c08100fa1322756c0eb0819065e03c807d032d39860b6816b061e3ab270dc6cd0d96398470d4f6d82be132403d819c9ed701dc2324f69851a0ae27b3c30702e5090612085b09ecb071c2ea85469ec701dc2644f618cba3c5c7208ad29ebf0c7c35e4f5d813605ba7adc46908fd0c4e10b83129eb30a34327475b8cba12bc356875b0a253b26764844a9eaf085c7194f55812238127a9c38f08611b0632e8679095e1b042894f5186a20dc27a7c5c50d551dd63ba879a8d831f243e386e11bb21aac2c386c09e9b157c1bd85589e9739b42674f498abe12b43464f478f4e20827a2c34d07213d0e32a846d09623caa7a0c5f90cfa15742ac81ff0b093cfe1b2876700c91e263c488069e7b0ba415b46339cda18ca792c5d11e493cae1b18f2a9e7702540624f398dc2202279bc16109913cd632a85630d1d3cce10585829d6f12bc354c6a91d6d3cc63eb87ba9e5f0a1417e40cb812a032a796c5631c9716fc7254f2b9d762b4a794c1c7056d1aa673586e10d511bf636e86fc9e4f04ac38786de9e4b199c2a04ea9812a3aa2791c095018d3c861e984308fe30f243f84f1f88c2144a78ec5311e3711fc78cc7a70fb53c5e2e186aa9e2b084c78a4eff8b863bfc72086aa9e2b1aac789ceb505fd3c4607480c89e1f12d42884f0581e6065a77fc46d0792133276fc2090afd3b061e684cc9d7711fc3d187ba9bbf0f3440b8e871bbd3ac632b84b50d1939be23784dc9c970d8c2984e2b89661a32706c0e70191382e10787e6886716942194de9869a0e526f2c5630d193776258868c95a70f246ef48278d4a3c122c4c6970b11026602580989037148c77f467b8a3a19ea0bac69d02e91aa634b86a8902b013c737419b8d46066a409c03f1c55203601d8e0a90171a646ee480580a23792401c69d1bd11ff60228ad28ff7147476f47f98d3a3b023f8c69b1d611fb634b8eba8fbb179472541278076049a3eac1591c190bfe34e82fe8a63146c298454d8a3a15320dcc037037106ee01b81ba836f00dc0db436780720d9a1b2c03906c90da601c8368815b00cc056412b808a04aa096c045025904a60228128823b00d408e40c180860302061c0430185075e02381d683b3011c0ec41d5808e07520edc04703b50dae01c836a837b00dc0de438180920e021c1c04907050dfe024837e870f01241c3438580920e12362c6990d891ce640d87388f43206c3d047d190361f52379c8270de51e2641387dc8efb1fc43be47318fe21cc2393c7f10e4d1c063f887008f0f1fc43c4477b900a1dea397c8050e5d1c4e40287128eeb20143c347538eea1d4a38fc7750e3d1e9e3e887a68e3b1f4438e47e78ff61fb23f2c7fb0ff11f5e406880a8e9f20343a747a3901a1e8a3c0c80d0fad1d9e3b387808f8b1d9c3f347b58ece1ed23cec7670f391e363b3878c8ef31f143f247498f8a1d22399c7c50e651ca63e287288dbb205436e472b902a1de236dc8130db51bd6409872a8c67200c31946f38ffa18ca032c6f500c91bb637980648dd71bb403246df8dd6019200ac6df00291b7636e801481430d8c2df866107de028412681ad0a691f3e34c87ce85f71a7417d42fd8d3a0bf2180c69d06011abe34b86ae8d931a6436444d18d361342266c69b0999133e34d84ce89a71a6c26945338a3614ca29ac51b0a691ac62e386b086a701441a94ea980963aa26a4c5251a9133de2288cf69c630134718455183f61542059c0ed016539d62918e749c7b00f471e4e3b80a238ea72ec2171cb938de3518e369c671a947194e2983f238a208fc03d023d38660778e189c0f082c70341e1809e07821cac05107290e5e0288396872701441c9439180a20e426e7c0511b9d1b3e35086ce9b9b1a846e641cb807e072a270c6a309c1137e35184de86371a9418d44e58d46139226ec6a309b9138e35184e2817300ec05c40b5807602d20d5c52903550d662938358824b00f40924121807a0482065c04b01951576292855c8fdf00f43f74137809a04da064c04b0191031602580c4818f012c06340b7807602da05dc03b0175048e01e81229e1b00f409345438a46150a2adc5250ab515662928558839300fc0e441d1807e07420e6c03f0399073e01f81ce86e701041b9437180820dc21bbc04106ed0dd6020837486f301041bc43138d4a0c4a18ac6a506290c5e352831686331a9418c4def8d2e37ba2a2c5230a89151e29185468d7b1a7c35e4e578d46395a739c04f1ce51b6e36d80149a9703740708d4a8133031404b80990b610d561ca852706aa193a783c64f022a3c1a785c5ab043a086c3278f0988e211cc0174f078b5616a404f8e5486a70d4c1c94f0587ae139418785b09e0717040da82249e0301442514eff8a5216ac0e682489dfb057c0cf4efb82f6060463f4cf78bee33ce1e98436996b33dc65a841d19e53be600f802102e13aae0c989de9d1b1a5c74648199bb21f4a3adceab10311ba6374875a9def) (ReplayFast.packedGroup 6 0x1a343c4854ca0db0a4471a82bca0d7393c2c982fa88f71d3c3eb87ad054611ec34850698fae1fda833c26b04491f6617587d89cb716ec72d50658d1611fa831cee30f794186760905f9cda2084357505d9dce0d0a82dc6a10d02402282cc21105f5415e342864e9e7b20b44158ee30fae14cc34781ad1e79412e825882ca0ab0a346fe82b702b204823e8c7d10fe9414e2b48533209e1a3a828c5690a61413e3e88808a09b093c12581bf043200ba825c7e50c093dee2ea8f7a9f1b1a947c641318052008c09887fa9f730e541c88e251f714126087810d0c9d3f6e0468fda8e0b1e34382504781ca0652801c1552005411623e841381f20472205c4130b3e102a821c40707ee16c214cc29904360c62820c157024140fe01980db0dbd154e2a984990729182e1df84650c22182c2d8503d8556048a81cc3c10b0240e42a3503b83660da281cc5830b92160281bc66b0a8d40d6031805f083a0dfc09690338f1a1c6221cc47d06960d92219c43308711d262fc86ce84e31bb43a48270a06324f427c8940a05f03d4232502d87fe1192815c0ef08c53eae03e8faaa05304a400781d499e717f467950278b361694207502582be131a811ce0320431da41a2501f8e1e1ff280ec46f1285406e040807908c540660818120a02f03ac77e501587421bba809c0f508c61006040827e87e7176433486bc85cb0fcc20085b085bb0b9432182dca023051c07c900f891a04aa806c42d018d098e4a289db04c624a2805c1110c9d4026145864e834f069c0e642b3840a00a471a82b3200f14ec0e6500589321312801c49b026d400608281209fff1aec6a84ffd8a7a0dd27fdc68709493fe61fc83708f871c043e14ff7872615d42314ff5811e02d27f9c09b02e13fc60dd8fef83b21bd43904fed8e1e04aa7f5c297005d396672c86fe9fd3251449e84fd12a13f9e29c83749fcb023407180c68d87376470186c29fc71dac3b4875d1bb21b0a7f0c64b0c7e0b8a7efc69d1fba1f9c3b0882d0d853f76313862f1bd7393c6f582fa9fab02447e9c0ef01693b8610081cc9d37080c0e54a13827a3c8407f86ff0e2604aa3a0c0411d35004674b80650e2a1e34095801106fd16b61d4850f01be11321c6c53d06f108b677085f708a217341e98431086e1d0430e820b076a284c2d8838d0b0216b4106855f045a0ce419682e90da227b44f789770ca63f5435645ad87a616b21c6c5f708a20f4c21b85cd142616c404b84310e8218741da838d0aea3f4c7edc0e301893f6633a84b309e612426d8cdb71b6214346aa4df39be6200a39cc73906853f5640e88170fae380c347862b05f51d062fb845107a610dc2e68a130e813f3616482c51a913f2e07f81289f8f056415482f69e43022c0614e598e2604a2595c6850ab9284e1e984510bee14942918a13041616041da8430942711442e685f714261872522c3a918bd284e79083d3142610da516c1a103b1284e31f86450a4a0f4c0738fd4845b11441e985f7045a10c23efc17302291d060738ee1013115ce39486ec87131de42b9422d8b9a11441e98549045a121c1c4840d0bee10dc046874101891d165928563163d1d061e984510bee038c21b458780f201dc17b422d80a215241e985cd08a217dc116861d0abe082c1da85810a4610dc3a286a10da21b2c2d880970fbe19ac2c3838906aa0a942a34587858e025c3ef866b041a02f4028837b07a63f1c19682e9094a1fec2338a2d034a0854339854706b61d04329868f101e20243f086e10a9a161c35547418e8219cc32b868f101e20243f087a10a9a11fc2f584b514a51d065098741148928b604b820d07a63f1c19682e91e1208545164b098b8a296632e86aa945b02f4498894d0e8317ac130825b0e820d0a3efc2f700ee03123a2c4510bee1734116861d07a615241da820b0b02148c0288fc705920b043a2869f0cce3f2c2d88f0b06711d162a4820b076a160416382c9065a0dec2af87df07a610dc2918fc705d21d1452c8a2d0b61296632384a5160e194c339868f1e721ab2516c5ad06711fee78484a48b5b025c2d682c1059201447e380c500ee038c17b840d0cd63c2c1c44745865a0dec3ef80bd00a22c2425286470b62083404b8f0914b208543a2826114591f7e33b8e7d1cb21fea3a2c5eb04b61d143a387df105a153473e8673165508b622883d30bee08b40738436845b185c1e985cd08a217dc21b8fcd1dc20b241164fcd8a920f4c7e64fd78426096a7eac22d1f9b0e242068de9811a03121c4c3af1bd108b6103805107a63f1c1c583890106054c252863b0c9a19247e6822d1fa70dd42064fd1834206da7e7c237039508b62d88437045a3f227e6c0510a46150c2d8864f034a10dc04b8f089f971a7c02883551bd21acc2044fc981ce09da7e3c041007610327e2c6a5052637ea7e1c15b1e193f0631e83189c7f38fc3564fbf895e046c23484809f7b03ac05d4fbb8bf6077c2ae4fb98bf616c2114c1ad04513ede3a782a28e731ce43b54fb582360a8a7d9c6bb1f5d3ec632986ac9f5f0a4c19b83149f5b16fc29a4fab80ee09fa1f7c3c907dd3e8e74b8fa29f533a1c38d4fa78ce21b127d2c11308f2009c0b84fa38f6212ea76bced701593e862e186ae9f3f042c09b4d0b82e6342a7cec11705d20ae27cdc5fb0d060e3c2ac4f99836a198c2994f978cba))) (q (q (ReplayFast.packedGroup 6 0xe4c25390f714f229f43a28af3186d29f657b8ad116462ba4282811b196929e6291852514fa29dc2b18a78a20f16ac30d83ff01de091c7fa8a9d055643865c0817b175d43060d78c3a97d705648004b738bb206bc2d5824d15c22a7415591009607035c06f8b4695c305740cf80f101d6092a3efc5d90c7206bc35e85ab0a46149c3ef90e1048e09341038ae102b22bfc58184e7024204145f54b038bb218e40d786bd0b56438412687df048e081c570815901da4302580c02302412bfe202837695c3192c29185270c720af484c82f702c2054c56e840506e52b7631f8649094e148c56e8b85171e2dcc5c18b8916f212342978b031602159c57f4add8c9218fc2538c3b184e2e646118c2f091a11f456e8ae0a1c31f7c2ec8639035e1af42d185a9153a0aac870910107fe03bc22d80b5011a10ea882c03500722e0a870ca9d055606bc870823722032f2487ccb4103022e02870c2030fbe06bc739852516422f645e78bcd17822f0c2a5860113d52c866158bf10a4a30ec5ff8c270c02152c0c98b20a18f007c03380b495bf18fc32484a10b4616a42188b77179e2f345e890e115722f5a3efc5d90c7206bc35e85ab15be1f7c863824721930aac54e50c78bb206bc31c86bd15be1f7c0ac85ab040e0bdc1558e4904994306879812097d72f240c98c3b0c9616ac18c85232192308c5d78be10a5e05a45854adf80a216ac292852707620e54816824d049600fc10180f5218e2b7c04147df8a4a14a429390f9072602040f085d90b5606bc880824b0a4a149c87c8393075e0ecc1cc807b072e18e435e91030fbe023c8838beb090e43dc5e48c2b2182037c8828b80a20f011c0218b5a8fbf1494293839300f6168c324807500a218fc32587dea20b00d40a186f108fa432a881c08d018d4406292852721f20e4c87fc08100f609fa87cc5a30b5243e4103843721fb039c13f50f98bb218e40d786bd0b5643e412550fb9856143c6174c1198560eac1d48c6697d72fac60881e717f12fae0fa81eb17d543e601d80510c7e168c2d486490c9610dc071808d0fbf395405a84e70fbd43de87b8bd117ae14245e750f7a1ee315c2858c5ca1ef143c2868c64a1cf2e242878b868fbf1b5c25486cf058e1f7a86cc16107661322866c7150255432e5e5817b176143065c4817b176d426603f808105ed2c163008c0c9607148c2928afd160a15a45814ab98836122455c4f2f82ae3c3271ec12b1db212e23bac4890ee92a362b08a8c987f04140924be58a520afc0e6807d1c7a3f8258dc41b1d9106be0d781991201240e1db90dc92031aec5e9481b8a461494105858100fe0bda0d7c81b21b20c841918903120206bc54ec5230a524302480d0d91206240419186bb0312426460d4903a196439a480d0cb103643641908323047e08ec86690e7035f1aec0d742c5858a2c642b48b20858b158c2b38b1a835f148c0d785630ace2a6c58d86d10e8a0cc479741af8a46149454e890112062c6453c85690ad615b40c5818f16421bb4368873316460cc45f28c3f035e0b140ec8bf6a1eb380c3a550cd83121aec86650cb8646148c29290f50b0201fc17b86bb0a4a148c2bd8617219543d635d82090416432a879c023016943c62978bcaa1df04f409550ed8efa1c52875c049008a2e72874c0230245439e35d8c6ca1af148c29286150af52b7e0a990bc95bb148c2928adf0ac62b7285ec63f0c92129240dd0d90646148c29285d921ce42f486b881b1dfa067c03f807d0b021aec6368c1b98c21a2c60d50e78d764352872cbd321c731642878c6086030c042cb84d29e3b16fc1b18f1ca1c32f2c23e8bd0a1bf13cc23684cea1bb148c2938374a1b31aec86c50db87f20edc1b950d993ba066486a4ed38c7e192c76950b9807a42e286bc06f00e2067a86ac19317a5434e0ac8f0ca1a330741a08c10a19f148c29383b906e943365e990cb98360d04606509997a62d2c0c0817d171642645dc50bda17a0574037819ea193148c2928a9d1536158454f4f2f8b5219242918525153629dc58c8e7d10521d74797816502d2138c585502d81de40b2863c1610106081c1018248a18b03bc22e50c3937a14144cd50c184060732331c6630a5e0a82579c6bf158e2bca85fc32112e52e8e6298c65091a2e8a85ec81b0f0542ee0fd81e0a17304140478e54903701e407880eb103542de19686cea16b199c35e50b39dce0d1a858c5e10ce2393a7bdc66b1ef53a561da8e948de31bc425c47758752142420d837f0eea1122857c39f069611f41c184bb215b1e1c3d850ab8baa1502854c3b309893a560ff8e94921f1a2c297890ea14f0d341ba50a583460722851c0ed1c093f662368fd8a1432eb459f817f02fa2dfc5e381570245427e2a382050a8142762e9836f0a8d426e2ed824ca133056c08f50518caa4142756c0f31d59425e13e8d6e9ccb193473250958b5e086c10e819aa12703c477e50918bea12a2847c15d05ed42361e984511ea53cf62b18f3c8d5312d4354508b82a204da720c6ab1c823b023dbc7b71d8142262308f0ea10f1aec6b650758cfa41d2842c67509661aac841cf390d19420613e8d40a0ff3ce43484e6589ca0f8c732507d8cfe17f46f8830d0d9d41ee23784a0a0f30e3c34184a0a0ef15a43465075866e1d226fcc6a51bf141ce72288311c9d41c6827868ca0df) (ReplayFast.packedGroup 6 0x88401591451b1e3ff46c18d7b03d235e414e8cd9025e0b5c6c0844b067a34f2225c1e91af23a546c281e32286008400c80830b0a3b5c07280f30bfe324c6618d87083a112a21cd1451b1e10e40f18bff18020b2c3428d79227e07946ba44398872363c8a2c1eb03ee35e41658d7a88730a740818cd900c6017c0f180f700462ffc6009145209219ac21c8580a28f031c66151458206043431a82cf0571450e031805f01ee008c21cc07b076a0efc1e083bb1b0a361c6c48d8308fa0474385877d087245061f383e9016a324a89fc10f005241241529006a27b11f41b88d82a2770a2c7c95139869a0ebc1b851378cfe43ea89ac39d06fd44ce1058082a263021c16cc0cf01850b4e16982d90c9d44be7ed8cc2a25b023407180b4a257123c1bf5129820604da160c2c90582193a893c2051c2521c6438886f0105449610582f6a247023c4064c5f820a317a80ac0492029448600c80210105447e00b801f0105447671a8120854b0ab4152864ea2370e7420d8448a23301dc03d84c8869f0d3c1b95117880a0dc279fc04906963cfa70ac3bf1c29445610585808123024404985b0a227107c0614ffd87763ff2852c1f92149444620e80c2a21f01e404080b7004e0dc2886c34b0a960e02885c08707d202b2884c1551f3d441e0718e049daf00ec075808288970e8c06a83e9010e3b5c2255105877a1192881c39b06960dfc1b2872b0f0943ee2fe86cea1830cbc401501f8ca61aaa361c33104221b0a1f9c32307e540661a883769ff30e6403d877708720f9c05a4f8b844602b215fc53b057d3b860d087330e523b82774c1a1008e1bac37687230e663b860db826103a9387e02383a10a961bb4637c73303b1317e0ad81209823078401280c497e307940d081ba800b1e1c74b800506fd2fa62e684108b1b03d42c6457f877e117c2bf83e71f152f6e01c83a51d2d2ebe1db8ff89733022c0604b81855e434a590c6690cce0732570c247049a03b405a4add98ce142c6374ab9812a3952509c0d114252a365db850f17692a1e27586bc8f6f11ac3db4a8595723052541c0d116d11dd65708775057129e63008bce8fbf2e345c84573827603e409441af8a4614945418a870ace2a120c8c19118960e8c62f418d94f23ba45f441898c2e15ea0b1c1af031a2a3476581890c9606bc0b185270a4618e42b983751dc22a340c68237056e438460a8fc318762f846118c2f0a5e09ce34589e48313058c54681af175e05f45a04163835e16ac2ec816303120934100824a831317642d581af02c6387c0f1807d00f201ac29385230c721af42b983751dc22a3470385a30a4a023c7fa90b91caa0f9c1ff9105021613240c482010c3a30ac5f88c1121f6037c0238b8102861bbc3cd8449082a0e4c59041898b5618fc32485250a4e091c1398add094a0e520b1c5d90c7206bc35e818d02c6019c0c48ff50e8b139c77c418980d200842ec8639035e16ac32585230a52093461381cc82c7148c2ec8639035e06342d5864b0a522f6c0b1807701da40620b1c5d9035e06345ed85270a4618e435e857306ea3b8454681890b56381c04181390fbe023c85c8e550216058c13e84871fea0ffc11b87452172305461d8b8118462e6461581f7074e011406f901f0dbd1f7e09c85d9035e063429385230c7215cc1ba8ee1151a16ac703864b0a5209340e6829d057204140ad8e55012a305461d8c23168230bc5b183ad03ee00e406b868b00861f7a703c03f007609322b9cee1151a06342ec8639035e1af4036807500f601fc04083990ae6381a80cc24d039a400415c457397b6088461d8c1503ee052480c8237011e3fd485c8be11caa10141ff91051572042c6118c2b173214bc06f80450ae5406680090f897b716ac32585230a5218e4125824721722f6a703ca8d031a06bc60a8e07035e2a34870807f031a18e43258baf02fa2d0411b82b71e193b86546818d035e148c292857b0c2e3b2e60a8e0786822ffa6f4c5230a523b8265ac15b0991309e09082b897b70ae40e64b8d829e40623bac77502ae38e41254a8d835e2a325b9c0f11647055c0cf4a8d83322f22545ca8d15152c660a88fe095732e0414f8be08fbf3a5c3ab82f08eeb055c704418d8bb206bc2d585230a4a0884570818d1c0e082c2bd85810bfe185c03d839907820ed41dd90990496091c15591050fbe1dd45e78bc317a22f345bb8bc101c2051c02481e704e2094c6f48b568eeb1f7c0c685250a46082c2c083bb078217640d7857b213216ac30b82470556092c1da807b00ea01b470386490c7e192c870808f1fea39541f3810b05ce129c11687748fbf06341058e728eeb1f7c5bd8b87170a2e0c5c48b8d01ba0d2c3ba47df9856308c6178c27186e11f455c427587fe02d20c6c5d90b5606bc5708bc916e6176431c81af0b561af457087df0b46149429482212182441c30e8207046e09d440a818c95a3148c2938afe94f307c40f58bda8ae715cc0de4745807200dc5f1419187560e9c621418d8a46149c3a2815915fe0bdc14e8a79031a06445f08c2b17e200dc0f883ab008e29f60d08eca94f3148c2928be117e2308c53c852f21b22c642a58c2694f32f846158bf1185e00dc0f880df0756011c0d0814b1d951d16368863f0c92192c29185250a4e18e415e90e121320bdc7fa816102a6139c173822d2206)) (q (ReplayFast.packedGroup 6 0xd409780230216344c0bf8c931fb602d466183e71c31063e66c8035025e008c010818f1a0a042c68982b3085234f40a8849d0afe05fc6498d8b1dae03ac7ed80b507fe45641da8cc307ce361c6c18d851c33035479f457f82a200ac7fe8d8308fa36242a7c3c1099112765ff8c01028e05146c48d7b227e12748a8442999b2063c176cd0502164552159c18f1a0a0e642bf8d8505da360c1d28d8902aa126c260418f99b2008c1598d85076a0bb46c1818f074a0e8c6c48d870a6e34f4857915702760e946c4802b0746361c1da85371a7a42bc3be87150e02154c02e802300522ffc6008181192638642a78415085210ac79085b11a2608c4089811103923e4c0e5454f876a00a401583930a9e3fdc22e81cb04620b92857c3a31b0e03bc7dcc181192514de0af80f32241063e1598d8519b204ec0228035025e14dc892818e9c2b1b7c387877c831f04ec0228035025e0064709815f1a7a1df438a818f1d2d1df607b81288a6f0acc6c282ed1b0633640148d89215e1df40e4914b0a6e14ac23e83b50276011401a812f01ee008c0158bff180238541b587770e561c3c3759161046202d47dc84870255458664980db019e361c8abd00d1985385601183e7016a324c1f48e151b0d452e09d8045006a04bc892c0f7019a43b68a486de8efb42bc29d852b19b20acc6c282ed1b0611f409d8045006a04bc0118019053a0a440e3904505721c2c3be8e9706d603341f38e13016e057464980d71a7942be1768d8319b204ec07b8029039a0a748a54ffb827603dc014834b08fa40d4822829d039a14ac1b48ffb0eed40d607b87071ff71c3c80742b3856615fe1cd82ed1b050ace66c813b006a0acc6c482ed1b063fec1a583c1008a04bc07b8021003204ac82b87110e2a152439587871d2e0dfc06684150106057c69e80df1b0e18542bf4ffb891e363229fd03307050bb60158ffc856700a4015916120221c44384813b06ca4114295829d03990abe09d8045025e008c1df83bb1b0e360c81f8ff9192504be0978d05055e35ec0fb8d8f05660ed46c283c11b1212341dd8d8306960efc6c3807b00c6017c07b802302561c5481a878719860dfc20a80c685670abc6bd81f71b1e07bc6ba81e91af2078c5ff8c0105da042415986350a7d0bb61578d7b03d235e40f1802905da0782713cf091ff50d9623e834b202243b41b442ed80560abc6bd81ef1aea07dc6c78ffd1b0633640f48d79025e341402f85490aae36147138d8906ca123417690ae9c4f00ac1578d7b03de35d40fb8d8f1ffa360c0f48d790aae36141a5802903c6389c2aa8549200e33645ff8c01224a13140af8d3d22ae193c0899154a2af04448aac17b1a2544960978d0500c6017c07b848720af0e0c3c68719025540ee0af8ed69c4f00ac1578d7b03de35d40fb8d8f1ffa360c66c81e91af204bc682829d05220ae471386350c76155c6c283651b1212ac13e453f8052078414b905686cb0d2c031805f06ca411423e852b0e161df41b44365891a018c02f904508fa1c1c385870d0dc61df43da836509710b3e0118e04855f008c0108019005200ac5ff8c01059e35d40f281f11af2363c16682af0aae390c7848e95227614fc0b091248a7f30045ff82cf1aea07946bc82cd052e008c0148019004200ac0f88d8f055e155c7218f090c9e3a5429c8d830cce14ac07b812f1a0a017c243853f02550abe6c282cf1aea07946bc82cd03e2363c14b812f1a0a018c02f81e301ee008c0108019005200ac5ff8c01055e05841e09151090e3c24095864f0e2a3f9c3c38d8306960e0c2a4858122764492157cd85055e36221b2c06303c60d2c1bf838306ca152421f8581077e361a157c0f7025e341402f848d02561c443958709059e35d40f28d79059a07c46c78297055e455c6c1834b22aa018c02f904508fa40ea8abc02b17fe30041dd83750a7238d43278cd90226455c689516382fe324a157c2cf1aea07946bc82cd03e2363c0978d0500be00ac5ff8c01053a41b433582af19b241146c1915f87760dd2167c12f1a0a017c07b802b059e1a1416686871af207ac6c791511b12390c6c2848d02561c44384872b22be0a741558cd9208a45867fe8d82a2bf018c0f18029039a14ac29e8d8306960da423e9155a1a63362721c3b5072914fe8af8d88859f30045ff8297059e455432781e3054a04bc682805f01ee390c6c481290052078c0e6853f1b0614ac590915f9b161c4439580631702336423e836b07ce13c28aac63b021211cc0898cd91a26455413e8d88a157072485581cca2b70ee4262515580be04bc68280f702521c44384802322b60a7482291551b0545768ac8d8aa2b7078c01481c9039a17548ab8540a2b305fc8a98c92a2af008c8aac17b02fe34f46498d8b22a703ac8a6c40501690b3e8a682cea2a305848a7514d97fe30041598cd900560a7415282f508e63ff46c1914d1b12453e1e084c4a29b04bc682805f01ee452e822870722931c3c09442cf97fe30041598cd9052e078c01481cd0a76193c0898d13059e057421cc17b1a790b3e0f182f6825f078c5ff8c01025e35ec16582cf1af207ac0f28d8f227e35d2097c12f17fe30040f481ef03ee35e46ba8d8f05b610e28a2c02100320edc767514387ce112e07580b488730afc824412f83c6040c21c82b50052043415c866b0396) (ReplayFast.packedGroup 6 0xef4041436b86ca361c0158baf1b150d960868d3d000e040c6828109020e04bc07b8023005604741578c9306ca00e46c1836b01c612da1b5c007021a34f406f81031a0a04f40828d1301ee330c1b58d851cb20aca1b5c3650072360c01583af06e20d9401c8d8301ee04bc00381031a0a043469e802b020e042408e82af0e0e324a1b2c02b000e041c084811d021a34f406f81031a0a04f420342ed8766020a159c08b222104761cc83ab073a363c08e8d84855f00cc06f813d05d904765ff8c0107460ea46c182b31b1104360038109020e00840158bff1802055c0868d87023a448476b8c93055e0eac1d183a9073a363c6c18d891b0a0ace7f385530c9d0abe0828d13020634140728cc3011200cc0668045025e0abc6c291110dfe1bbc0a08cb51b110abe0828d13020634140198045025e03dc0158cb51b12050436f86fb0e1e06f6790812b082a121c1c8411d80f62c8c003411989163632086c007018f055c7824007804633640de810b1a260abc0038d89018e11f48ae8d82818f0abc06381bd0216344c08c8d8f000e36241d6810d19b200d409780f7004600a424e817f00f6324c6c5844b1fb645341f38cc31b06010c74b86eb0e161cac1b5811c855f06f4085824f9a2610e466c40c7837a336424e82af00fe093c6c280cd037a042c68981191b1e001c6c483ad19b2008c1db8d83069605fc6498ff90dc60acc1bf8415018e330c06881951a790ace0038d89049e36142448d8c855f0acc6c3424f837a042c6898cd902fe12746498fdb07620aba0decd05008a04646c780071b120eb40868cd9006a04bc07b81bd1b0a12341278d3d06ca360c1c480cd1e4d0d960038d890232363c1d68cd91ff635d42978364871304646c780071b120eb40868cd9025e00ac2148d87228a0edc0ae8d7b0d16362c1fc913d08ca0dcc25d85ff0a560e243d9453987fa02d2214c0230852324c25bd14d1b1510a608c8d8f000e362402283ad021a04bc07b8fed207d093e6c78d89075a008c0c082ad049e324c6c583c300f645320decd05004606f403d83b1075e361c6c191410566001c6c48cd908fa011408c8d8f075a043401a812f00523a5c375870b0e5641141b5c36b053a14ac29781cd1ae90ace06d82b2837b001c0118021003200a471381bc849f00d40978023005605ec0c082ad1a26324c6c58d87096e093c28786f0837b34140de802b0722011408c8d8f000e36241d6810d19b200d409780230042006438a87191d2e1ed406680831b1a122c2148d87085a330c0678c93016a14de1ff8d8a88530eb406f85091a7a12f40ae868b1af50abe6c380d5198506f6682810d0ef9001e08681191b1e336401a812f01ee001c69e81bd1b0a0ecc1578d8701be0eac24e82ed1a09101e09780f705db011487642af8046336400382ad1a7906f60118cd9000e34f40de8d87055b06046498d8b04eb03bc13a41bd99b2001c69e82ed009204bc08c8d8f0742043466c803501be3852003cd8d055e36141568d05008a04646c781bd1b0e0eac0af810d19b200d4097848f0836001c1dc8d8306960dfc37186df207e0ace06a912f1925001e20d848f008a04bc01080191dae020c64980cd01ca40fc0038cc30df64442157c2ad1a0a011408c8d8f037a361c1d5815f021a04bc010801907663b5c0418c93019a039481f8cc30df6021c8898d8c855b33640858d13202e458a086ccd9027634140858d13021a458a0dec3bd0a6d043666c813b1a0a04340a28d7b028e36240a18d3d00c204e408c8d8f0046008401480eb1dae0ecc1dc83bd1b0a360c6c3834b0852450c0de87850e560d9c295852f1aea362c0e681cb0896101c15682310ee906f688682cb1af1063e30885848233063c6ba8cd9037a046408d82b30afe324c0bf8d131b16042c08981111a0a0abc29c8d890aab057c2644539855e011401a812f00562ffc600847d227a360c1fc83751b0e14ac29c80db0752193c74b86eb0e2a1c8c5f88d790aaa1a1c8088e431b0915fe011802101d602d42bf8d8908fa360c383c4051b1515fe1e0903a8567046401a812f01ee008c0158d3d02f606046898c931b16042c25b8d05008a0abc1278d89222e360c1598d8707463a5c38a90ef090e09f2159c0ef07fe3f54406424f88fa44f42028d82837b063c6ba8cd900460acc24e8d05037a34f40bd81811a26324c6c5824f1b1212dc2bf83a9074a361c6c183f91fa515fe09d8045006a04bc70a44b7819a037c7fa83ff1b0d093e09d80f709921df40b087111af61c2414f811c837b3364159849d1a0a063c6ba81bd2242093c2648d88849f03cc6c380cd0276011401a812f01ee0ea474b870b023a0a7414f908f1af506f666c818f05661274682857f1926362c09d80451aea00d409780f702be05746c48d7b056a0a7c08e870b0e4e093c0de8fd10a5635e481a8e951b09093e09780a701563a5c5ed83a91b06361c1fc8a61096e298a122c2450b42093a2bfc13b1aea04bc07b802300423b5c0758e0502be057440682211b1235ec14f811d0e0e1c2c38787271fa235e471185572022361224ec0210216344c0bd817f1a7a324c0a88ed6856701ec1cc83b5077e0f041dd8d851b0e36246c18147055e0acc68242af878236241dd8d83076a36141a583bf1b0e0e6403d8023091a0abc37191350853105420e91468567)))) (q (q (ReplayFast.packedGroup 6 0x11ea8bdc46b079a134a8bcc59f0b5e09328bbc35122dd45d601f803b048945b681b916d0a8545ce013802b02dd45c67b28f7b20220d448b6516f9eca3dec8b6c3bb06e145ae1e9840ea2d325f4197894e82f30ab40bc4f8f8cd63e3a8b3c5e504d21f461b187d09c2f173470b51659f5206128b1c0ab0b8e089a8b0cced194606046ab515d840e09da8acc1bf0499455e0fe82f6a2ab085c146831d0631452e18e8f569b0309e46c04e65a12a399418c514985d635ea8a3c5fd0951451619b831b0b4e12a28a1ccdd1a2a05fc64a514188d6450264dcd171a9a05f464d50538b6a414a8a0c3c909a53fee04880b495c32b84047824c8fa316d42b48ffb0fa2181289fc0ed0175427e8768318a0c719842da856908d60d8c1e4853120c6134a731c5e50c091d36404874d05450fe61fc8d3c8393427c0e483709927009c73143f987f2324a89ec3c50b6144ee4fd82eb12cd44d633a84b10d2144be6a18cdd02f63452895c15b024544a60fe81e0a24b3eac751512181de0e226e1c37d1b85426e84d84dca22f0ab40b851139b4e338c23e8da488f30d5c23c41c9a13e02041dd81c90a8537b66f685a71b9944462dd8226837b00ac0de4e759cea379e2a18de70a8d4436834868ca2174254732831aa13f151c84f81c8a20f17342fb83d319ee10c47fb8fe7081943d61e985cd19ee3fdc20750eda0a2309a866c08f01711fce3f487f2984f0a3461381051bfa3a6c15c4c27851a41540e5807d0406309a778c5f30c3a3bc46a450b582a604da825c2692095154e2b48552a1630f5c2e68e60a15f16f432d8532a15b0f5c2704e938b823a4a734c17d068d0a4632682911cd21392749c2611d263a722a9c5e50aa5429e23a83e109b939461eb8e50a13719242d8508f8bee10da14cd0510531412e2f085b5216215a4825507384c2083c7815061842e37b2753c2691d4d1b962e783dd0dc941661498318a0a3009401481709eff3dfc75a8802a08b0a1482c4f878d4a3e1a730c6a51cc1000e1cf80029dc307bc7704297827e0a5a70fc1eb1c3d40e627a90608b5b052c2d64f0b8d4a3c2a1aac05106a93d663358f589fbb01dc8004f5b8cba3d6a2a9c5b70aa50abe07f82ae826301c40984f2b841640e22c7c58f1fb93ade2798eb69027198479541f983f2204a002c39f00091c2e026870a856703541594f8b81b23e2a81ec0d5222540d61d3910ca023148c89d500f8282403a803c0d5221510e61f08438a00b0f048024f358ce63cd26c3c3b51b0d36161028d8487b30814803409f87b2027a805c14f22513f460f28fd09ff716d48284ff982b240f27ddc6851f753f3e1008fce8ffb04ec3fe412782ae049a3eac03d0fa93fde04691069fdb055c8004fe7875e429a3a4c67d0e913d963358f649e8b0ebc7a24e3b875e38ea714c03f1c513e4e1348ed69f070cdc6f647b585221ed27acc1c71eca101484d4f3f9cda134a3ecc6590fb13b5e197905d21813b3e72288230d593b0e198816920e60bfa72cc2071d85389e10081c88837056420d41bd86e206f41ba4e238752038436f4b8181de02ea20dcb81223900462448509000a42b425c40058912106c1bf40038092123400880050006433270cc04502821bba70ac1c91f06072a6e3c1a1037136362fb827e9b0f155c1c9438d87760e326c2c53d0399360e2e7861c9af304847868023224207047024d0581da0e22663c0e71e751e5e0678087083e143488987970891330e2d385af0875300607783ff1fe9298e1fe9138816f03bc05b458d8412163251fc09d013616c229cc0ef0a711ed6147802e8f670d345d7478581d211723bec5f707a617342d84775850a430487a82a28eab066c393c16b005d0fae2e183c907d51c2e0a88ece8e131a947ac47078b9a33dc33dc0e7013118461e383ea8aff12d4348862908fd154e13486048a6f149c29286490c7e1284271c3b1072512ee79080ff1cb1096e2f2825a896f17f42fc8a3e893b174485a444b81ca3c8a21cc027005611d40b784e2885318f4170440781d60e260478e04813f02bc10c809e86d7331c6e3841d1b850d960da8d74832f0df42b1867a82330e8c1a5841b225502de1fe80b6800f001c682810319b2042c689817b032d041e37f8b98800f041c0038081090e01f408c84c51b110a5e17891490ea9045614b8114855b044c80541198232041e08381979a7a065c00341bd8ba6150a097c2310b61004e00981b8823b0d2c89a4111883644d2083c045025e03dc015813d020e344c0898111020a336401a81bd1b0e037c08e8f26837b041c689810519b2008c1564107827a011407b90ef020e1c52086c2e50169042601c83a31d2d041e0038079025e008c015817b02fa33646498d8b020e042425b80b51b060ffc01c8d8701be047474b4007800e0414689810d1a7a0d946c381bd1b120e24077817d192506f6214810d1a7a101c66180d106ca361c00381031a0a04f40828d13008a04bc07b802b06d636146c58baf1b0600e41d28bdb0dbe1c5437d81bc86d7043469e84071986034400381031a0a04f4022812f01ee403c38a8bdb06d6360a214c10d1a7a101c66180d106ca361c00381031a0a04f4022812f01ee0ec41de83b71b0a36246c1900f17b61c52203c3651b0e101c64985372259101e003810d1a7a04141fcc17d1a250e26010801902b6) (q (ReplayFast.packedGroup 6 0x58c1918d951e3225d2003c26b1a7a001c820418b87da27244ed846b0db21f4c174887f051605a423582f90cd209e40c5826b0e7e1aec799487f85161a040b482f90db219a435081630646365415b82b911fa07042b4817322da348239fc2110b7605a417482b7057206b408b90670e6e1cfc2cb871d23391f4e235865702d20a2c34082f90db21a843e98279031609ac79986bb02e6344a0c5c88310fe062c50147d382d219a40b183231b2a23f42b487d3035a106e15b841b057923f652788ff11fa062a6cacf8f08363ca20c5c269031505e651f817894bf0c7c3a143ed8db20fb435d88cc931b1aec3a148cf8cd21a840b18f5722aa1b2c3668a3f222d23363a1897287db1b6484f8972830f13ac0c388cd07da263425a84eb14ea0bac08d8193119d263625a84eb032636544c68a5e9b2b064c25a8657088e16e428c87cd0f961f943a787d7239628c4175811b19f33ea434843ed87da12d40c9898d12c10fb625a83ed032625544c6c2eb0236233e3e490d31e6e33e23e4cda71eda35321f6c46b096a195c22383c90b72064c28c87cd0f961f243c887a31cd60fb4240817f2281233646689c9119e298455a82eb1f2628ea467c657206e46243dd874f1f6a28ca466c4eb0db2233453d8ab5153e0bac08d91850642288c0558a5104f2098482948cd89d61b644668a61151e0bac08d918506422844135857d21a63a9466e457d9afa15f467148cd8db21fac27591d712511fae4b987bd85260cdc1908312830f13ac36c83f3213e061c3de8979131a273c4978169032602ac8b290368f7b2ad45878a23153e0d460b490370f7a1f0439e871f1c8a46320c3c6d9030e0d444c38351119a12d422387eb04d608440c991630a32130c39f47eb89d61b641f9892686a3233425a84eb0db20fcc1a8819304f2247c1358d991eda350a1a8c4b50db20fcc2dc844707921fac13c83511231233636c84eb213e12d41f98969088e09e448e835184d636647b18d94830f13ac1f986690d42476483185d1093a0d44494826b030e2ab405591d4830f09ac34086a120c640442338187119e23340c58a3a830f0a2c0c35063a0c62ab48b38b0aa0c726248319189149d418e0b49062a3b313ac84f83f3151e283c8ebc0ab04d6475613c9052a13f0c7c24e83f30cd20c7c14686bd0b42427a8e9c2611dad1f763ee876ea113110c27a90891d411d46175875086db153c1e0836ca3a317e42ac4e6384d2398a78cc6570ad216d48e8869505d20adc78c82b8a3a3203c4048ee30f4214cc24081ad022e0af23c9c7930c21408e19782eb204643028e7c43d0865396e2ef85670ce6396a8e5c26923951fae34e832f042609a42f286070fea1d748db87eaa2cf459c52551cd85d63e4a8e5c5e50c0d4416020803f0a8d3c6608b81ad09023c642994ad38cfe1282230c46115a53d8e88283bd1ec53a8627a8ea09d9b195c3d187d70d2a1a442af86291d9a1502409c46b10253cde84c8f36a2ff11a48bf51c98b3e1392832c81d0f4611fa7cace4b06c641923b9c51d1f29150e2e4861d0ee6150a8e3c4b11bba3e767ce847ea38b0cbc2cb51c3867e3342058c3d30bee17342188cf71fce02c420651c18d0e3c2a8dfc6390a46309a058c0af016203128dec1531d4546ee1118d348907024405c43ef902e3a1c8a0846b103a1e8c40f879109060fba148c5a90c9d0a3e1478290a3731ed432751b78b2a18bc17d51b5837e00ba8d9c4ff1d410c5e18d8317051a0caa8d8d1931af946be2978366a35b05fc644519f830233627cec55f06b615020c1c3451f3a060a8bdc8170d593dc632e86ad0b2e205a790c5f10fcd39a679081491ee129360d682248e63084413587f91cd244422cbce031d0e11ac0b485968abb013c028855c83ab07543988714946b467c8bd4a0b946a09845054a1d943a09845265193a32636428d5c16509a546a68cf9140a34f068c171507b8cfe41ea8d2c337229517562ea8544a3470cec1a08d5c8f371e6c3bd8366a343159c339868ea33f05948a2c29322891d0e19b8dec8c0b0cb43a444cf865a37321e8c2171f05062e0b4832f042617948c891870ec61d0c3b587f51cda09647eb8343068e134c26781e901a2062c2c583d10c0e181481e8f7187563dc28cec33d0305466e71a8124a3330f742705197855a05ba8cac1692321464e19e8d42a3230cbc10982fea31f11f46b64fb585d63ed28c6c21122c602ac3fc833f0309414e8298c94a31702ac6515189865e084c3b24229823646120c3c0ab042205a481b81870f7a045c39e822905751d960b490370eca0bfa886c46f0c9d377632b8ddc9cb7443472d457d8afa3c328c3ce6b0eba165e269859705fd44d632b91349efb11a47be430186021d2a7dac2851f6925461978950a0a702ec7de80b900ee008c0478121225d1f4e2da853320a61f4c31583019d0e380c180516d8af61614342807f223940de0b491409bbb19d46ee4fa98c560a8a799c1731a290db603e858486a30a9c8b690370a860db41a88f330d0a40423a8c5bb036a15a482985330c561d420c3d1411f52061a8c2cda121a633b282ed05d2089460e13582110ff21d843af8e030e7a1e8c3b49111090206041a34f7782d22752241c17f09051f762f287470fca1f7472d81d31eed46062fc867d0ab545fe2588480a2fb08343f3447b8cae) (ReplayFast.packedGroup 6 0xde46d74a978dae172c0038669150d1f4e1f781838da2060a1f7c0070cae1f4c1f78ab716222a8c59386ad102e3a1c81b43ef87de0c9a3eec26114a10fbe34086a1000e195c19491710fba2a8454b8a8f05c22a6c2e1836307dd1f763ee89de99bf0d8c4eb47d3800e13a432b81991aae3aac3e98972990f139c35e4c0b8bee114430e47a98d3a1d743d44acb8bde393a4ecc8291c9d23363428d48800f2764003858f937a11a4258873f12bd05d65398972800f23342eb89d904fa19a42c78007063e1af427389bd02ea14044e44175896236da003c9bd0962001c4c6827d12e605d44e484e715330ce46de4a7b896226f253ac5230cce37e2539c47b12bd27664ec846f07ae233427384dc94db0bac1a2480182da05ac40088591ca9297e10682fe931b26344b949d9800e16542c789db146a297c33889d9119a001c4e4895f05d629b41908945101624a2536c2930d3e25142f7880b1c9e24a4414821702c639ac18c877d02ca29ca39cc2eb0e71297e33889d9119a175c0038669063e1b5c536832d1392175c334831f05261a7c3438a5f05d2251442c885b0bde3c2c7c3880b1c9e0594494882902c639ac3be8a7393363e42536c2930d0e452c400831521da44147c64a5f85261a1c7b48a5f007a2e347688f8694cb1aec66e4739a0e6098439c4a5fa0a20a4c7b48b8d020a4004171817100fa39cc0f085f3147d27664ec80070b2b17fc36b458f800e278223dc3310ce21a6417582850b1e11ec3af882b20d5163e2ca858e93b3001c4f08973131a276c00389c908d605a48c388291f4e39f44cd908d13b1296e35d8d0886030c045404a3586662512518cecf100528362f783331c7e393a4cdc9e11392140c4cd40ad810e033c0564a07877213224c6c331065e2952467c1fb04ed233600386d290f704cc2a74007919e001c1eb887b119a1b642738e6f04fa26f425889730f7a1f2447ec2791b31233e46788fd119923fe51f919691fb257c8e68944919f233c003887b0db2139c2eb86690d7a0c7c4b948cf90f61b642eb800709ce0fcc1eb88cd05f21a8413c88cf0d9a137484d84e108ee3d72467c7c90ea63642466c87b13b5001e43d800690fb12c4523487b8da221ec4ef40b188a202c243dc5f510f6195c43e88cd0d5a205c701881d05f21e8c13e86d10bea1a8432b8199137a251423484b1232212040bd817f17a235546438e1704660ca2466c87d07ae17d432b867f08de1b3c27281650d5a205c70188cd10b2216c8588972919b46444a24883861616c243ec7dd0bea21ee25489728fd7114487a47dd8cae1f4e8bd89c9238a25123d4d1b70ffd1e9e2ba861c8edf2514860895e8ea70cbc4a2474d8b9a11448b5471b9e9e1aac2e18a108b7711441e9840c8afb0edc1bc43ed951e2a6c170836320c90b865508ef51535001e32b8007030612d42dd82e107da29d4175811b0e361cfa1f6c4b50cae15f45038e5b14e619f42fc8a3107da12a452d42e1896a11ac17089610e7f195c175811b09021ea43d38753102233e2170c57d03261b6413c893705c209a44c687d28b7716ec4e7895d0afb12d432b82eb023615f438dc6290c621d3434845bb8db216ec4b083010f7a25e22ddc46b0afa064c36c87bd05c115f60c984b50cae0bac08d84810f521e8c3d386e70f96204439f851885c324dc44189528307272400386d9030629ec175811b06022a7c3de8a230db2294413c826105c21aec3ee857c8307001c0c1895f060305a42358657050a0c047da4183800e060c258876f0db209e438d86bb064a16ec175811b0f9235f43eed0d319b91f261358269140516ee19b869b1466282453682690bca083c2dd9137181629941e68e4714691c6e13c86d90e36297450782eb023609ac170c2e11af51c6e3408293066e3e0c7d78801187e066438d811b19b2470c673471b916228cc536871b1e151dbe00386d9217e1b640b186810d420f4452e8a3905d6046c13491850d660b848cd8cde85c3434c8928cd883170c8483041838d02060c36c8279119a1ad435d832505260cdc0c582e905d60b8451982691b32303413e84971bf1062e3b787c91f863cdc0c58ce28f9336f419f8d988edf1f242c38f370f0635b238dc2690d66362a0c5c11b12bd060e3f586d8800f061c0c58183139e060c00384b503261dbc32b89270e360cbc4a1476f85161a0436c86690d42058c191905b1b2a119c78c89ca8e37084413583470ede1db43b5873d0f461d7488887f905f605fc318848087db0cbc3ee8dd6800f060c36c85d70db212d432b83ed032619a413c871b04d6001c17483490eda1dc43eb8ecd09861a5428c856908862a648a38aca8e371a043348a0d10fa21ec500831f066e09a47c6819921010fb614586810cd21a840b18323119e365482d8a9908ce3c620c1c6d90cd20fb447e816903260a2c4a5832f0b2e1c6c3b48dd703060c8c49748fd87da1b6452f8978896f13d478f8ea087db11ac25a86d90cae42241f6868102d2064c44188fd1232396c8c184b7216d23f614586810cd21a840b183231b2a3c644a34883865e09a443fc5971d151cfe1a486010d290fb623584b50db219a42eb819314be0fb448e826b0e7e0ba413c800784d60a2c00386bb0fa706646a140078cd2001c15c473f8cae0d243b687d71d9a1a542b4897487db0a2c34086690d42))) (q (q (ReplayFast.packedGroup 6 0x465a170c2e1030a0c7c13186d285c3061419486bb05c20fbc13e89bd09621afc4c68a9887df061419485ed01410b8617083ef13c2061419486bb1252061419486d1014217b413e8007219a05943588a8f152a02ac38d46b1937a12c423486572306276a2f6c5430b5239ba1f7c3ef13c1164e35d8d0c87df24a40c283290d76061419480a10b2609f44de84b10da20fbc47e45938a8616a41f6447b85d619c440541ab88de1a0483d84a500a204d416b81ab005d0fbe13587dc87db11bc2724185925202840c28293000e3a0c05c83ed06a209f40558a7b19410fb600380a1030a0fb43a1846f0d0e29d42c9847b146a0fba23dcab7163e1ac454043ef814206141f68593000e0a4c741846f01721a1c53a874307de11ec38f80ab16821acc7e245938526150c29485ab237e0c6223dc007030a02841498e8301720fb43a187d30cd2462c38f43ef8142001c52a83ef163e1ce454043ed87da001c32b8a11144a280c78b88171bb211ec513867109d111ee3a1818487db061400386d31f5e4334278918b1311098e19b82b4830b11ec5078007030a098c1f6827d152a12c45078a8f0156328405d80b9219a3ef403b80231a3a3554090817b19d50fb600380a107da297433882eb101628e21f6c68708de2a3c35185432022149c1f68a9a88f724a413186bf08f61b5a2a1c6a308de1a1c3a9447b8422098c23d83510a8628cc2f782610d861cdc8b1454384c60cc410881850b96164c1a885c70bda09f433880a10d46001c334828b149a28f452385f7096202ac61785428edf00fc01e82bc8b27061432b800701421a8c131833108f611bc34385930ede1f222f6c5ed078e3f7a3e4ca7304c51dbe35190110ea6149c1bb8cdf18451d4e33490088b2719c45308669051640443278ab10a4a17045598f3d1cf9098e17082628a87120c6504263830a02840038263156e2a8c5138543150202ac1f7827d15f612c4650913f1b12098452a43ef8d4611bc34383ee8a87195c822875f0e9e3ed21f7cab70cd20a2c808864f163e149c1f6c36306ee308a131c0071312098c1f68a0f147209841f7827d152a12c46c485358da209e21f7ca0f1472098405086a308de1b4413c8a9f17fe179418d87d114ba2a6c1758667058235ea1f6c0a107da14d413e8a1509621b4413c83ef144514d6501846f0da209e451191cd0f9228245ff831a87db0fb413e853504c21b4413c8a7b1b1114d613e8a4709621b4413c8a5107df1f246c443ed814211bc368827907da09845ff831b19f2257a1f6c27914a21f245ff831b14660bac82e431b8cd2416a131c6d104c61b446c043018cfe1b3a0c2c18505c31d4c4b942b58db217d46e6418586a2195c3698185056a3c5c40b8e030ede25ca15acaa1144a294c67c8a7e830b0a2c00386570d02060c170827d030a283c5508a951472171c78b84690962083c130881f07da362439e86d90d9a19ac30b861b0a85061613e8007030a285425884f11b69061600386570b26084434e881f103a205c41187d71c061b9c8db87f905f605943188185226a0d0c1308a46830b1e8c39e85c701420ba415a83010c7619ac2728a4f078a0f740c243018cae0adc15c81ad022e0894240826110f90b8634080a10d4611bc8088301141e28e454d82e10b8e098440e8823056a3baa180c68101421a8c23790110602277a15ac2e906c6195c3c087a30a6a392c0d6868b056a045c24243018cae170c78b881f103a205c41187a31c061b9c1808343125209844a243019dc6195c1808a2114063e54109863105f50c068db8ee30d3a0284237865704221fe417d81650c6237c42728f95078a293c0c2ce0b159d060e36c85f50d9d05d653d8da8814305d418d8217030a0c840c18671000e0a4c8308319065a05944c483ef000e060c338818502ea0c6c19089890eca418419685d90d32195c5258a710bde0bac727882d10561f5c347855f01420c0458540a1a26a2bc40508f35078e2c347cd8ac88ecb13ac1f944e986662b2a18dc183063619c4494895f09d2251238fc6711422298451d84e985d6202a1f7c945228217bc736882f1c9d0c6e0c281830d7e05d4003831f0cd22a1a0c2c3ef030727840c18175030a085c1a8865705260cdc18d81651392450473688210d5a277a0c2c4e906a20cac0ba831d030a272238dc4b1195d061632b8185144a3c5c40b8e87235106160038657228a05948a087c11cda1c7c410871b01563aac0c244e993b21d94274800709d62a041758007164d276627480070cd21d9454347d39d321af23b2c18309d305d436984e9065a37b22c9c71b13bd13a600384e902ea0cdc6d5417582ea25ca050c7911dc6146c2df917d01410c06275849c82eb0c04338833108f61f4c55681750b2629c20bac17506021f4c55683310ce20c8c54b8a190b2711ac0b48765230e164c4ec4a97866208443b289c8851315d47cd417586021f4c0ba86bf152d06de14482870db61c840db4a4d842217bc40582610d860ba439b8a4d056d2ab623d83310ce2001c5308aad08d6338c1918a1102d208443fc8ec30ec6164479f4ce3800e11ec53086690d7e2a1e36b85cb150d1f4e18083ef8d7e1b4a1a8c00713110c0600383ef0fa62adc5888aa319c60d441804cf985d6474a1a8c32306a2289a671cb11152e0c02593cab7093a368458f909906c6) (ReplayFast.packedGroup 6 0x274431d8d7b06c62c744c7479386c61e4a39ccd831b02274467c866b0cd218ec4d187390f1d360e4ee89b51b0625ea6c4c16507d9360e3dc8ceb0b7a3bd440f87910c22208c3738d8119f217d44a6898f13a218e431a8e51126242dc6eb4d819b0233ac3dc85bd0ca21aac40b8e87136a3a844ee4501842614026c0c9a319d633e43dc866b0ca227744da83eb0162263a1f5cef5103a1e8c40f879108d60d8c7b083eb0a1211fa6bec1931d6d1ce627880b181621ce26bdc469095e11fa3c9c43f0f2534862b089ec8bc317843634cf98cd21b62675c66913f1338e334863b19bf13c43c74c878d2e146c280881f1de92c9e23584f51c811ee633587b913c92c7e8c88eb5203d1ee633587b9135d0c6e328863b06352c761eb84e495ef10342784a1b9d0e12040bd8f90928f0c3c7308ae1037e399a3dcc9470f7219c457b865114191ee63dc8b1c890b00d401c84848f73251c57b866b0cd21ee450d8b1f0db1286e1978f708f73001c25a8af70cd21b642fa89470cd618ec593832f04263e5c40e88171042208c3eb8e0309861b9c17d82ff0c560594758855f03261ee428c8347087a097c6c1861d2392286a593c6690db219ac58fd09112e92c7633589e8961b19a43694b0b90422c262618ab2928f19ac4a34afb8ff209848594af78cd619a44f34af18bfa10c2567c3b307292b261df9132956f14441bd91ce956b13ec33c8e909567064c28943ed87ae0fb253ec61d0b961b4a397c1e514f91c4e389872f20512ac604380c0955b08ec6824aab8c9e0ab426b81768cf708d485240c981ce19ec6c680c8823f055c08f4aa3817202ec866913f1f7a008c03b8123225d2a86235847e90230f4c22884088f4313cc2588809102239ac3d084c31f2225140bd8512953702e4866821d063118ce34d87f108da18ca008c39f002126266f781b51312207227fc46d09fe3b0254ccb0121452a5e8578edd1de92a563f28760951f0f243f34a87874e46ba540c6a31c2d29fe199904a826301a409847a78b921e9a3e9c6a30fa529ee3308fac94ef197478b45bb8b9a16ea53ac6611c9529ce2e08f9894e31a9470d4a61806e3ba252ec5c10ac63e648278f3494ab16fc3084a538cfa474251dc45108611ffe25a86570ffe28ea38fc7a30fae1c7a1a9ce6f1bea0d4a523ca471de929462e89104949f139c0ba461186c61842526c5750a89292e2b18775209e3ac2523c563148d1e4e1e387928c2310fc3084a0f8b6a15a450790690c07178c2218602948f3ce47584a3d896a195c3d187d7147128ee37988090f3e28e67ce8eb0946b084c17d42398d0608e2519c5f70869181e2218606944f111c2dc86068f4f17cc3d34a258bee3e22511c1411c79284628d85bf142128861ee84e4943316942084a118d3a17bc10987e6941f195483b4a098966144211cc38f095508ae11582390b61280e49e8f9b1291277e4b58f9b12ed1c7e32b871e93b713ac84f49d78426275a3e9c5250fa527660e38f65080a09122acc5f30d0615d42ac49d79d1a0bea4c6c2151b0926263a782a092e717cc0b549458cae45fa494c59b204e10441db846291fb081c716487d8a363dcc77a481981d202621acc38b06b12006020803b08211f767db881c8fa711bc7c247d187ae139c38d863b09b91f26014816e862b084c2a0421184222c2475a82fa853730fc092829b06291dd632b8f2c8ed3159c2a647538cd20c7c7c6473f947e05da39cc451220d1c7e23491c68e37175c64346c3866a17bc1098dea8d6311bc7e2458f947e05ba2a1c3010b4a39ba2a0c5f1078e1fa2280c3cd1e4110e62e4854086a33764701906a86373e6c7a4907884c7173c12542298a0226f20d5cf130d59061625290d9095505d61eb8e6e82d719d425884690f561f5c2488f4d1bb902868828082800f001c4de831b096211a439f40078142098c0ba8185064205ac0b1846f0d0e3f1453a800705d61acc11440078356098c0ba81850642085c00385d905260c6457081ad02d6195c5308a81146629dc33884e910323eb2131c6d3035706140ba87bd04c605d64b9831b02ea195c0d5431b82d6257a15ac2951fd506ae08d8775128905d60b582eb12bd05ae0c280a10d46001c14581ab056a19a42ec816307e60c8c36b8175042e452c8aa8e8302d6135c26c8e210582183c15c824b1fba3fd20bac1ab056a061419180a102c6150c13e898d067205d215ac6d303570a2c0c280a10d46001c340917103560c6c3348323056a119c80c86d106a209f44eb836314f636b21a8caab15622ad42588f18863706148d2800706a202840cc84f10d46061434091710cae10e418d83770d5a2c7475583631ac10c6e40f8ee3000e0d4436c84f1035609f405086a3030a1a048b8865708720ddc0c189d706c6392c6df855f0d16158c2588da51f9a2bda0d5c185014211bc0d582b582c60c6a0d5c0a108de001c0c286810516195c2788263056a1b646fa8e6f1c6e429c19686cd0b5e0f8c0b2816f003204d40d584ab21b20ecc17183930992155c03b845d1b06097c4a289732322391470188230ed21ab47558346835711bc340828b20f612940d58051026a46d2170c5af07c20f8c703802e830b0614170858e830b02840c282e106560c94343846f05261aec35a8fc51cae0c1c40045ed8cfe193a1f7c6a30cfe39bc71b85a907c6)) (q (ReplayFast.packedGroup 6 0x19d423484b106361a6c0b585bd1dea21f440f881d102e3b8c3d187ab0fae3a1c1b0847f09021a4434691b306be03f40a28563032e13cc00341978922124c1c09033025105ae67c825d06361ce458680070f7204042798f431b4e18e431b86350cd219d425886510bea05ac4d284510b9a1e84346855f0e0e18720b5c4f3096211a475081970f7605ac4f7431b879e0e4c334863b07d6337c1f5873904ba040425886750f7219a4328831b07da29dc5528a47000d0fb656c8aa70ac641c43ba431b8e72097408084b1161a1ee4334831b14ee26921f5c73904ba040458687b90cd619a4328863b0c7218d425b83ed134a17e400383d7090e16f452c881d02d61d241f584e5065a25ac0b28f1520610fb639c825d000e19a433584b70a021ee21f5c6cf1d66209a1c9c66913a60fac2a483cf0e72097408084b10f7219ac3348a77072612dc4cc43eb939a1ce412e80070f7219a452389d2879f1ee439c825d02020f3c00384b109f22c2c52c43cf8e72097433483cf000e3aac334873904ba19443dc81010962369431a84f913de25cc3e58512879f1ce412e80070f721ce412e8101096219d43348a0f13e9065e2f4819687272c3418d8aae85ff0f4c51d428782ca297a0c2c0470e5d040639c825d000e18d43348b0d03060fac12e8b0d0e721ee433586690ca218ec19683370202274c4e2894f030a269425b8239132210844f741858cd22c3412e897d04261ce425a87b90cd618f431d86390c6e18d420a85f1050e16cc2df85b5132227d41f685f502ca28fc8b98eab02de042c8c884a5030a12ac17187610ec60ecc1c98e950e8e130c6438ef0850f17c434e82130a360a1c0b283ed0f262642143c5f10d3a084c28d82870f8e3aac28985192322105c2cc4287842637aa080c25d161a1ce43dc86690c7216f452c8a47103e205c3c88e030a2e18442568553020225044a489430bf20fb40b286d905fe083454041018f721ce412e85bd14b2207c34b851b0ca218ec2f882130fce0f1458f816509ca296440f851b0d2e16f42f882130fce0f2c1e784b5103a1e8c2428ee306c2208426188171c061f5c42a8a350c6218ac080828709021a3434886dd0ada05143758193088a14622a9c7b90e72097452385bd14b2207c3c88611095a208426187e50d2e12d4586851b0c7225c44bb89390bf217c42a98979150208340c987e70a26105c28c45178f721ce412e8a59102e380c40e87a3148e16f425a866b0cd2194428b84ad06c635f423f855f0c62280c51a89de8a2f12dc4b5893d132e26646c48b1e86c30d842b585308843158c6ca43eb84ba2c3439c87b90cd218d421084f507d61d2487d8501934a291c4cf43eb961a108427a825d08d61ce425a87b90cd619a4328832d066e0fac4d289c5096e264478e8da10ac627ba1f5c25d0e721ee433586690ca2291c1f58ef5102e12b425b8596895b21ec4c5442184ba1ce43dc866b0cd219442568ef508422072256c4b5102612b44c886d90162269225bc0b10db112b625a8eab096d108625a846b0f463bd43548a1b102d09764d6825d0f7236346d68b0d0e72194431d8ef5103e20743f087d712da10844d4855b0a0226c4339868d095a2b4c1bd854d127d14066d68d8d1b7a09743dc87391dea26cc328896d161a10844d4884f10a2207c2de86970a3618ec28b8501132a185467545019b5a363412e87b91dea25b440f85bd0d2e146c280455b9dea207c2de86970a36157c2b189b10a2f3e6c4ca85018a0224fa210cef5103a1eac2de90851fb2157c2b1837b14a626c212ec25d1bba363467187b90b7a146c4c189951dea205c18a893e84bb1ee45868d8d0e7226b46ee89ab1b7a26cc2fa86391502083421086511dea20743eb89a9096609746d5442186020cb46f6425d961a36f44d589b319c6265439c8d8d0f72377477a88171c0620743eb86390bea2a04106865104ba1a44315893f065e0bea12ec7b90e72158c2af8d8d135a377477a88210986207c3a389ab0b7a1a5c586851b0c7218d42fa8a81041a26c42ad893f03a617c4197825d04b21f9c1a084190842145a6f6c3ed02ca3c4c77a4deb9c060bfa6eecdad12d9338e33486d9135619ac0588ce29b7f17fc36c4dbd8bfe33e26d2c67506fa17a46d24daf861e42526d6cb0d0cd218d419b8182928f251c8aa4dab8cea38aa2a6c5eb0a990c5634e8314948f19cc5234d9594ea3b8c40784b51d6218a478e4d83834a087a6becd9514e9251e4a3914a990f10f428c48cf81ce233a43dcd8313260c6e4c18da71b561ee42de887b0e7225a477a881d102e1f5c7018749065a24ec1098c8705f62604003862b1afa0c6c4c24dab8f721ce443d8da714b2205c2de86970a3618ec4b4898712762c7c109816509ca0f141ee87e90be226026d3c669132121ee83a8d83132508e67cd823910f641e22cbc59712d529de1b18a771e8e3d6a6d2c56320dd3686328863b1f3641e42af84ad1e39365676e8a769b2312d40034d8d8cd226da4efc9df12dd280e50189409b071afc58647398e722c3252cc5bd14b136060b98ff5042e092a6bdc0ed1fe933ae1c782391ea63eec09a8e7e8e7327744da8ceb0f721ce477a88171c0635ec0b29191129935ee3dc8ceb0b7a360477a881f13a21e446bd89c31be20fb44d18611131d35ee32887b919d6360477a881d0f46) (ReplayFast.packedGroup 6 0x158629185250c323b7a21acc61091a2e8220fc0a7083e158421a8ad117a510d602180bd0b4616a42918527166a00cc48080cf219e2f4c5e48bd1160a2af456c8d63179e10d45e6837722be2f1420e83e717b205343458a14957b148c7f34a77904a4372471c07f21b90dce2918527076e0dca20fc561083d1ec655e8af28acb1ec462e841d18a5158629180a70a4e20941ba448997461584244848b17391586627848f173d11360a88f9e883f238c02180bd014e18fc2d185a90c92148c2928bd716ee00d453b8437179e38ec06a841f179a38745e990cf17a243dc250814709122b045618bc90d762b142de865b1dea207c77185310ac215942264acf809a042c1f64a77960a2f4a50ac5230a4a2b5c56a85610aca3b22471c0a7104f04143e1d0dd00fe04823d8c41f08463132377c04b1f0114de124832a8a0f0ffc27842c58a4614941624395853a1fba16cc3ff170106465808e04814f311c624819117061bbc053839518be0b621cac64b0c7218fc324882685b3311428580c71795029e62486ef14ee31141ca8191170618fc324864b0c72029c265829118022d0c04a82d916c902560258094872b121c24481b118810b6662485250a4e0b6429b8abf072e108c62042d99892105416c87c30a0d06c629285270729029e53b8c450dde31240c88b830c7e19242918529171a13b458c8b9b190e12940b18b43008a2b3c0a0887b11c62bd450a87b1014e3a5c0f181b103962f8a53bc6ef03222e0c31f86490c9618e40ad8c5f052229dc7828bca94ef06445c18c5f14ee2ec258cc3ff09d529de0be84eb07fe2d0a377c63f0c92192c31c86ef104f0a4461186bb09d91bbe0cc8bcb1632310c6248191170600f40828c5f188a052c3778a770f5e1bec3878b99009a209c72a8b65010a40f25cccc45029604b45cd4b19988631240c88b830c7e192432586390a1a14245e58c4518be0a442d4859d208213b4275802302c610347568e0494ef310c1d486ef10f712e46c884bc8ddf31240c88b83090e2b3c8058b9a8323064460b86ef1806066461746ef8dde2d0c0c0819917951bbe0c88c1710f62c64377487ba1962ab461143ed8a52149c01d83ec8ddf292c5f94191833206445e5427783ea40520c8c277032206045a18c01188d09de5d8827702fe2d0a2d6c20701ea186c1404277a19606440778782832300d46758bf3008e33e413b8c0303ce06645e58143067e30f40c8825316ca3f6c2d6819910f516b613b8c0319d62fcc01a804719f2079c0cc8bcb0286310c19f8c3d0322094c5b28c4b1e76032c03d8077082a16b42648c448323310c62581910dde1bfc2d4859d04e2088453b8c2316863fdc5b28b991762433418384090d760ca253bc5230a5208841118e9b17c509de13b8a77179509de6be820701da308c11d82769afb06045a14cf99886038406a80db18062d945a18c9f184533ae0fe8e7283230e640c84c87873218fc32586450a4a18e4622839f217a321a0c8c5230a4a44540c84c4b8a4614942ff86010af6312a567c4870a4a149c245848f188a2b3c6204b1983a638e41748b1899c7192c31c8235057237a266fc399159a064264fc08d01650b6604385250a4e40f416c8c43082a108c2718c40990f0d546204c2f86822f2a592c0d101ba2d72586c5630ac227ca585c0e51645025601e85290a4e0254082802e960f060459b4aed95da2f32522ca45075a0eac62b4a45948a319a582c5230a4e436a576cbc10a962f6256cc2a921a527d64fa8c0895a7447c7024a5987822b32480ca59030205f45ba480183321b4c4808800959b082424248db8a4614a446d4901832624045e44ab985d63b5a557c5230a4a0622553cb4118460fa46154aa5966a2f0c1118bbe94f3072c153824a94ef057471c4a5f83fe078252ccd0716ed294e1e08484949707ec7394a3b80f601e4242437387fa0dca50dcc2f0d163052507c5250a5242ec7f04a0da1e22efa501cc4d18820fa45a249f596f611f460149df960a31b24e6c5230a4e457a4c5c6bb09b925ce8688bd8928f3b2c5e442358a4614a411a88db8402072a44fcbd914f22f0a207c40f06ed21ee5e58b4302fa2ec2413c10b1571206688c83bd08c520064ee87dd800e2bb23e5c3bd09911ee61de8ec68f43194c50647939a6a350c1118c888eeb171480f4739800e236a397c26104d6227a37ecd910d211ba66c88d6c8d933ffc6ae46bd8fba1aaa15ac2b51bf51aa633f846f0bd1154e1ee85528cd717f41e9843a8cd301a403684c88c6f17dc028804b07a63a7a317c6731bc918b62fc867d0ab9189e034806d0989188601f91268c2319cc52545e9809a014425545bf8cba28322d9c6fd0185166605a80bb0b9e0242176c05105d9165e2d785a1100116264e884f713f515b686086e920e515ae2ec8321042e3f0435e455b8302327a2a9c5fd0875145e27e89a2872b0ec41ca450182021a8c2d483e323710a46351829109c912de33b86c8895b077c59544938a3616f47388ef4892318b431086270c5e1622242c5250a461602222c4d509d5108610281ca883717cc29285c910321e9a20bc31d22aa0a347c78beb1e510fb6047802e82d70c740b543eb8d4644321e7cd91164a12bc5834393820200fc01e82ba86372b1c566425d8202106a0b5c101051a1dbc4a341018ca21ee439c810104ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3e5258a0f0a96113c20790bd036209cc02c805d00b6033405385610f062f445e08aed179a0d2c246838320ae1e2c0078c6e8ac3283c13980cd0f062e422a5c29101b2036c13980cd179e301c3c18a0e881f0a4420780db04e62f3c06c9093180d103e0668efd05220364067827316ae2f0c2b08273089e292c5768bd9179a012c5c883bd019a029c1ad863f0c92148c2928bd70956123c57e88e9141a39641008ce302b61ee2148c291168a09cc59a80cd0c7e19242078efd0949103e31f864b0c8a149431c882506a90a4659980a70c7e19241bd834b0a962cc407c8b4f091e12ac148840f165e108c471440f891e029c1a5805900ba03347918415081d0a4624780a7069618fc324864b0c720a4447189bd09ea26ea2a5c273166a055c066819e8a7f40cc87743778a7e1ff2139c27301ae2d0413980d706ee03445978a4b16722c0c2278b510ac22d142a580a70a46149411a8b370a5e278a139c37701be09cc5348c9f185509ce29483770a463f3c06880a7089e02345b88b590a5e209c4818b6b121226fc165827316bd26fe5b58b670c7e19242918b55094e12344df490981a20234481882716ce029c1bb844f16e214a42918fcf16b214bc0668b5b0a96242410389df8c3609fa484cb6b16e2148c2928b5f0d162ca2481c0d1011a209c5b380a706ee113c5b885290a463f3c5ac852f0076033429283bd13be240c5ad854b12121f7a4efc3bd13be029c068808d104e2d9c1a58377089e2dc429485231f9e2d6401d80cd009a055404181fb16b6152c50a877f150e0f9c8624a158342016c63749df811a209c2d185a90875240e02787de91c7016402e840e904f0ddc068808d07622db430d902c8fbf39645074561885a138e292852709c5023604680cd0189113e1df8560881f103c095441f86960dfa0eac1d50251103e38a878706fd0dde06e80df164a2a94603808d04ea30321b9c1e303ea07dc0f8840f17f50abe1d08e96814f029c86780a70a46149c8af80a706e6148c2938aff083e0ddc1578a1503e21f7c0f181f5081e43e411a8b0716f1103e2d585230b3a14a45ee8a7915390dde15787df014e0dcc20f85230a4e2bfc0ac9001104e43240f88b3702fa2e9a157c7df014e0dcc5828a45083e148c293840f18ae0ddc57f8159169240045db82af171a2e7a1bbc40f014e0dcc291852717120ddc20289031691103e20780a70a46149c2278377014e0dcc582841f0a1e10140c08b46889f107c207850f0fbe029c1b98b050a46149c8738aff02b2277c0be8b46881f029c291852715aa029c1b98b05083e2a341b980a7160a29143ef8a1511c62ab4541841f02960ba45608ac3081e2af4032879d02fa113c5c28beb1765113e5828ac502b243744ef900100f6020422785ff0c0209fc5d44ac5882a2e1c5ba844f083a18045a98ea916f52af6541841f02960ba420780650f3a2af2561cad1014d2b061b980a7160a29143ef88e31506107c0a585230a4e00d4032879d12062bfc55ec0a7160a2d1c5a2911b169d2ab6541841f02960ba40538b050a46149c86e837700fe1014581840f00ca1e742248b4702fa06044ef440f806a00dc019840f16612a0e54182cb21d52a360668a69160602348a64a15942a209e4138b50942b029c56883728fbf029c1b985230a4e1f7c50a8aff16a1285605383730fbe107c58285230a4e0ddc2028b49168e2cf4345850f13b91f7e3ef8827883e029c0c0817d171e209c5de47df883e029c3ef818102fa2df44138baa8fbf1f7c20f80a7120628545c490dd00fe40040be8bb6942b1a2c4ee49df970e40045da49038302107a3efc41f014e0dcc58287df0302439a471cabd014d1f7e20f80a706e62c1486e807f200205f45464373814e240c1b947c384161d02207cb3721922cf21b9c0a70a46149c2ce83730b52103a1b9c0a70f86148c7f387df06e6107c4718bb902f62e2a471c6490c7e2b3c253843521c631642d1859d18662ab430e89df15f11f0e4718f0d0f860aa461947c395821f7c05383730b46192c291859d0a5218e450a861d1f9e1f0c15b4a15814e0dcc3ef8c5918da30cc50a823b04f11f0e05980230f852b0678688e391c6029a552c0dd01ae2cea544c14b027a2e7a541c049008e2fd221ac43518a129de0a48c18831b078c739818c94d3037c5414a2b95d2158c5734a29800e29a250acc1b13be27ca4e6c61b0db1227e35d86d8835f14940d78a15161a15a4544441f814e29dc20f47df939a029a392c0ff1445107e20f80a70a46149c5ab915f12062f645608bbf03e200dc0258041179e0eac44f90cf17a21f7c5e18ac301c228a43928e191722040c72a808d154a0b2c5e083951fa128a604a8ba50df22f4c291852715fe0ddc59a83e701123e2a3efcbcf0fbe036c59a808d01ce03123efcac11496227c5e0804717b22f3c1d58bbf03e200dc3ef86ed0e662f045ec81f10a463f9c5768a2c8fbf433c5e881410fbd227e5bb8ac5166a227c6638d06913f2b145ec8ac10b4616ac291859d0a4a227c30e8aa5049228a45868a2a95ab0f9c1bb4ac5a25a10145e94ac3978a2f643458ac295832f645608bc51206433c5e8868b158608d45e44ac38b46167444f861d13e52b0654e82a717912a2e1058e2c942b149454581ae858b0b144ee490180ce067a381c41509fa266a30cc7330e05) (q (ReplayFast.packedGroup 6 0xb8c19682830c9a137426f85af02ca092417e875f0fae0e4444e889b044e228a1c8c0bf07221ce411388b3239a242a113c655044e17046d58d9511ad0e4648688b70ada2222168c6bb00e201d426485030ac20cd4368806f007601041688463081618ca168c06f00e60cd4368827f0d761ae4281803b002e00fc03a85fd018a0c9412485af0b2e19e200ec503066a02fc038806f0076005c00e803f00e601d42fc86d10d721aec35a827f1e8213242b082d10722031434c83250492165c2078867066a1b441f5469980de01d420883dd0cf3119421b42d180e201d42648561066a01cc05f86d10b0a46047a085f900de00ec020838f08c6102c31987d305a20c02319c3350da2219c31983eb830e22bc46f83eb1f2518ce0c388948b8336ac465440f817e227444d88a3111e224444b88991126146c32a8285081d140e039807105ee0cd400d807308bf1a04149833705be1d240f04441807a00ec667440f8cea18ca19ac335017a241c0c9807100de067c453888d1a9e09841e3cd3d0d76350a19ac0bd066a22ec19180a8866b02f414e8907032601c4037819f00e6245c17b830585d60a466a386bb1a9909d6080905a844f15a42b1891083a70f347238ea0817b220405f80bd107a089c33889bd105a20a4418873d0eba1b9c199827512160a440e988c5137e084c1828886852309d4113806f00e602f413f8881107a00fc72e888708f60a4445a4275844e01bc03980bd04fe220405f883d121200fc53f8275081e3974442847b052222ca13ac83d044e29fc1998671137a20c437388290eba20b439e8881017e02f48e688b3137e1cc4442422780e602f403a8881017e1614037827f107a00f44f9890d066609a411389130a4a09d427485e10cf223c47cd88d50a0623e420881b111c2234422f88b70236110466d4275910202fc486806f00e602f413f883d007e20b439e8275118e39744449073116e0a4618f80a884eb02f44f9883d110220b441886e710521d7439e8333218222dc4df87311111089e2da83330bde3a9c7298e7c83a719c405e883d118a22d414286c2817b02f441e890903a609d4338822711720a444054227907a0ccc05e82750ce213a441886e710521d740e982211a9e0984484803d007602fc11388b301520c7c2078347066a1fe40bd8c74844f20f419980bd04ea19c4274882d0b82083c13088310dce1cf41108d4f007a0d1c113919f007a0cd60c08a6484eb074c41e80bd0666083c484827509d220b441488310e7a1d743738915017e243445b80a9063e231c182ce930ff109d648489150cee172c05f869f03a620f419980bd041e08842f780170036243448988b70b8214942f980a9063e231c10f913d1fbd074e05e82211a9e20f41308333041e17bc4848699007e11ec0e98677122a1a7c05f85cb121a244c2e0856d036a14942f98275118e35d46bb83c5060a16c20e9c83d017a11ec48484e9105a1cf48398915017e243205ec83d12121cdc44585cb015202f40e991751c0e097c10b88c7115219c419982eb1d8a13a20e9c737107a02a443a88890ce213a441587d71bc2364443c40bd8e6e20f405480bd10ea222414286710d8502f6484883d0e6e222c2e58e070b4e45d412f803b007e45e419a80a9017e17bc02081d3116622dc33884e9105a1d1c7eb80bd0c3610344558a11078e10dc45641d384be20f419a85ef050a3b5c86082eb0d861d8433786770e8e244c72681d30c2e3522445c88b122a45d42e7825f1c0e02a410b88b91572232239bc73711032424435473780e201bc03a89f511020c8435d819f0992158439b88b1115e064c3ef473780e201bc0cf883d007a0a14361867113ba1cdc470456180e601c417b803d0082231c4548561117d2206444883d066627d443a867105d613a441886e7110127d641e85ef06460c7c777887704263f8c145839305d222061a28193110126fe0378073064609fc8ba49099212213a481c5c9120526f6274883c921320f41998f97102e3764565867110cd240e01f8041149923a644580bf11091cde08d873691c717242a244118bae00ec02083d709ce1042461c8b30ad222d2148c2e90521209e0228f26904b06d454b47e9896619d434847df807a01043b747b999aa46b4686476f9ac2463c66a473783263352377cc7719a205f4665456185d6444a2a5c4f91b85141619480a8881f230c05f88c887d70ba417588af05230a2c1c942758a361fa439b8f02837b3ce434a41b18d0e040414583ea817f199c52840a982020a2c3b740a190a61414426408d82021d047b282810b9215e405040138a5e004c543405d80f201f48748e0480b33f0c080911c80a701f40408f0d024204040de401589e22c74276400f801e09cc0cc8b90801f0664007827300ba09cc0548ba501fe02341398ba5001e00ec06685230a5201645ab80d301162f0c7e7844f177e292c00a805103620ec43ef90bc802b029c1398bcd06962f64029805b00722f0457681a1002a1b743c6872d206a02fc0eb40a984e6003c13a80a9179d09d613980cd01aa3cec5ab40a998022f4a046c273001e008c13a8bd280bb2f3c06a808d16ad016601d85290a4e1bba007c29101b2103c2a590bd0362003c6028b9501b2302424682731786033459180d9019e2d7406680a706b62dec4fa817f01522ea488184151e45) (ReplayFast.packedGroup 6 0x20bc25b882f09ee1b1431486c70b22133474387c70bde17743e787710d7e064c5598515068a0d1c0a683a9087a038412f81f30f4e29f42af882f0bc23e9c3ed8a431142229452b8a751d9112de7d384b713d9179e2f7894a896f179c25b46918036096a2bbccf71fb61d3212dc9dd000e26b200dc4f504b615dc2fc874909520cb4348893d12d61cbc00d89a48e5f24f436889a104d226540c9887e8d231d2419685f909521494279818f128225bc34889c50da2270c4e091cd04d2256c13a846702d2064c8c38c828d2313cc2fc8525031e2504254801b12dd15de12d84f5133e17f4254894912ee15dc36889ef003705a400d460b89021a442fdc11705d20ae22bbc5fd095225dc430894910be27ac12c89ef12ee132c0b9819902d215760c9841994b6343212cc32f04b1096e12d84f713e10e3e25a8a3884b70e3c12d401ba322391400d88230c461ab21c7c4f71002063c1a1c4f3138d07760ee8577119908e61a38ee71005063e34285fb0aba39ec1c78f9b03be07fc11c86470cb60f7c7a9843b077e03a404b80990c16174c0c7425b89ea13dc4d342598922084c34b85b70bca09a4357881f102e208c3a387e50fce380c373825b04b2472c7319191068e0d0c06a841903d639a2393c69b151d140671a912a802f005c28042ed802e0bb215ac01705691c2e00b910a8e13005c6d74707802e2892381c0171cc91c0600b87528d87005c8e0428f802e0a3a360c0170e151a9e00b87b48d33005c3aa468f802e42522c6c0170b1919ee00b904c8cf3005c7c3466d802e1fea32dc0171e1118ce00b8a708bdb005c78345c1802e397a2cbc0171da9162e00b8dd08b0b005c73343d5802e0f520cdc017033515fe00b8e12805f005c0174083802e020a1f2c24b0432085c0b74379860e0c9a04ec09d07c907c635085ec83c317e40f041c5802e0ef475c4129827e04a20e1c08107fa443c0e1837880a7014c03e808102423c3401581c506e906de01b81b680e707b4039401383e2004a249c6970925061601b81848adb197c4c445618cba2c9a1ecc65b07b1030e04d80c28a77191c01e45318d7e1c0a1b0c65706c1141632b8f7c8a0713ec36044d381d2403220fc39b083d0d662388358895b033c558449d82023da2220c1010e110ade08082b6857b040415e42b982020ae2208c1010cd906de14281b6881f040461343eb83da29821ecc69710f90e4e2d28928872317dc383437f8cae15fa1b2c65f14610b862cf82e086ab19643a84353a346464a001c14100050d26080906c866b040482a42fd802e0f041048ed485bf0ac433d42d185760afe2ab83548577040415f42a3846e3412138c3210939089e17382df021e42d20dec6651f7d06ce1f48d60833f052c0a48690833b01a4480413780a2012c6b58cc1083a359a061c01704361c9a05fc101057502f605e8d9113ba12bc4e140bd935a26a425989b481531054381899b09ea275203ac017159101ce1118f8b001606e2006c7010f0e030c006837e80e3080c32782a507b214ec2c291150be612b2037c03301b61bb202cc1a117e2158c0ec404180f601e42c1403f8ca6197c73b403d82b6016201dc4470fe213cc74387c7141100760a0812a80371d8c7228e6d1046134c2c586ae8033005c0268eda802f20f400c80171085006600d801900823d94197885d00360a2c1c982e900ea3bd441186e700760d1200cc017003600742824017817a21bc00c8681002d006600d8101007a00fc6fe831d107a098441b4017803601bc0388101007a00fc6fe8195063a353c00c801700762f0c220870902e2135c6a1403b83262162018ccb904ae34e200dc01b003a1b6200dc841017a21bc01f80410076238c039807105ee01d401880a900360784451890d0b7a02fc463832f1efd02fe34083371dc902a645185f51206243477a88171c06430425488c6807701cc03882f700ea00c4451803b007e157c054890d0e763bd444488170b9e380c86088c7042e185c12440a99146197c00d803f008201cc2e489030a8e078431a863d05be0cb419b8a31118d00c632f85ff05d602a42de8ef5103e20744118ee30e9e1f5c37380bf0abe1a3c53990af0a621a54315867503660e94151814708fa185c30a8137068a0d24038806f0062005c062819d1976352c021825504e104de0a38181007600c46488c9901ba143c41986f0817f0bac054807100de00f401d819d1a6202fc64e818119c902fe175803d0076010405f8ce10302325a05fc2eb007a00ec01f852f19ae060464540a9807e010405488e310b902a632f82eb0abe213c6c881bd1f2d01d6435801d803a0cd405f86a700e201bc01d803f00e601d436880a90b0a09fc17b8245026e2224474887310ea221c17582690ad235fa09bc0bf066a1b4400e80a9007e01bc039827f0e5e04dc4868365116d04de00e8073066a01d405f86d10b0a01bc13f80a90e5e363c03882f72292230a00ec07100de01d400e8323033e04dc35d84c9044e353c01e81930fbe225443c832f04c22bec0b2912e844f1ce4482413780e201bc00e819f0646353c18f803b0032005c44888c110ee064c1308441190205dc05584111179007600e8503066a01c403a86b90d7613242b082d1026e0d4c83d4137866a01cc03882f700360784208806f0da209fc34080bf0076006401f813705ba))) (q (q (ReplayFast.packedGroup 6 0x34a40be8cac91630d0c35d86ee915f139c85648ad953e05a4587440d814e0d6c20648ab915612d42578a6e9157299c2598a6a90b7216c6aa48a9876e3d4244fcf451c4a2fa23d8c3ff0f62410a435cd5110d6351a42dcda9067a367a05cc6a307ba216c05c441f9a1a35b4680889f1aca358407f841f20660072453cd9d1b32142c6a148a5996232bc2858c8883ab07544e744298c6a10a2451c1012011150e2e28542914316c40488d82913f34046b2848d1ad91ea614287a886c725b44ba836312d10f3e1e78ae3096612bc577489d9b6a355c2858db8912f227444b850b0a1a371244ecd6d1ae214246b4445788b2115c041489b842a00ba44bcdc90a1e372a448c6a31d1d221e0df825c8c2718343094831934e380449a40b98b9e3a02049cff701722e04049843690332f540be8b4c89d30ccc77984e88f730d4c3dc8d4c8f93058475146138c2616c23dcc3530f7246c23dbc7b71a86036464447b781ba035c64a477182b6281a34ac0a7074e0e6c62a4601939e13d44d045f986620ccc49c45838b9a302a2a7c32f1469151e2358ebb1d41150e2de892a8a6300943e4407d80fa17fc7d590ff09910dde1ce837687eb0e743b8436d93ba001c554434b86960e6c1c1430389ea1eda03ec07d0bfe227a120c0ff21dd05de1e98af080fb01f429285ff0a4615ec4188c6c80fb01f42ff846f0dae22441f783030a8501f62ca8177078217fc2a7836d00fa01a42c185f90d4219fc01e9119033217fc44886d90d7209041a19051147e225a120c0911ff6221c70783f50a8d05de34a85950d4219fc01e9119033217fc44886d90c0205dc12040a98152266c29889a68d2b0ef42ff84c9223220640ad85e107a606642ff86d711221b6435085fd0cfe44dc2eb88870d2a0d0a44bc65b112d089e3268226913316dc301488d83ca28b2209c13b082518ce075888c86e30edc1b8453b83ca371a17fc5f705fd0f6e320853a86b30f6c1ac41978c62065a186c30d0c6501660f58058811b082404646bd8cbe1af244bc30902e5221e0488886912b19fc36b48938b52168c21b48918d6a1b62184c6a50611223e8dd8c8882ef1a7c156808f07120c840bb4887910e3812442c26904d627fa437cced1aae05ec68f48439a5a33ec0bd8d70905b32c4696817d1ae106ce0d98c888c0321bc4218601105a33d40c08cac84830904442488da1e64102445c88b1ae1210e4218d72911735942118cbe91131a9c15e48878bb608cc2d8459b8b362862004c0d3001122166948cf502f635a2440c317065121fe69e8fb919b113061de84c090fb429c649487984d6248a004c13f001121de324801490eb355c651817d1a3d21ce254832890df350c64a818119b910262ce85a9081121ae19d8d3c848344bc300824090cf0c1c194486185160ae242ec6a1222d216e10a819a90b343845e4484f8d4e0ae2421ccb3030233f2420c07b00ee13123dcc33f1b450d0e1a187b8905b20b46b443439df633340be8c7884ab08241a1425184a2095465b483d8326216a41bc59d0b56093239fc4a9064d1a5615683070e7d1a4e674817b1a3509066b98d2f02f633f2117c22f0481187e349861f0d2920ce14580be8ff309ac3fc424384d609a44fe412f848604ba415c2690471202e4058cd0834f42ac0d3882a906320c44f2856713c520c62b48d20905b350c3008d7286071a8436583030c9d20ae294864e90531c8c0dd4811809e07ec041480b9a8e0a7c69948038a1a143c6cd434380960d0a067c803019e036c06a8c70819f32140678cbc9007035c06f80d118e520061008207017d02de1db80b68ff709ac1348a00816f03bc05b47f984d228122eec1010bba38442c14751827e1d423efc5830c5a020a3edc051075e020a398c2230e611f4e0f686f0816f447c05b47cf8a5216743258e15017d0abe02482ae8f6b173440847b18d3e1a8c0cc87b109da2f523d8c6a30d3e1ec4351869f09da143462d47b189da31aa382c4870e0910362ce85a908191c1620e82b30e0a107a1c2c48d201e40cc1c246c385261b0a3cdc683094d1bbe63e86ee8013094c00447858326257a392c0ff07521c9425bcd91096d031601180c48ee310741598705070114fe02883b5151514f62028ff4800b123429f800487770e8c3cd844880eb03a4025816100e90d3e0d18551009e0eec29e8e2904560f541a74763a092422a3b0c1011ebd0e3e32b838e84730cbc11c4755895e2ad427d8df68ea73574678817b1a451d460a2814919911d260b489788e8f3ddc4bf434381ce020a114c3430452278239dc04d009e0b7239cc04f03fe020a114c2291391156e2ad8d508e6f329467781811ab11cc6297892a86871cc41a189d48e6313ec27b89ba8e5f430c27e84fb132d0c6e563831a8a6314c427b899886371ec418d8b108e27108415b46ff89b205c22adc55b19cd1bf623781f085f70a1417d401787c2005a363c25d020201f4101911d057119de08281708c13195c37e446188c23c3a2f7c5b9088e18222f3c3631e3629ea2f0c07f1ed51776102820b017d16462e1905f0fe112f62ba843886e30ff41b8410d8122043225bc141097a3b6400e41d5896e13dc7a540c18ce219dc4f6400b85160ada004c1e70e261bfc06080090016075225bc4f7105e1b1c27b882f0bc212dc2f344cd876210b43c244b789ee) (ReplayFast.packedGroup 6 0x542948525031a43dc4ee86bb2176266c00382350b521924293823b09da13940828095141e00bc067900b010a121c0214015955e003e0cc800f0d76058c00a82d901b202b200ac18d01b2168c2ce861d21ee0b1400a8c3a831b001431f864904fa32d41d98b8d0955036600283c3000a003c0c8801521ae1494291857b01b218fc36881630a52108451d80a70072168c2d4864921ee2774003818d07da056429f8a8300261284218831b2016303c62e8c6517ce24a424487d2831b206c4a340158d76003a009c0050b5219243cb400f8332003c00a8013015b001440685ab0b3a092c3984015800a003c29185370da600541588be4802b168c007859d0b5609244394013801e435c4cc400f800a192485c8014800b06640079101000a004c00786bb015a18fc2d185ed10ce1b3c36940ad814e0d6c31f85a30b5219242928a59089e2b3487b840d076a27740038ae906da12842188a0315b60df455d4013800a058c4e681631332003e00281a7001e341442c400f800a148c2948fcf034e192c15e81630a0e2abc36c80ad150a063429285ab102a029c1ad8cdf044200e442c8c151af62b3c3c2875107ce003c48b8bd9177e004c37540ad8f9202b20d3c00501da148c2948fcf0c9608ec35d832b22ba02fa056d0f704b500162d5859d000a02b40d3824b039e1cc20d3c005015a069c0e781630b4616740e041a7800a069c32580ad05722a142d5859d048e168c16c861d035e30ea0d3c0ad000a168c2ce81a7039e058c0e0c5071125069e056864b057a216404786f0815b1aec31f86490da6060c0568867002902b639f8005040a069c11081c10aca1aec2ce85a30db2187428384f107ce160c22c84571e46138c09c86951312036405380390a4614944b9837312261bac0c986f7166a02b45ab45658d7621da102c6bb0b3a168c00286d90c3a141c2d582490c7e1924369832903060c1c00a40058aca435c002840d0c8a13c2002d0d70c92148c29285290c72108410281630b020f0400246398aca28ec2d5912310b1159635d90d7133218e429185290ac918e635d90d70c9618e405f873e8c73029c1ad86490a46149431c8f2b222a00161da800500291cfe35d86d30b461cfa2d6c1630b591f3e35d89cc8bdb029c1ad85ab0c960cac44088010bda1f3a0c8c1630a46149416783ed02b2445403d81909127187436c43c3878232d20e7c64b0a4614a41e181ce8e631cc45ff464582c619144a34797a0021392322c64b0a4614a421082bd103517b6103863f0c92192c3228639058e3f242f643c3931a0ae21cbc0a706b62f246158b41154e2d8c3cb8c3685cf03b429185290a4a0624324863f094a029c1ad85ab0c96149c10388fd078639241cb881511260b9c116912c901b43244a346f18b562a742c3880c8087252c4af89a90de2029c291804316d62d7c4878b588de3257c05380390dbe1bc437d89489353029c01c8c6716e2010c378499f840e3f1a29bc2a90a6d266e4cd81f703d62fb24cdcc1d03d22fe24ccc0a706b616a42ce8af6856f0adc3f78a0e854f07a40f38bfa834f029c1ad863f0c921914291863904060a9c0d34731814e148c5a08be10e6230ea06cc2731786036459a45378b56167454e8536931b029c1ad859d0a52080c70a4929951224a24a5c94b14ee2f424c4c04900862d9a4afc0a707460e9462b471387a205ca2b2c23f08410fb632585230a52058c35d8712800b192431f8acf094a43dc053835b0b4616a42918adf086212247f28af511ca2b6c55f835f07da159407b8b6916de2d9c5aa800516d5141e283816305b1252e0a6814b1789004e391872b002525266328c57207a2daa494cbd102822e4248bc047008a2e4a48ac16301752286036806708c904be09788a0922727740038a2a9223008403481208b3303bc1ff8598890b01b40358484921b06c4275490b82fa323a3d0c6710f411c1e012801f0046086438348cd9faa2332483c3b1120d24266958901920235b2483c3ff21892016402897a920b01f413e42e38d0e0b8a122c245131a092a402c16913a101fe3f78c3f1f863c3403f88049207085c7aa482783d204fc413490182fa32ba47cc16122ad23c62ab8a5e919b172c34f88cc859f3c340928077059d2336306810d81de0432402c46f094612943418804918336c446688c091071a9444147f98ff227ca336c4a300a219b2474c6350c76129246ed161187e21d246ccd5d02fa329a468c9dd000e236446e88d0892b126424a48cb81d2232a471c5091a81237e6aa88df1a39232e21688ca831f14940c748e19aa234640bd8ce68d271a4c6a947d387521f4a46fc17d1941138e271840c91af085432d48d594522772468c3a90de104c678681251f8604c2466c50b0a12354a121c2431415232e1d8846291932314463c43d112e1aec6ac85091aa923166b486bb1aa5230e13e8d5489d30bac33884e886a319c4175828506620d44810473b80d601a417b873a91730ccc45c8ddb159523066d9850f1ab115363f0854c917f350c68a817d192922f61308a16917717dc7fb8cf701251c9e28e85eb0e4d0896130820f044922e61998e9c8f131e248d048b7952a472a34ec6530d19199634e82850cca37ca3d4c55f0a990c56701832f236e0c52234c4690f51137e00a84de916b194c8418fb08f5319943d448b39ad2)) (q (ReplayFast.packedGroup 6 0x143469f401f80da012c0288069009e007c08e84330042131c0ce825b032603042b3884c8043008408e88528043012c028801f086621340258051003e10cc08e806900ce01ac03688710142007c028804b10d219a41b584b110a1007e027806700da118c00f843d00d20144025804d00d6219477c825b0aa621c4334885109461d54429401f80d2019c0ca801f009e019c03684631142013c028804b0cd61b5200fc0b300d2008400f812104c5007e027886500ce007c03583f31c0a0a0441d826b117d02ce02780690042007c091813710ca098c1a180b3225e09a441f42638d7604de377886f07fe431a060c051009a359c6818d6f026e234a027c59d04c6013c034806700d601b4438883f018216fc42842638cd2125431685ff00a2012c429825b10c621a4259854b109a154c2d1858110ad092625984f91add013e436826304920084027801f02de019c0348195108a215c41e816914b5098e1248021009e007c0b7806700d206544228857107a05a468642498042013c00f816f00ce01a40ca82491c6e01a4036825b098e16ac44b411d80d20144026806d0239092600f806709ce02d4010804f02de01a40ca89111161047626484a2813b17d40cb404f8b96013c3b0828d013a431c3a285b8813b1174027831f00ce01a40ca81010b961d8434f802104921c6c08e8335042e098c15991550c1e02741154249863e019c03481950042007c0b881210ddd04761468761063e040434f80210e36244419a811d093a135c164824888bb013c18f806700d206540808051009601b47198f7919863be438d825b09921174460404f8e7601a4010812300ce0654027804d00d601b417b829305c6177c18385ad098a1834460825a8bbf019c0348195116216e6034806700d601b456989030b630c8418c45ad8b961a7c033801f1df20c3c18382b7032e02d426c88dc8b57019c03688af233211722d4c20f0e4d168e4328637108d159e034806700d601b43ef84f909ea16a42d1856711e61aa447d45a391da1aa447b45678886159c2d145a98c5a23ac35488f48b4701440258dc1084633122cec051009e17cc59545998bc6181a2c7c8bd1491160625984f30fe21eec74387ab0f8e2adc7ec450d8a1a238a2bdd1771ec9159608086a70321158e2ed81970432235a2a0c5b9088e22dc86044098bea0ada05cc5cf0d46102405c453f85760642252cd5b1d7e36ea173cb8d05ce129229bc3b1205514d60c9825a8a530f841b94527863e0a642ec914b22aa3be40d74525875240fa291c2ab2149141e245812c8a0304f47e544e38916142439244b982a2411a253c3bf0e710abe0fb82ae89433ff40168d8485df173c204419f833e0bbc1a24495809a3c02244c4670409121629a8d3c89070a2c12e44598c3212b21fdc6bb0da5094610c889a8063094401843f187f60fc40cb400d81aa107400644578426170c2a0444f88ce46aa220c7fb143907266499051039110d608d8cd0886301e41008d80813b1364649809c81b345cc06c442181d23c8a002c0051219103600288cc8813001438343ed800a1662086c00502190f86002888287b7001424a40b9800a02e21e1c0050f610e5e0028886872300143094385800a22421bec005114504be002812e86e700142c7436d800a23fa1aec00509050d3e002885c845f00141174349800a1d8a18dc0050df90c36002834e8613001436342e7800a1402115c005045501c6002807083e300140f842e5800a0f6a0d8c005036100f6002803c856b001415a425d800a0972064c005019105e6002817885a7001455542d1800a39e2162c00523350b060028a3e856f001454042b3800a1b92156c0051ca10a9e002877c854b00141c84275800a1102048c005012109ce00282ac8497001488e4249800a0a9211ac0050581089e0028df8840f00141a44205800a09d20e7c0052085070600282e4835f00141864099800a02620d3c0051c69065e00285b083230014327418d86f61ea20b1c1350cd9047654d86ee81b3009c01683e10335033e3c486730bbe1da2056c00505a5029e00286b0812b001426b830880871d3444f40158c82089a009c62b032d00461da82d0801f0e7c1c240078cc2179a002c199000a001c7b78a5318da14942918913000a4352003c0050a4a148c003891317a631842858c68800f003c00280a706b6001c86b8408800f435c00290e506da257c2928523014e149c5e98c6118b209cc0a583e9169600440038e43076a3a542438acd222a2fdc15388d0802328ec48a4007800a029c4ee800717a631840a58c5107d22d2c31f864900222b6c25c84a70f5e2b3c37186fb1772047415984151fca2db2008c9dd000e001457580a70a462b9c1ae8bd318c2052c628801107d22d2c32a8435159e395c77f8ae4801f31b4002c00f000a019c3c18ed2801f00142428051009e013431f86490a4614942f48627091223cc47288e711d6158c56e8aec800b003c0028b730086003c002864b002a058c46d80130b5a0ada009c00f002a058c46d8043000a192c15b800f002a058c002815900262a6420684ea802b003c4e68043002a0634007800521ee277404a8a1b18750256053835b19be18fc2d182070da61b3c163809522ba3f240768396812b432417388368087003c0028b73001e1f3c2d186bb0da621cc0078005133e) (ReplayFast.packedGroup 6 0xaec3f78bdf16fe0a7c45588d480e30b6c16a8b2d0c76043c038805f184a0ed415f407185b62cb40388c2901be0d245e3407183fe0efc3608bc701ae0344293405f80c230b41cf804900220b2c6098055165a148428d805f18420c340058bdf0fde00dc5bf86eb053e20a202fc061185a0e7c02480550a3e147428d803917b601943ab878d0ece0e0c1b484b108fa0bc41ca8b7e802307fc1658c1305b60b540308c2d165a016c02f81ef03e6043c5ef8bfd03460c342a88c2101f600440598c2503f2072c0a7807100f615e413d40fb80c230b40998c35035e30a4284825a816708ac170847880e3147c28d81af04aa019c6148b6101e203b420e8bc7167e143c1f483ba80c30554030807117de0b2c609805f03ee125c8a78c3880e3018459681e903ca07ac0598c1317be30e4343849709360b0c1e08070816707a40f58c1322a230e2030cb8d16fe00d40aa80550a4214740308bef008e076437a80b3178e044407d8b6101a21b7c1cc84c481f70444290851d00c22fbc0ec872d008e2e345bf80350a3e44245d680fb0dba04ee04484308223148428e806117de076439a878d165a147c2438687026a125c24d837d186a30940888387185210542118b611fca108485040b38a4214740308bef03b21cd43c6851f0166121c24d8c35184a04441c38c29082a108c7888b608167148428e806117de07643968047171a2dfc01a851f089a2eb407d856880c30b2c16b8c13183e01845e380b3089a2eb40aa851f0a3a0cec5fe80f103f60bb40e284b9184a30a41fa8b60816701845e382d7183e0b2c6098b8d16fe00d402a851f0a3a121c24d8c25009202cc610839b07061b8c36f80cd1df902ce1dc80b3023f0cec5fe40b383f602ca030c2d7183e0b2c19e8c1280bf2cb40f481f703de2fbc61c8bdf05aa0b6c29f405783ce07ac5fe82fd18710156290851d00be01545e38143029204f45bf8c13172e0b2c3f78bef1fde148428d805680ab017c290851d0a3601546168147028205345bf8b9718260b2c5f781d90e5a1c8c3f78057853a0aac1fd405580ae015402f85210a3e14740308b97027604fc5bf8c13059a2fbc0ec872d0e46047c5d680ff0ad31b74297c08b0112149e5b084319fb62cfa08fc5210a36047c3ea8430859b01845cb813f182604ec5bf8b2d0599113e5f782cd859a00f2218c29d07f706ec5ef406180ae015402f85210a3e14741fd8b6100c203dc0858103175a2dfc04581450dba304c39682cb027307645f7406180c2017c09c8b2d0a42147c28e908b200638c42438497184a0df41c1878b0e66076421843fb80c2017c09c8b2d0a3e147407280c52116400c7188487092e30941be83830f161ccc1fd843197de0b2c60987ef028a2dfa1fdc5210a3a07621e8c46f0cfe1a841be42d188ee00ba156c5fd05a105ae19185d90a4e1614156816a86ab0bac3a5879f100e1f6423f852f0c3d074e28d8ef7104a15b434486f2839b1a6c0e9403b839a00ec4d681990326081e6b883fb1ab107360e689ab09ee26b20e6c9b9007700ec36889b2807700ec19083d10b29072610b8ae1053210c40e6403b8076081c1f389da807700ec4d781c907ce081a107cd710d7635620e4c5d10cce17fc13c887909d6072455188bf1e5e450a01dc9ad0bfe1b5c4d5892304d600ec2f2820f040e16d428d869b07921fcc513403b84d6290c2b48355145e040418f828d040e0f2401d85ef14821fd433f81f1032a39ac227459d89ee096a1b6cdf11bea1acc35b836c84c7194c83f8f4e82db05b41314597866225ea2c6c3391a15162e0c782288b0308548ac43df84320f7c0cb4567826e121214ac215052a469c12345339b22184400d8812890b1a1c1be42078ace17fc10389b9090a1ef443c8279135a06643a184cb920a1aec4534485936a25644b691cd127d081e1038982890706644534207890a0fcc27385ff0dae149c19181010d3e132c2c58483038e42747ac820704a1120e4d6819313561a7c2c08483065e42cc8ca448395262a442da86550ad2398c3fb87810a6606b42414581935a064c2c089aa8b170fcc27385ff0dae149c4d68193135609a42c0c581146d132e2ff86810dad12162ff84cb063e121436b45858b4e1b34719448590f226b40c981990909132e4b681010bfe175c34f89ad0dae064c26589ab149e0f5c273871b04fa42b426e8477033214a446485fd202621e445344cb899616060b4819902e610622b3c5ff0d7e1b5a2b2c269127d149e08085268ac7169c2d080e90131154e10b832120b1152e13e88968a1b1e94407838e8297052c7d1401f803e1592264c01f0ac502e600f80b884a3007c12840d9803e0362263c01f109d127600f8888892b007c3e140c3803e030a0e2c01f0389117600f903a85fb007c17e4433803e2a2a046c01f0119005e00f8016856b007c15a43d5803e1c2a0b5c01f02d50f0e00f870886d7007c38142e1803e0b8219ac01f0e010b2600f86c2851f007c1474281803e1a9a131c01f0d31070600f868e835f007c2c6419d803e19ea0cdc01f0e81065600f8678826f007c32d411d803e06ba060c01f0b8102ce00f85968143007c2c54083803e1612036c01f07a901ae00f819a80d3007c716402f803e00ba033c01f0105014600f8709056d013e1e181c1112d01364018d928097200c6cb40219a8a)))) (q (q (ReplayFast.packedGroup 6 0x2e5c28e9001175a03fc00c800f18490066807903300dd003e0078047001230b40388b7f1862031c5e39001175a241c0be8b3e801f011c0048c2d00e22dfc28f851b074a0d9c1f380c7178e00445cb9001175a03fc28e8415001e30942668b61186a122c5094009808230a41de80090aaa2f1a004c00916fe010400c8c288083147c28d804707460d9c1f48b3f0082405c5e340418a3e146c02383a306ce0fa459f800916fe0f9c88c8ff502f62eb2004c047165a147c28d815b001230e41d3836707ce1f2c61483e9167e048401e8023016a1a1c420400982b600243e58c2880130104612851b0a3e011c004836707ce056c1f48b3f20022eb48968b610e0a453a020c15b165a401401e40098782056c290851b00c60e8c1cd8c29184a06bc5fe8009178e0184079872d00ce18843918bdf037606e414e82210446017459f400982b606bc5fe800916c201d41a08c128013056c0d78bfd078200445cb804108661ce4609800917dd0106290851d01de2cfc0208bef04a611640eb40418aae028c22a8040808f1dfc3bb87330df601241cc8063074a0e8c1d3839b185a30a461c8c25008e2ff405b8b7f00b603a40778b61167e12b48988253082a2fbc051cd87005a23c202dc5210a3a056c39c8138808f01241d38c39074630a41d28c2d008e2f1c0d7815b00322dfa024c047178e1ddc387877f0e5200445cb8049019a016c052404981a22dfc01c8767009230b40088b97008a0154596806501462ff40f981e7089e304a051c011172e011402a8767007201940f18049185a03445bf815b008e2f1c3bb870f0dc6147c28e81c51852028c5b080e705da30941c084151e4602962808bac8147012461680d116fe056c0238bc70eee1b8c01c80a5184a028c0768b3f02fa317c5d640a58a3e147405240d18eee02de38780110ae62e5a052c41d070101260238bc700922dfc00c805f9852015e287825a809314740088b970eee1b8c0378c2500721d9c0238bc700ae2eb43bf87790e52011402a805f00ee056460980491872016c03281ef03d22f7c5f781a311e101be246834a80b7148428d805b01ba035c5fe8b3f07120a8c11081b917bd017e3bb805720022eb202bc70f00222e5c02a8fca808f1dfc399803900c2017c02b8c2d08fa2dfc0ab9001008e2eb202bc77f0e6601843bd86f90ece1ddc01c8011172e011402a85210a3e01bc61480a5019a03c407280eb00ca2ff45b08b3f00ae07cc0f69007010e2fbc6098bdf04421b6c29180f916fd02960378c2902be1dfc39980610eee1b8c01c8011172e028c61281191869028e3b3877f00222e5c02280550a3a0ecc17681e300ca03845fe881104022fbc50a8bde80df057c3e540618a3a0e941d183a7073630b46148c39184a057c07984a70c422fbc4468bde80bf1cac3cc87770dc600e40088b97008a148428f851d00be2dfc07c86db010a01845d6806f167e021c05280a316c2112c0728415070230942698c35185211242848efd185901be02f87670e1a00445cb8b7f0a3e00e43bb80450a4203e436d841300c22eb402a8fdb080e2d84704815d18260a7c5ef823717fa07cc069806480c32dfc0bf808b0a4d017e3bb803900222e5c02285210a3e410407b81050db614bc5d640478eee00445cb80450a42147c07f852f0db500660c0817b167e2eb46008c30802300445f7806f02a6017c61080d116fe00640f181eb03ce30e45fe819b01e203b45e38181167d00660688b7f006a017c610806f02a600445f7804700c230b402a85210a3e14740ec87350dea1ccc3c680b7040603ec5fe801918520ea481f86ed167e033406a87db16c230947f28415070100661db80f5003103ee03780b70406148428e801117de076437a80d116fe00d402f8c21058e307c0238061185a01547118c29076e1b0419f8bc6816f148428e801117de0764396872300be3084037815300c230b428d8bdf0a76088407d83a9075a30a461c81af04162ff405b8223167d03ee290851d00222fbc0ec872d0e46146c5ef853b00de0b0c06882bd0e6a1f143998b7f006a017c6108153008e015437680cd092a30e42b7826d237a2ff2068c06f00222fbc290851d0a36040c3f78ff9053a2f7c0f28ff080bf017c5c68b7e80bf018461683a500de0b1c60f815300222fbc290851f0a3a017c3bf87770e661b8c0ec81db03d6079c12b8c3917fa2d8412a80e7076a3cec6128bad070205fc20a8fe5167d01be0088bef00c230b4290851d182607a40ec872d0e562e345bf806f184201c61d2805e80df304c0088bef03d2148428e81d90e5a018461687350f8a012461c8b8d16fe2184391806f09422f7a037c5210a360a7c0dd40498a3a146c34581f7075a15c2008c2d7183e0b2c60982d500c230b402a851d0a36004461c868b03ee0eb42b887e30f8a1de4395875905e20cf419d829d178e2ff43f7815101e207ec5bf8067053e2f7c0fc8237167e017c61083af076e3094614804900dd017e28f851b08fa0da2008c2d7183e0b2c609811f00e204d409981af1852004424f8c2500be035406d8526802301846168071026606bc61483a9090e00440ff82d7183e0b2c60982db05aa2cb4290851f0a3a146c24281910fde0aec5bf8bdf053e06ec39086e30706309419e857f01e22f1a038c2cb18260b6c16a8061185a2cb4038819106fa) (q (ReplayFast.packedGroup 6 0x2c2c007800d1a1a21d400882a91a2e000c7068341117d000e00c800f001a21d400882a91a2e0ac468781ef1a1a2eec5c680031a5600f41a08d1501ce07ec3428c108033003c006887500220aa468b82b11a1e0a7463f8d0d01ae2eec5c68cff027a01140198d1103420074695815b007a006420a80351a5210b46968d27091e387c0968d2f0e2e06bc02a4035806a0e741d18d271a4a1264029403583de035c0198065030a1e740c980ab0891006667f8d0d01ae04f47888d2900320e741d18d271a4a12647a2401d99fe34440f78c7f1a1a035c09e8003003a3c44694401d875200661f58e0d1a29000e63f8d0d01ae33fc09e8045006610540018d27085a34a469680490a0d004600780111f860032008cd2d1a1a34ac285825a801f0034020887515b2010464d8011120205340068819171a003c07f882d003a122c09588b30e2a010c12d88a50a1600cc00c80570072016404083bf21fa00d202cc0e9171a11942318415085e107c2b183f080330ec400c4043971a128c2168f1080730534452850b0c36185401980359ae61edc157401d801e138c4164011801a056c3e580108033232c02184cc802300340208819007a056c0088057093242a2008c041001a0b9401a8819007a18d4056800f19360044247882c802322cc43a877100320e8c2058039027e03fc0228059191206cc06d8985104e01f400e882d00222c6a02cc3a3007204fc07f804510ea037c12088270e2a0074008810880af35940be8caa80ab3b8445f405382b6456a023c749139d00d60068b8d008e00d4006804111b2015448080571936014c19e8c8880af07f47e34055806a011c0068055055223e202ac035008e010440c88d900aa22fc19d8c9a80ab07ec467823d0191014e0068035008e010464d8011001e03fc094870f027e011429288b301d2014c0fd89de80a701043dc401183de07cc00882df117d01261d487150e1e3a5c29280df1911011e0068b0b10e900d60068b0b001a011c43a82a919360ac400881ef003a0a745c6800f01fe00d40948297067a1c5c1a987330e5222345f880590a9214ac0c48d72808f00343f7804702b20b72023c00d0fde048c062858705b90106585800c806f24740b48926806b0034653817d1616357200ec90b1a7500666b0817d1951004669a817d1919003e63d817d1a0100360cc83428013186c7574001801200345b08f11000100260048c2500222e5c0078b7f0a3e147420a8c35091e0e1c3c687190ff9003628f852100222e5c0078b7f01f200340228019167e021c36e87110ae500260048c2100021ecc6184019801230840008371004e000400485391841003e007815b0f960002007c001001230840088b9700aa30b40308c310f662ebc612802b073e003c82086e3178e1ebc00c887a801b00246108001006a2dfc01b8bdf00662cfc0068c2d01de0ff428e885f076e00445cb8a63038622a41c68c2500d21e6c61c848d18261a2c477400d81de0edc0ad81c300cd00060048c21165a14740008c2d0772003401a885f16fe056c01e8683098900360068bc7003a2cfc020818116fd01060238040803b01040048c21003a038c29e8c30803b01046148011172e2d840238b7f01f201240438b3f186230a40048c2100222e5c2029139184a00742478c34808f000462f8c2c808330a40088b97175a03fc0208b6101160122020cbad027600345e38011172e03fc02285210a3e1b743888500801b00246108001185a0ee4614815f001a2eb40208b3f006602240298b6101ca019c023817f16fd014e0088b9701fe0122023c51f0a4200445cb800d175a03fc0208b3f0066011404486dd0e5a30a406d80091842000461683b900aa01e40f186eb00b60eac61c40418002405c616400d801230840008c2d077200342439024801b00445cb8009184200046168fed16fe03e401a8c29008a148428f87fd0e221c5436e800d003a30947f391390ba601040238b3f22d6021c2258b60808f00246108001185a3fb45bf8035077230a40088b97008a015422e8fdb03c62d8406a8e96808300246108011172e30a40008c2d1fda2dfc00e8c2522720f9c1a687fd0e221bdc38b87290a42146c03183ab18720bf47fe8bfd17be06e40398221080e2cfa00ec51f0a3a0dda006c15f008e411c5b0400180be2f1c614804116fe00445cb800101fe015a000cc2900be2f1c0208b7f02ae0ea40048c2100222e5c0228055001a2d840728061003a017438a870f00021e1c7f6800f175a309404487db1fce2cfc0f181271c46014c0468bfc80bb055c0048c2100222e5c02285210a3e007438887150dba1e1c01b8033001e2f7c0378b3e801b30a402f8bc700822dfc0ab83a9001230840088b9700ba012401b803317be2cfc0758061003a1c54006806f9af20ebc612406180222e5c2458c34809303540048c2100222e5c02280550a42147c36e80490e22105420e812b184a121c7a2405d80822dfc04580579fda2eb2020c04118690126290851f0b65011e0048c21010a021c8a98b3e808300445cb80f90752122c28484b71445003e28f851d091a0e0a004c51f0a36011c0048c2d074a01c41b38b7f07ce003c61483e9167e18cc02b8bc6801f011c0048c2d00e22dfc0078157178e146c28f83a506d236444ee80198a1630d2007c009185a011c0388b7f0022) (ReplayFast.packedGroup 6 0x66402c825b00ce021c04640618022016436880d7018a06c413e819900e50166008832d00b2066429a80611e6e44647b7827f10d5018601887d108b601aa02dc25b08b609f404640598332021c008825b00621f4422d808c80230cb402c801100b616946e6805680b706641968059002211bc00a80dd08de096c13e847700621a7c29884d702de225c04d86b9072214a436b901b03c10046237825b04fa005423a86410c7600c434f831f07aa0c8418580950022066485284db112e077c35c912107220f8473a845b0726166c03d837480b30cb402d805700620f540658199063e016c29a80591316136405a86b5044e1a146e7888a80b737342d2898a8063020c35d808300b60f740188061187e400408280770d6e1b5c2fb801d00ce3cec847406186d637c413e80310332016c030812102b20ce405e885a80c311dc51040318062020c02d827d0d661b5c2fb80a700c100c602d8083033201ac36b80650bee1a7c1f680970062186c063887e812f066402d82b301b60ce42ad406587ba17dc34f85cb032e115422980830332139c03380d9081a22c404d8065098d01ae0cc808d04b5016e02d808304fa096c018819900d61e1445586bb1aa901ae8a386d10106139c2fe80d90132024c0cc83dd0d3e1adc35d8197014a2884147864108ee09740d2806b012e10dc2f081211161029604184d7040902662fe83dd0d3e17640cb825108ee0812041c0830dae0f7404c85cb0bee028627084dd08ee007204cc09907ba1a7c2e585f7032e028485380c281331b5c041d1470f1e11dc6fa827d04b60f7427085fd0332007435c889c8063037c1ee80a50b961a7c2fb81970a6a066405d829d01c20acc10d83c30382004461f83e1062211d443e89dd0d66064404c8f37014e1a14018808281330a744358e27101500c634f858722ba44a404c8031129902b6056825081c3037c05285f70a6a066405d829d13ba036c030827d0672020e6af8083079e356a030c69f00c1037e36880a5814a02ec4f940dd8d76138202bc5f900ad029605d80a481b7035c062c0c512cd035e05d859713f503563ae86e10a9e189435640d39b222a82067c69b08d61ffa05dc25b015702ac32c829d0d3e0664175853501a642642c386810da202ec79b88c908c611942fe90fb0bae0f4c04c832d032e10ec536820d06f61db43b587d70eba378c17d896f12f2063c067897681a714d40cc83048177066484c85871e6e1b448a384630119016e02d8df50d660c6a05ac6b5014d02ae0cc8043053a44ec29a8291008614d414e80d280c31a1c1b6404380c214d41a8804308f60bac110829d01aa250c0cc86d7016a0a442c380ab09ce15dc0ba8fe9017a01a2055c199044202ec49d80ab0d76322205ac1991a8e37fc3e88587016a375449d40d583320a741928d4712da434c21a40438a6a0d4402184e91271010e29a82eb053a1a7c0cc84e900c224642ec8321042e351c6ac804309f605840a9818b128223a480e823481a706648698f371372046c6c88cd281a303444b889d101a614d4274894281a7096c0698b13162e0bac36b80d5143e06d452e8b1503ba07440c98199006a34da06ac0d30dae172c149869f0642085c18c8193033207246ac82a70151034e3de86d10326451c3a1819904f2110435d88a71a8a241430040d193a203444ea853506a103463688535139e20ac4a140c79236098449b40c58662254a05bc0c5016e046c12d909f032606646b8859d09ea259c8a38956818b096c0c9909f033233540928fc31ada014c05e40b78236427c4ae40ad8052008c139806a80bf3a8402f40a59b7e011605689dd014a263c22385ff033214d406280c712c61b5c19188c5016e116c2f080450982033605e8d54818f03144bd80a5131e27742a0894c818b14d40cc89dd014a263c22385ff0642354c06280f5080240ba062c535033234f4134894c814b066429a894d014a09a41e340a5929a02b429a825f014a0c8c1908963047225ea052c5ff015a165429a8199014a27444ee80b7055a268c809844309ea36ca05bc173100a3422056c5ff126209ac05681990a6a1aec13c8d3c815b24c42ff827904d627746c589050905029605289a313ba139c0ba89c309f209f405e81990a6a35ba052c59509ce0f5c2eb869f13ba17fc6fa878f0bfa09f423a8477032e09440cc893104f209ac45340a382020fba04ec003197d012e0258d44811b225c35d88c08117007418782c10dfe065a044c59904ee180a043c1b104f9021686f871f0f75020e27d89c281031bbc1ff869280eb0f8c017406f939605a44ba40698332425a033c06700de01a4039c0bd00e314d46aa406f851a03cc0638783057101a614681010d4a0b2424280a705320c64060839080cf0a3403382b902c21f2a033c15b0f95019617982f500cd018e2ec856b064209c40e440618b3a066429a820680bf16dc1e685e309ea2264221859909fe109c21285110a2a07d406983a102950176149817280b741f40224037806e09ac0234059927a269c4ab84e91345015e4a8897e80ab1a8404e4053804600a434381628093424419440458bfa19fc350836c80870bdc7518203048d01061fb8444807311442be40358b1602a2019c8850b1d00763df8372803319543174011810605b2007c64709910036140801f072e04da001cfdb001a))) (q (q (ReplayFast.packedGroup 6 0xcc22080850ff100c601480210056175c7d98760805f00a401085d70ec20c7c080828d004e1a7c0178275066a0654089808b0b0a1b5a017c027112900860cc801102e600c401386d7005e00d434f803707f2093c010827d0cfe00f2010c25b000a229c16c8020806f132c12d4035805e009c00880351a7a344c0c988ac806b00bc35d8035005e1aec0c98d42806b009c0088a9f161e05a468a402f800a009c008825b006e1572016c2b10f2500a60138005002214d40cc8029005e00c401683251a1200dc1fc402d805e00b2018c005004e09e2017c027000a09e401380050062096c0cc8027005e02ec01a84cb12c100d60148199187e21fa017c027008900a601386d7000a00bc1c48079002241442c3845f005100be014802da28a00ae01386d68053066429a8027000a00441928173059e342401b8279049d009e368853504b606641078027005219c4002801109ee249c45c8942805306640088029032600ac0b98747083100ae0358005002200a40cc802d0326083c05488bb00561a7c080828d063e019c6ea88c107b60bfc4c9402d800a24d2015c199002208a429a820e80531f74013c9dd00221b440c981990b12083a012c6730c110086010804b0a160132011c5c712ee16a449c400d8886109c2128089020d001612d800d00221d9400680050bb2004434f81990a6a008c0128173004e08a401488c91aaa1b4422d86bb0bfa0f7c7e989088053001413e40278a6a06640029096804b008c29a8199000a425c0088321042e00147c1822880470034008802309d6018a011c535033200140088173004e1062006c0050022003401183230642066429a817304b600942c980278022201405d84b312b50096008802501a22572012d09709e6270c05d895a80470664002827d00e2001405e400d800a066429a800d04fa0332006c53503320034008832102e620142c9400d801a02ec01180bb0a6a0664002825b04fa22ac84340238a6a0664002825b04fa22ac6aa400d87e60c8c7bd89d90c2e1b5c1f983230202176434f8f651ef6071c7ac89d906de08246f382191f5619f4125849c800b0034008805d001a001431e8643004a008c013855303320ce402b88e0804f0034149800500461b440cc85350022011405d8d0912a605a44ae40258d3e0b12011c3210332003432686430c7a001434f86bb0046036c17383390ea5008e35d8321000a14d40cc800d0c9a190c31e869f04b61b4417388b10466008c01289051c5e2324027842b0a6d0096008802480471aec0114025808e3432011c6d10a6a06640088026801b0014008800d04b619fc0cc85350da204c401186bb064205cc45888431fb608ec119912f004a009e68688050176061c4ac40258cfe1a7c35a819108e21aec00880251192013c1b885fd0ede1594300402580221a7c03e83db0cd61802011c00d000a19fc09886d103321764008869f00463dbc79b9119004a22c44378fdb09d61acc04f8191092e04dc13f8294804b1764008817320a2085c189827f023a2c841234023801a001433f81310da2066412d85d900221a7c013843d004a17f41ef8029004613ac4374029a0a205c4085866c804f066446040258332004421e845b0e26008e040886e801b001429a8199001a11cc011802900561764008869f0d0e014c09a82b5026212ac7b78f3722320bb408a8b2108520b8c0b98e5d061e3d9c7d590bb15c2093401a85f3039e35c2006c005024a00340168025004e0044275819901b61d4a013c00d005a0ce2012c00d005a0ce40068687005a1a7c01285a70b5e094400780570322009c333835907161b5c01c8a331fb61acc3a640258b2a00b4002869f004a0a9c06d8026805b085c2d840258a6a06640088057008e1632006c5d900221a7c0b2817320a23fcc0b882c106420c4c04783e5065a093410086871642064430784670b2a096c0ea89f6800b001436b828b06460fcc08085d900221a7c0b5867f03e205cc006847308e2009409b84eb06120674064809e804f00440cc80a90a6a357a002c02f0bb20c8c016858107e61a7c013802304320674126860f045601b4002402f864600b42ec85810d3e159a016c69f090a009619183f300221a7c320847308e2003401780af09d5003601680250019010e25785128063090c05d87f8802f135400b401180b214d4021806107a2016c0cc825b002200c403285d707ae02f413e88c7094a1d8436680a080cb016c0cc825b0062116c2a5405b833200c4273805a80b314d40cc805904b600c44ab896300c225842218065149e116c462406592b609f412440618da2010a02cc0df0087096c018853500b2010c4d389fb0156259c080871b132610fc4dc8d910a321f343c8883114aa27a48b7841701b1010e02c85350332096c018806100863562030c72f017a425a021c51709fa010c0d8895680b3019403085350332004401886c9060e016435d8e3680cb018418f806a80c300c403089a70a6a096c4fd80ab12ce06c44e384f9096601a2030c5350332096c0308065064a096c0088031134606c4338872f132e1b142598b09105d0196018832300ca255c05d89a280cb096c29a819900c313f474240598e5e3a12022c04513e50046008806106d60cb43e8818b219a019414d803100b2066436887371fd20ccc035c967017627ea032c01100c2) (ReplayFast.packedGroup 6 0x74c150855f13c606b40178544804b003402c80051bde20743eb867305d6098c40b8e03004a009c01a80bd12da4114196830080b301440134005800a009a00cc01900b1015602a8058803b007402c405d8812016202dc0b900b1014e2bb805880a3424402c404f85de0162026c38500b1012e3da8058808b1fac02c4041854e016201ec2a500b100ee67b8058807315d402c40378bee016201ac5f500b100ce2e78058805f172402c402187ba01aa00dc65701a500662fb85bb080601442c182a70a62091410f400d801a00d200ac01313f5002e2e183151d11001602c80410096424401e8005008a1a6c12d86a108d6364432b8681009a0174109801b00160054080802f00720a1417d82eb1dae1d7c12f87730f4e00ea00ad091007a0134109805d0096195c6c88005008a11ac00a803905f60bac8e9875f1c0600d41aa85cf1d9a00ca00ac6a104b60014022909100961a0402e801b1b220a2c00a851b0a3a318c019803b04fa0f6c2ac40158d424244340825b000a01140258d9100ba006c005803d009a084c2358015007600840038ec100321f043158e45146900860c7802104fa00c46e540218d4233cc152841b0161006632b846b0a8e3b042f881cd06b61eec25e87d7006614b4346401584b60014022804b1b224244350868100ba006c005803d009a084c23586730bd6005401b8021016200cc00380191e623b02010c5cd0ce611ac28687e10042001c7608a3d0f7500863508177054a06342c1401b807a0134109846b09ea006c003851d0ce617ac0108101002a00dc2e682a505fe02c42c1850d06f6157c2a640158a6600cc2e48014804300f43328038802b0f241f3846b0d36033c2868283050a1f9c0c880390b8e15ec01a400b887a1184181803708a2001a002d09104b6010402d8053095e17d401082b7009609f4027820508ea11dc12880051b06087c0d4801500ae36dc00584f9045a001a002c5f5056e1734350809b0122066400288de809f00f401c805d009d016e01e86a108de012c242805b009a408c01c404f8cea378c234880880430084014827d00ea028c01540218096016c0cc804100521ba2003c0070bfe0162003c9a1000e004c4d340078bea12a44b5884b1092013c00989a70d42265432e8f97103e207440b873d0f461f5c701893d04b20cbc1b28a351342255c318862b0bea1a041be81011346364430488b5090211fc174855f022e0d6c4198439035a267400385bd130208944908021037e01b2039cf971f6226d2032c07f0a6a066421a405f820218ec03284e480271afc013401192f61e8449c400d924600344928079126a0044009805f123e164412d401380f224d4008865d001a2494236854312561aac40f881d102e3b8c3d187ab0fae3a1c8d989310cea12c41b08505128a44d41ec807306be051407e86910025017e2e98931001a249433a84b11f6220743eb871f1bc20202006c079126a004400685b70b8624bc48f893104b6194c356881d102e1e8c74389231d42034c490835b19ee3f6c2dd400d84b601f4497807b00f224d40088839106a1abc40f881d102e208441187950fca1f5c74384c30dce020c49083cd09ea40e42f184430b32017c26886230c52472c137819f0019020e4978079126a17f403c8935107220d4254891904b2247203ec07b00f224d400885f504b61abc40e87a30fae01f449585c91262248c235856112420a24254892d123224743398f7f071e0206080891a80fb096c03e89211262248c523818f125901f603c893504b6004481c863108ce1abc40b8e87079a13d4268807b0d42121448d89310d5e208c37382eb068a05ec35e407b80f224d4008832d04b644dc49084f512623ec46ef892280f3246449886710b7e248a008c92704b6004402b85350332247448c832f06ca246c0d88931124a01de25988c2802301dc14e80110e8501de12d853512360404146831b124a248c3ad84f9228e2482036c47300da003a02ac5cf0d4202b402a4075833214d46ab40739dea3ce400c4071928a17ec89a406b80521382034c5351ba501267a782611dd9007e35182d1003d0016002804880cf001426f4065800a0de2031c00503050186002831680bb00148b4405b800a3aaa02cc0050db1015e002832880a700144e2404f800a2692026c005129d012e00289f8808f00142764045800a274a020c005136d00f6002897c807700144f74039800a259201bc005132100d60028932806700144f34031800a13ba017c005082100ae0028326805300142784027800a1b4a010c0050da6007635082050bea46942e7819904b609f400e8231021a04bc0208896803b001408081bf0d0208148d286a10bea00840cc85cf004e069c00e80b3033a03642768874804f1a0408081bf040a469435085f5004206642e7828b004e015410c86ef05a64582013c0c10ddd00860df82b1045e06640608021000a08fc276834280430d5c23b807480230cac002c0050042004401d84eb016d00160148021063e0404008869f0bae00ac2c28031000a0b0471986cb069d00160188005004e0084014831f04f20664008821b043a103c019802f0cee21fa017c021043600a418f80050062103c013802b005e175c3b0828d00220e24202807b1fba3c947d285dc806700c40b280290202008412d802f0bae004401d8027000a)) (q (ReplayFast.packedGroup 5 0x400285bd0b8a25d40068f7b12f625b42af80391f2e25dc40e86730fae364434e400384b6003c352800b000a066429a8ebd063a00343f688171042208c743871d0dce014400b800302ca0c2c0348041130e264c2ce84be80070c7429a81990d4a005c01b80450006167c2d7835d00c20d0c19682b1111e0d1a001c0030332005c0228037012610dc1a180090059005e0548d70801f002c1468101033214d4013831b04fa02f46b6400b801606c4023400b8a6a066402c800b00ae00044b7825b00ee25ea005c047001604040318205002e11d402a400b800201644b7853504b600144bf850312d90006013800b003e00644a1832f042600841028467020200144e8865300020034019885504b60be40cc85350356059c7d880d5103a205c3b588090f46380c1a38a3504ca18ac01480070be2003c249806f071e26aa007c205006a0f141e58047001e06dc00e8d348053011c029400b803e00644a1832f05f2000400680330d0200d43508021020205e400289d10ca6261c06a85c300161dac40489d7163e18ac0cf8dcd033214d40188347013a099c25d82531a020b5c69d4021803e00644ae8943000a0cbc1b2401f80320be40b981990a6a05a40238d0c8033001412d853500c60064196832f004e43ec00f81b100e6208426189412062010c49f401f80320cbc01789368033004c03180050d46000400682f90052001c1ee8033006e01340278215004e43ec01080d900b600ec02a80a1007a007c7ed805f00310086026820d07ba0be401080d900aa059432881aa8053001412d84910a6a066434b8415005601740d8802900e635c440b84f92062115c4c2405d805e00144aa85c31f42205c18a8936805700140398001001a00ac23a847704a20174013402b8a6a205c70183d7000200342ed8063033200bc35182f906fa00ac4b38d510d9a019c143819680c71a04013402f800a00bc12d8f75103a205c3d18e03218225040de893e805f00140178e4510463dd2017c2f9053a00ac8608065127d0006013800504b600044da877510461b9c035893e8003001412d8f9710461b9c035822105f2015c4a6800500023e5c40e87d70f46197401786971b2201b403184890f59018e002802f1f2e20743d187d70cde018a036c631050618ac30540639b22197410284670902045c43082e90c1218ac108832d00c500be12d802f12b224dc0028f9710461b9c035c32f1bad00be0028def102e380c822832d004b00d46e64015804a005401a8005001a37bc40b8e03095225ec2679044804b00941758005001a37bc40e87d70e9e1e8c32f869704b626c43048d9106fe18a4315861f06b6) (ReplayFast.packedGroup 3 0x27004a0cdc000800712fe000c4a9897b05d6001401f89390012003400a86050091002612d800112da000c000895312f60bac002803f1f2e12d440e87a30e9e1f5c6f0837f0c3e18ac1ad855f0542198c0d685d512e9001e00080110009000e0008003000e004c4bf4007800600044bd825b00121a84001800b0002001480f881f103a205c3d18e87001e028c33f897112da3a8400d800706b6012c0c7896906c6008c8b8800c801f0004001896d0002000c12d80050ca6002480f881d0fae25bc102846705161fa417484b30f4601c42408117017e007402b40098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26854 : (runProg 6 (evenMask 217) (s26854,get4 s26854 0) p26854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h111 h112 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z5065 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,(R Z6456 u30 30),Z1966,Z1966⟩,Z2878⟩,⟨⟨(R u68 Z173 68),(R Z4162 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1234 u96 96),(R Z5402 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2159 u46 46),Z6781,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z404 1),(R Z4653 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1472 u30 30),(R Z5804 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z7198 u46 46),Z2413,Z2413⟩,Z3386⟩,⟨⟨(R u14 Z663 14),(R (R Z4991 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1788,(R Z6130 u30 30),Z1788,Z1788⟩,⟨(R Z2716 u124 124),(R Z7643 u30 30),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z5172 u112 112),Z1076,Z1076⟩,⟨Z1992,(R Z6537 u30 30),Z1992,Z1992⟩,(R u57 Z2916 57)⟩,⟨⟨Z228,(R (R Z4241 u87 87) u124 124),Z228,Z228⟩,⟨(R Z1310 u30 30),(R Z5570 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2236 u111 111),(R Z6843 u30 30),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4910 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1535,(R Z5843 u112 112),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7360 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R Z5008 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z6218 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R (R Z7693 u30 30) u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4058 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1120,(R (R Z5268 u87 87) u106 106),Z1120,Z1120⟩,⟨Z2033,Z6602,Z2033,Z2033⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z302 u15 15),(R Z4394 u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1368 91),Z5719,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6943 u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1623 32),(R Z5990 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,Z7429,Z2607,Z2607⟩,Z3536⟩,⟨⟨Z901,(R (R Z5025 u15 15) u79 79),Z901,Z901⟩,⟨(R u68 Z1864 68),Z6298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7821,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4103 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1184 32),(R Z5356 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2080 u112 112),(R Z6674 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4578 u106 106) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1390 91),(R (R Z5758 u106 106) u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2345 u111 111),Z7120,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3331⟩,⟨⟨(R u68 Z592 68),(R (R Z4948 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1726,(R Z6061 u30 30),Z1726,Z1726⟩,⟨Z2667,(R Z7464 u46 46),Z2667,Z2667⟩,Z3594⟩,⟨⟨(R Z966 u87 87),(R (R (R Z5041 u15 15) u79 79) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1914 117),(R Z6362 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2808 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z5081 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z6474,Z1971,Z1971⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z180 1),(R Z4178 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1254 57),Z5408,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R Z6789 u46 46),Z2194,Z2194⟩,Z3061⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1479,Z5816,Z1479,Z1479⟩,⟨Z2459,(R Z7297 u30 30),Z2459,Z2459⟩,Z3413⟩,⟨⟨Z758,(R (R (R Z4995 u15 15) u79 79) u112 112),Z758,Z758⟩,⟨Z1796,Z6150,Z1796,Z1796⟩,⟨(R u53 Z2722 53),(R Z7647 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),Z5179,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2004,(R Z6545 u30 30),Z2004,Z2004⟩,(R u57 Z2921 57)⟩,⟨⟨(R u14 Z243 14),Z4258,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1326,(R (R Z5665 u106 106) u112 112),Z1326,Z1326⟩,⟨(R Z2240 u111 111),(R Z6859 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4914 u15 15) u79 79) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5854 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3495⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z6246,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R Z7736 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4077 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1125,(R Z5281 u87 87),Z1125,Z1125⟩,⟨Z2052,(R Z6618 u111 111),Z2052,Z2052⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4414,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u91 Z1374 91),(R Z5725 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7038,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3237⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6010,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2613,Z7436,Z2613,Z2613⟩,Z3550⟩,⟨⟨Z911,(R (R (R Z5029 u15 15) u79 79) u112 112),Z911,Z911⟩,⟨(R u53 Z1879 53),(R Z6310 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R (R Z7837 u46 46) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1191 32),(R (R Z5375 u106 106) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),(R (R Z6690 u46 46) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z367 68),Z4602,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R (R Z5769 u106 106) u112 112),Z1394,Z1394⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7131 u30 30),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3341⟩,⟨⟨(R u14 Z609 14),(R (R Z4967 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1736,Z6078,Z1736,Z1736⟩,⟨Z2677,(R Z7475 u46 46),Z2677,Z2677⟩,Z3614⟩,⟨⟨(R u4 Z978 4),(R (R Z5046 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z6394,Z1937,Z1937⟩,(R u53 Z2818 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5131 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,Z2897⟩,⟨⟨(R u65 Z207 65),(R Z4198 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),(R Z5545 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6818,Z2210,Z2210⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4694,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R Z5822 u112 112),Z1490,Z1490⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7328 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3424⟩,⟨⟨(R u14 Z773 14),(R (R Z5000 u15 15) u79 79),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1813,Z6174,Z1813,Z1813⟩,⟨(R u53 Z2728 53),(R Z7656 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1108,(R Z5200 u87 87),Z1108,Z1108⟩,⟨(R Z2024 u111 111),(R (R Z6553 u30 30) u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨Z270,(R Z4286 u112 112),Z270,Z270⟩,⟨Z1331,(R Z5687 u112 112),Z1331,Z1331⟩,⟨Z2245,(R (R Z6878 u46 46) u111 111),Z2245,Z2245⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z523,(R (R (R Z4918 u15 15) u79 79) u124 124),Z523,Z523⟩,⟨(R u32 Z1557 32),Z5958,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z7400,Z2581,Z2581⟩,Z3503⟩,⟨⟨Z877,(R (R (R Z5016 u15 15) u79 79) u106 106),Z877,Z877⟩,⟨(R u68 Z1851 68),Z6262,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R Z7754 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R Z5294 u87 87) u112 112),Z1134,Z1134⟩,⟨Z2059,(R Z6638 u46 46),Z2059,Z2059⟩,Z2946⟩,⟨⟨(R u4 Z339 4),(R Z4502 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1378 91),(R Z5733 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2319 u46 46),(R Z7072 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1694 65),Z6022,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z7444 u30 30),Z2646,Z2646⟩,Z3568⟩,⟨⟨Z916,(R (R (R Z5033 u15 15) u79 79) u124 124),Z916,Z916⟩,⟨(R u53 Z1891 53),Z6330,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2784 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4120 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1205,(R Z5390 u112 112),Z1205,Z1205⟩,⟨(R u121 Z2123 121),Z6716,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z377 68),(R Z4610 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1418 u27 27),(R Z5789 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z7141 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3355⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4971 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1760 u106 106),Z6094,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2690,(R (R Z7483 u46 46) u111 111),Z2690,Z2690⟩,Z3618⟩,⟨⟨(R u4 Z986 4),(R (R Z5050 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z6410 u30 30),Z1951,Z1951⟩,(R u53 Z2822 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),(R Z5165 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,Z6514,Z1981,Z1981⟩,Z2904⟩,⟨⟨(R u65 Z214 65),(R Z4222 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),Z5560,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6833,Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4904 u15 15) u79 79) u87 87),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1498,(R Z5838 u112 112),Z1498,Z1498⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7353 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3430⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z5004 u15 15) u79 79),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1818,(R Z6194 u30 30),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z7678 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4051 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5228 u87 87) u112 112),Z1115,Z1115⟩,⟨(R Z2028 u111 111),(R Z6561 u30 30),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z279 u78 78),Z4306,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1337,(R Z5708 u106 106),Z1337,Z1337⟩,⟨Z2264,Z6934,Z2264,Z2264⟩,(R u128 Z3199 128)⟩,⟨⟨Z546,(R (R (R Z4923 u15 15) u79 79) u87 87),Z546,Z546⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5978,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2600,Z7411,Z2600,Z2600⟩,Z3528⟩,⟨⟨Z887,(R (R (R Z5020 u15 15) u79 79) u106 106),Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z6278 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4094 u15 15) u79 79) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,(R Z5312 u87 87),Z1151,Z1151⟩,⟨Z2072,(R Z6658 u46 46),Z2072,Z2072⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4561 u106 106) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1386 91),Z5745,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2330,(R Z7108 u30 30),Z2330,Z2330⟩,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨Z2660,(R (R Z7450 u30 30) u111 111),Z2660,Z2660⟩,Z3587⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5037 u15 15) u79 79) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),Z6342,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2788 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4150 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5398 u112 112),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R Z2131 u106 106),(R Z6744 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z389 1),(R Z4638 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5798 u112 112),Z1447,Z1447⟩,⟨Z2406,(R Z7163 u46 46),Z2406,Z2406⟩,Z3375⟩,⟨⟨(R Z651 u79 79),(R (R Z4975 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1764 u106 106),Z6114,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2704,(R Z7568 u30 30),Z2704,Z2704⟩,Z3633⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,(R u117 Z2843 117),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R (R Z5066 u87 87) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,Z6462,Z1967,Z1967⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z174 68),(R Z4163 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5403,Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z6783 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),(R Z4655 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1474,Z5807,Z1474,Z1474⟩,⟨Z2415,(R Z7199 u111 111),Z2415,Z2415⟩,Z3388⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R Z4992 u15 15) u79 79) u106 106),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1789,Z6138,Z1789,Z1789⟩,⟨(R Z2717 u124 124),(R Z7644 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5174 u112 112),Z1088,Z1088⟩,⟨Z1995,(R Z6538 u30 30),Z1995,Z1995⟩,(R u57 Z2917 57)⟩,⟨⟨(R u14 Z230 14),(R (R Z4242 u87 87) u124 124),(R u14 Z230 14),(R u14 Z230 14)⟩,⟨(R Z1311 u30 30),(R Z5571 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2237 u111 111),(R (R Z6844 u30 30) u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4911 u15 15) u79 79) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1544,(R Z5846 u112 112),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7366 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z6222 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z7701 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1121,Z1121⟩,⟨Z2038,Z6606,Z2038,Z2038⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z303 u15 15),Z4398,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1370 91),Z5720,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6972 u30 30),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5998,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,(R Z7430 u46 46),Z2608,Z2608⟩,Z3538⟩,⟨⟨Z903,(R (R (R Z5026 u15 15) u79 79) u124 124),Z903,Z903⟩,⟨Z1865,Z6302,Z1865,Z1865⟩,⟨(R u53 Z2761 53),(R Z7824 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4104 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1186,(R Z5360 u124 124),Z1186,Z1186⟩,⟨(R Z2081 u112 112),(R Z6677 u111 111),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z361 68),(R Z4593 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1391 91),(R Z5760 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2346,(R Z7124 u46 46),Z2346,Z2346⟩,Z3333⟩,⟨⟨Z595,(R (R (R Z4949 u15 15) u79 79) u124 124),Z595,Z595⟩,⟨Z1729,(R Z6062 u30 30),Z1729,Z1729⟩,⟨Z2668,Z7468,Z2668,Z2668⟩,Z3595⟩,⟨⟨Z970,(R (R Z5042 u15 15) u79 79),Z970,Z970⟩,⟨(R u117 Z1917 117),Z6370,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2809 53),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),Z5084,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,(R Z6477 u46 46),Z1972,Z1972⟩,Z2891⟩,⟨⟨(R u1 Z186 1),Z4182,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5409 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,Z6795,Z2196,Z2196⟩,Z3072⟩,⟨⟨(R u65 Z424 65),Z4678,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,(R Z5817 u112 112),Z1481,Z1481⟩,⟨Z2461,Z7298,Z2461,Z2461⟩,Z3417⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R (R Z4997 u15 15) u79 79),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1802,(R Z6154 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5183,Z1103,Z1103⟩,⟨Z2009,(R Z6546 u30 30),Z2009,Z2009⟩,(R u57 Z2922 57)⟩,⟨⟨(R u14 Z248 14),Z4266,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1328,(R Z5673 u112 112),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z6865 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z515 u15 15),(R (R Z4915 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5872 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,(R Z7388 u46 46),Z2560,Z2560⟩,Z3498⟩,⟨⟨Z859,(R (R (R Z5013 u15 15) u79 79) u106 106),Z859,Z859⟩,⟨(R u4 Z1837 4),Z6250,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R (R Z7737 u30 30) u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4079 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1126,(R (R Z5285 u87 87) u112 112),Z1126,Z1126⟩,⟨Z2053,Z6622,Z2053,Z2053⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4478,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1375 91),Z5726,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2295,(R Z7058 u30 30),Z2295,Z2295⟩,(R u128 Z3244 128)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1663 1),(R Z6014 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7438,Z2623,Z2623⟩,Z3563⟩,⟨⟨Z913,(R (R Z5030 u15 15) u79 79),Z913,Z913⟩,⟨(R u53 Z1883 53),Z6318,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2781 117),(R (R Z7843 u46 46) u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4114 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1197 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2089 57),(R (R Z6692 u46 46) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z371 68),Z4604,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1407 32),(R (R Z5772 u106 106) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z7132 u30 30),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3351⟩,⟨⟨Z644,(R (R Z4968 u15 15) u79 79),Z644,Z644⟩,⟨Z1738,Z6082,Z1738,Z1738⟩,⟨Z2680,(R Z7476 u111 111),Z2680,Z2680⟩,Z3615⟩,⟨⟨(R u4 Z980 4),(R (R Z5047 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),Z6402,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2819 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R Z5155 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1976,(R Z6493 u30 30),Z1976,Z1976⟩,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z208 65),(R Z4206 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5548 u106 106) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,(R Z6819 u30 30),Z2212,Z2212⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4698 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,Z5827,Z1495,Z1495⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7333 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3425⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z5001 u15 15) u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1814,Z6182,Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7673,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3947 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1110,(R (R Z5201 u87 87) u112 112),Z1110,Z1110⟩,⟨(R Z2025 u111 111),(R (R Z6554 u30 30) u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z275 u78 78),Z4290,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1334,(R Z5688 u112 112),Z1334,Z1334⟩,⟨Z2248,(R Z6879 u46 46),Z2248,Z2248⟩,(R u128 Z3196 128)⟩,⟨⟨(R u91 Z529 91),(R (R Z4919 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1562 32),Z5962,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,(R Z7401 u30 30),Z2582,Z2582⟩,Z3505⟩,⟨⟨Z879,(R (R (R Z5017 u15 15) u79 79) u106 106),Z879,Z879⟩,⟨(R u68 Z1853 68),Z6266,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R (R Z7756 u30 30) u111 111),Z2753,Z2753⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4088 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1135,(R (R Z5296 u87 87) u112 112),Z1135,Z1135⟩,⟨Z2062,(R Z6642 u111 111),Z2062,Z2062⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z340 4),Z4520,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1379 91),(R Z5737 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2320 u46 46),Z7077,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 (R (R (R Z3313 u96 96) u112 112) u124 124) 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z4938 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1698 65),Z6030,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,(R Z7447 u30 30),Z2647,Z2647⟩,Z3570⟩,⟨⟨Z917,(R (R Z5034 u15 15) u79 79),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z6334 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4122 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1221,Z5392,Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z6725,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z378 68),(R Z4612 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1422 91),Z5795,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2402,(R Z7155 u111 111),Z2402,Z2402⟩,Z3357⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4972 u15 15) u79 79) u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1761,Z6102,Z1761,Z1761⟩,⟨Z2692,(R Z7484 u46 46),Z2692,Z2692⟩,Z3619⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,(R u117 Z2833 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z5166,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R Z6518 u46 46),Z1982,Z1982⟩,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z218 65),(R (R Z4226 u87 87) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5566 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z6835 u46 46),Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u14 Z459 14),(R (R Z4905 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1499,(R Z5839 u112 112),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7356 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3451⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R Z5005 u15 15) u79 79) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),Z6202,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z7679 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z5251 u87 87) u112 112),Z1116,Z1116⟩,⟨(R Z2029 u111 111),(R Z6562 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z280 u78 78),Z4310,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1338,(R (R Z5710 u106 106) u112 112),Z1338,Z1338⟩,⟨Z2266,Z6935,Z2266,Z2266⟩,(R u128 Z3200 128)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1611 32),Z5982,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2601,(R Z7419 u46 46),Z2601,Z2601⟩,Z3530⟩,⟨⟨Z888,(R (R Z5021 u15 15) u79 79),Z888,Z888⟩,⟨(R u68 Z1860 68),(R Z6280 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z7782,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4096 u15 15) u79 79) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5332,Z1153,Z1153⟩,⟨(R Z2077 u112 112),(R Z6660 u46 46),(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z347 4),(R (R Z4562 u106 106) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1387 91),(R (R Z5754 u106 106) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z7112,Z2339,Z2339⟩,Z3317⟩,⟨⟨(R u68 Z587 68),(R (R Z4943 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨Z2661,Z7456,Z2661,Z2661⟩,Z3589⟩,⟨⟨(R Z943 u27 27),(R (R (R Z5038 u15 15) u79 79) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1909 117),Z6350,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2789 117),Z3782⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4158,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u87 87),(R Z5399 u112 112),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2140,(R Z6760 u46 46),Z2140,Z2140⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z392 1),(R Z4640 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5801 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,(R (R Z7167 u46 46) u111 111),Z2407,Z2407⟩,Z3382⟩,⟨⟨(R u14 Z653 14),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1765,Z6122,Z1765,Z1765⟩,⟨(R Z2713 u124 124),(R Z7633 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3635⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5055 u15 15) u79 79) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6450,Z1962,Z1962⟩,(R u117 Z2844 117),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R Z5070 u87 87) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z6466,Z1968,Z1968⟩,(R Z2881 u64 64)⟩,⟨⟨Z175,Z4166,Z175,Z175⟩,⟨(R u57 Z1242 57),Z5404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u46 46),Z6787,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4662 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z5808 u124 124),Z1475,Z1475⟩,⟨Z2418,(R Z7228 u30 30),Z2418,Z2418⟩,Z3390⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z4993 u15 15) u79 79),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1790,Z6142,Z1790,Z1790⟩,⟨(R Z2718 u124 124),(R Z7645 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5176 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1998,(R Z6541 u30 30),Z1998,Z1998⟩,(R u57 Z2918 57)⟩,⟨⟨(R u14 Z237 14),(R (R Z4243 u87 87) u124 124),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1316,Z5658,Z1316,Z1316⟩,⟨(R Z2238 u111 111),(R (R Z6845 u30 30) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4912 u15 15) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5851 u112 112) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7373 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨(R u65 Z843 65),(R (R Z5010 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),Z6234,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R Z7708 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4068 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1123,(R (R Z5275 u87 87) u106 106),Z1123,Z1123⟩,⟨Z2039,Z6610,Z2039,Z2039⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4406,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u91 Z1372 91),Z5723,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7025,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4930 u15 15) u79 79) u87 87) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6002,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2609,(R Z7431 u111 111),Z2609,Z2609⟩,Z3539⟩,⟨⟨Z905,(R (R Z5027 u15 15) u79 79),Z905,Z905⟩,⟨Z1871,Z6306,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z7833 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4108 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1187 32),(R Z5366 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2082 u112 112),(R Z6678 u111 111),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z365 68),(R Z4596 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1392 91),(R (R Z5761 u106 106) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2347 u111 111),Z7126,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3337⟩,⟨⟨Z599,(R (R Z4950 u15 15) u79 79),Z599,Z599⟩,⟨Z1734,Z6070,Z1734,Z1734⟩,⟨Z2670,(R Z7470 u46 46),Z2670,Z2670⟩,Z3596⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,(R Z6386 u46 46),Z1919,Z1919⟩,(R u53 Z2810 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z5107,Z1023,Z1023⟩,⟨Z1973,(R Z6478 u46 46),Z1973,Z1973⟩,(R u128 Z2893 128)⟩,⟨⟨(R u65 Z202 65),Z4186,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),(R Z5412 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z6802 u46 46),Z2198,Z2198⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4682 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R Z5818 u112 112),Z1485,Z1485⟩,⟨Z2463,(R Z7303 u46 46),Z2463,Z2463⟩,Z3420⟩,⟨⟨(R u14 Z771 14),(R (R Z4998 u15 15) u79 79),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1803,(R Z6158 u111 111),Z1803,Z1803⟩,⟨(R u53 Z2725 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5192,Z1105,Z1105⟩,⟨Z2010,(R Z6549 u30 30),Z2010,Z2010⟩,(R u57 Z2926 57)⟩,⟨⟨Z251,Z4270,Z251,Z251⟩,⟨Z1329,(R Z5680 u112 112),Z1329,Z1329⟩,⟨Z2242,(R Z6870 u46 46),Z2242,Z2242⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4916 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1553,(R Z5914 u30 30),Z1553,Z1553⟩,⟨Z2572,(R (R Z7392 u46 46) u111 111),Z2572,Z2572⟩,Z3500⟩,⟨⟨Z864,(R (R (R (R Z5014 u15 15) u79 79) u106 106) u112 112),Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z6253 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z7743 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4080 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R Z5288 u87 87),Z1127,Z1127⟩,⟨Z2055,Z6630,Z2055,Z2055⟩,(R u121 Z2944 121)⟩,⟨⟨Z334,(R Z4485 u112 112),Z334,Z334⟩,⟨(R u91 Z1376 91),Z5731,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2316 u46 46),(R Z7064 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4934 u15 15) u79 79) u87 87) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),(R Z6016 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7440 u46 46),Z2634,Z2634⟩,Z3564⟩,⟨⟨Z914,(R (R Z5031 u15 15) u79 79),Z914,Z914⟩,⟨(R u53 Z1885 53),Z6322,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2782 117),Z3761⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4116 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1198,(R Z5383 u112 112),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z6694 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u68 Z372 68),Z4608,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1409,(R (R Z5773 u106 106) u112 112),Z1409,Z1409⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z7133 u30 30) u46 46),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3352⟩,⟨⟨Z645,(R (R (R Z4969 u15 15) u79 79) u106 106),Z645,Z645⟩,⟨Z1741,(R Z6086 u46 46),Z1741,Z1741⟩,⟨Z2681,(R Z7479 u46 46),Z2681,Z2681⟩,Z3616⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1948 u46 46),Z6406,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2820 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R Z5158 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R Z6494 u30 30),Z1977,Z1977⟩,(R u128 Z2902 128)⟩,⟨⟨(R u65 Z212 65),(R (R Z4214 u87 87) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5552 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2217,(R Z6825 u46 46),Z2217,Z2217⟩,(R Z3078 u64 64)⟩,⟨⟨Z436,(R Z4722 u124 124),Z436,Z436⟩,⟨Z1496,Z5831,Z1496,Z1496⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7339 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3427⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z5002 u15 15) u79 79) u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1815,Z6186,Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z7674 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4049 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,(R Z5204 u87 87),Z1113,Z1113⟩,⟨Z2026,(R (R Z6557 u30 30) u111 111),Z2026,Z2026⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z276 u78 78),Z4298,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1335,(R Z5689 u112 112),Z1335,Z1335⟩,⟨Z2254,(R Z6898 u111 111),Z2254,Z2254⟩,(R u128 Z3197 128)⟩,⟨⟨(R u91 Z535 91),(R (R Z4920 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨Z2585,(R Z7407 u46 46),Z2585,Z2585⟩,Z3506⟩,⟨⟨Z882,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6270,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R (R Z7759 u30 30) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4091 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1137,(R (R Z5297 u87 87) u112 112),Z1137,Z1137⟩,⟨Z2066,Z6646,Z2066,Z2066⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z341 4),(R Z4542 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1381 91),(R Z5740 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2326,(R Z7078 u46 46),Z2326,Z2326⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4940 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R Z7448 u30 30),Z2648,Z2648⟩,Z3581⟩,⟨⟨(R Z938 u27 27),(R (R Z5035 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),(R Z6336 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2786 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1224,Z5393,Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z6736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z379 68),Z4632,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1423 91),(R Z5796 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,(R Z7159 u46 46),Z2403,Z2403⟩,Z3359⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4973 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),Z6106,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2693,(R Z7502 u30 30),Z2693,Z2693⟩,Z3620⟩,⟨⟨(R u4 Z989 4),(R (R Z5052 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,(R u117 Z2834 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z5168,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6526,Z1984,Z1984⟩,Z2908⟩,⟨⟨(R u65 Z219 65),(R Z4230 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,(R Z5567 u112 112),Z1288,Z1288⟩,⟨Z2225,Z6837,Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z464,(R (R Z4907 u15 15) u79 79),Z464,Z464⟩,⟨Z1531,(R Z5841 u112 112),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7357 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3456⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5006 u15 15) u79 79),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1825 4),Z6206,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R (R Z7682 u46 46) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4054 u15 15) u79 79) u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,(R (R Z5261 u87 87) u112 112),Z1117,Z1117⟩,⟨Z2030,Z6570,Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨Z1339,Z5717,Z1339,Z1339⟩,⟨Z2267,Z6940,Z2267,Z2267⟩,Z3209⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1612 32),Z5986,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2602,(R Z7424 u30 30),Z2602,Z2602⟩,Z3531⟩,⟨⟨Z890,(R (R (R Z5022 u15 15) u79 79) u112 112),Z890,Z890⟩,⟨(R u68 Z1862 68),Z6286,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7787 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4098 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,(R Z5333 u112 112),Z1155,Z1155⟩,⟨(R Z2078 u112 112),(R Z6662 u111 111),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4563 u106 106) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1388 91),(R Z5755 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2342 u111 111),(R Z7114 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3319⟩,⟨⟨(R u68 Z589 68),(R (R Z4944 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1718,Z6054,Z1718,Z1718⟩,⟨Z2665,(R Z7457 u46 46),Z2665,Z2665⟩,Z3591⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z5039 u15 15) u79 79) u112 112) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1911 117),Z6354,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2806,Z3784⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4160,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5400 u112 112) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2151,(R Z6769 u30 30),Z2151,Z2151⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z395 1),(R Z4649 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1470 u30 30),Z5802,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,(R Z7168 u46 46),Z2409,Z2409⟩,Z3384⟩,⟨⟨(R u14 Z654 14),(R (R Z4977 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1782,Z6126,Z1782,Z1782⟩,⟨(R Z2714 u124 124),(R Z7639 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3637⟩,⟨⟨(R u68 Z1004 68),(R Z5057 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z6453 u30 30),Z1963,Z1963⟩,(R u117 Z2846 117),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),Z5080,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6470,Z1970,Z1970⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z176 1),Z4174,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1253 57),(R Z5405 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z6788,Z2189,Z2189⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z421 65),(R Z4670 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,(R Z5815 u124 124),Z1476,Z1476⟩,⟨(R Z2423 u15 15),Z7295,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3412⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4994 u15 15) u79 79),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1791,Z6146,Z1791,Z1791⟩,⟨(R u53 Z2721 53),(R Z7646 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z5177 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2001,(R Z6542 u30 30),Z2001,Z2001⟩,(R u57 Z2920 57)⟩,⟨⟨(R u14 Z242 14),(R Z4250 u87 87),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1325,Z5661,Z1325,Z1325⟩,⟨Z2239,(R Z6852 u46 46),Z2239,Z2239⟩,Z3158⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4913 u15 15) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5852 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7379 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3493⟩,⟨⟨(R u65 Z845 65),(R (R Z5011 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z6238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z7723 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4076 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1124,(R (R Z5278 u87 87) u112 112),Z1124,Z1124⟩,⟨Z2044,(R Z6614 u46 46),Z2044,Z2044⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z329 u79 79),(R Z4410 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1373 91),Z5724,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7028 u111 111),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4931 u15 15) u79 79) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6006,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z7434 u30 30),Z2611,Z2611⟩,Z3540⟩,⟨⟨Z908,(R (R Z5028 u15 15) u79 79),Z908,Z908⟩,⟨(R u53 Z1874 53),(R Z6309 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z7834 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1190 32),(R Z5373 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z366 68),Z4600,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1393 91),(R (R Z5768 u106 106) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z7128 u30 30),Z2382,Z2382⟩,Z3339⟩,⟨⟨(R u14 Z607 14),(R (R Z4951 u15 15) u79 79),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1735,Z6074,Z1735,Z1735⟩,⟨Z2671,(R Z7471 u111 111),Z2671,Z2671⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R (R Z5045 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z6390 u111 111),Z1924,Z1924⟩,(R u53 Z2817 53),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R Z5108 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z6482 u111 111),Z1974,Z1974⟩,(R u128 Z2894 128)⟩,⟨⟨(R u65 Z206 65),(R Z4190 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),(R Z5525 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z6814 u46 46),Z2207,Z2207⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4683 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R Z5819 u112 112),Z1487,Z1487⟩,⟨Z2472,(R Z7316 u46 46),Z2472,Z2472⟩,Z3422⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1808,Z6162,Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z7650 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z5198 u87 87) u106 106),Z1107,Z1107⟩,⟨Z2013,(R Z6550 u30 30),Z2013,Z2013⟩,(R u57 Z2927 57)⟩,⟨⟨Z264,(R Z4274 u106 106),Z264,Z264⟩,⟨Z1330,Z5682,Z1330,Z1330⟩,⟨Z2243,(R Z6874 u46 46),Z2243,Z2243⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u91 Z522 91),(R (R Z4917 u15 15) u79 79),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u32 Z1555 32),Z5954,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,(R Z7393 u46 46),Z2576,Z2576⟩,Z3501⟩,⟨⟨Z873,(R (R (R Z5015 u15 15) u79 79) u106 106),Z873,Z873⟩,⟨(R u68 Z1848 68),(R Z6254 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R (R Z7744 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,(R (R Z5292 u87 87) u112 112),Z1128,Z1128⟩,⟨Z2056,Z6634,Z2056,Z2056⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z335 4),(R Z4487 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1377 91),(R Z5732 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2318 u46 46),Z7070,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1692 65),(R Z6018 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3566⟩,⟨⟨Z915,(R (R Z5032 u15 15) u79 79),Z915,Z915⟩,⟨(R u53 Z1887 53),Z6326,(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2783 117),Z3762⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4118 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1202 32),(R Z5387 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z6702 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2999⟩,⟨⟨(R u68 Z373 68),(R Z4609 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1413 32),(R (R Z5787 u106 106) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2398 u78 78) u112 112),(R (R Z7134 u30 30) u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3353⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4970 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1744,(R Z6090 u111 111),Z1744,Z1744⟩,⟨Z2689,(R Z7480 u111 111),Z2689,Z2689⟩,Z3617⟩,⟨⟨(R u4 Z984 4),(R (R Z5049 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),(R Z6409 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2821 53),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),Z5161,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1979,Z6502,Z1979,Z1979⟩,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z213 65),(R Z4218 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5559 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2219,Z6831,Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z440,(R Z4726 u124 124),Z440,Z440⟩,⟨Z1497,(R Z5836 u124 124),Z1497,Z1497⟩,⟨(R Z2479 u64 64),(R Z7349 u46 46),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3428⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5003 u15 15) u79 79),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1817,(R Z6193 u30 30),Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z7675 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4050 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R Z5225 u87 87) u106 106),Z1114,Z1114⟩,⟨(R Z2027 u111 111),(R (R Z6558 u30 30) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2931 121)⟩,⟨⟨Z277,(R Z4302 u124 124),Z277,Z277⟩,⟨Z1336,(R Z5692 u112 112),Z1336,Z1336⟩,⟨Z2259,Z6933,Z2259,Z2259⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4921 u15 15) u79 79) u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1592 91),Z5974,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2599,(R Z7408 u111 111),Z2599,Z2599⟩,Z3527⟩,⟨⟨Z885,(R (R (R Z5019 u15 15) u79 79) u106 106),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6274,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R (R Z7760 u30 30) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4092 u15 15) u79 79),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1146,(R (R Z5300 u87 87) u124 124),Z1146,Z1146⟩,⟨Z2068,Z6654,Z2068,Z2068⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z345 4),(R Z4554 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1384 91),(R Z5744 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2328,Z7084,Z2328,Z2328⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u124 124) 128)⟩,⟨⟨(R u68 Z583 68),(R (R Z4941 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1703 65),Z6042,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R (R Z7449 u30 30) u46 46),Z2649,Z2649⟩,Z3585⟩,⟨⟨Z940,(R (R (R Z5036 u15 15) u79 79) u112 112),Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z6338 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2787 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4134,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5397 u112 112),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z6738 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3010 57)⟩,⟨⟨Z387,Z4636,Z387,Z387⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5797 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2404,(R Z7160 u111 111),Z2404,Z2404⟩,Z3373⟩,⟨⟨(R Z650 u78 78),(R (R Z4974 u15 15) u79 79),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1763 u106 106),Z6110,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2699,Z7503,Z2699,Z2699⟩,Z3632⟩,⟨⟨(R u4 Z990 4),(R (R Z5053 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,(R Z6434 u46 46),Z1959,Z1959⟩,(R u117 Z2835 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u87 87),Z5171,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1986,(R Z6533 u30 30),Z1986,Z1986⟩,(R u57 Z2914 57)⟩,⟨⟨Z225,(R Z4238 u87 87),Z225,Z225⟩,⟨Z1302,(R Z5568 u112 112),Z1302,Z1302⟩,⟨Z2230,(R Z6839 u30 30),Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z487 u78 78),(R (R Z4909 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1533,(R Z5842 u112 112),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7358 u30 30) u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3458⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5007 u15 15) u79 79),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1827 4),Z6214,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z7692 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4056 u15 15) u79 79) u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1119,(R Z5263 u87 87),Z1119,Z1119⟩,⟨Z2032,(R Z6586 u46 46),Z2032,Z2032⟩,(R u121 Z2936 121)⟩,⟨⟨Z291,(R Z4382 u106 106),Z291,Z291⟩,⟨Z1340,(R Z5718 u112 112),Z1340,Z1340⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6942 u46 46),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3211⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1614 32),(R Z5989 u30 30),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2606,Z7428,Z2606,Z2606⟩,Z3533⟩,⟨⟨Z895,(R (R Z5023 u15 15) u79 79),Z895,Z895⟩,⟨(R u68 Z1863 68),Z6294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7808 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4101 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1182,Z5355,Z1182,Z1182⟩,⟨Z2079,Z6666,Z2079,Z2079⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z352 4),(R Z4574 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1389 91),(R Z5756 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2344 u111 111),(R Z7118 u30 30),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3327⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4945 u15 15) u79 79) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1720,Z6058,Z1720,Z1720⟩,⟨Z2666,(R Z7458 u111 111),Z2666,Z2666⟩,Z3593⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1913 117),(R Z6361 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2807 53),Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4161 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5401 u112 112),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2157 u46 46),(R Z6775 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z398 1),(R Z4651 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),Z5803,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2412,(R Z7184 u46 46),Z2412,Z2412⟩,Z3385⟩,⟨⟨(R u14 Z657 14),(R (R Z4978 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1787,(R Z6129 u30 30),Z1787,Z1787⟩,⟨Z2715,Z7641,Z2715,Z2715⟩,Z3639⟩,⟨⟨(R u68 Z1006 68),(R Z5064 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z6454 u30 30),Z1965,Z1965⟩,Z2859,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26854 ok26854)
