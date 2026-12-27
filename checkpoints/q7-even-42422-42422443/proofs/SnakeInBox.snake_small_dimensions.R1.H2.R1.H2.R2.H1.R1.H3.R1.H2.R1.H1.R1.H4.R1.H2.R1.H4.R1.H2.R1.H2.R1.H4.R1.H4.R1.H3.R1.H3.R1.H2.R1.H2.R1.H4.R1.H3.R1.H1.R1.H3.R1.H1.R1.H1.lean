import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28999 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 1135033562417643578) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 675618015336906766) (lf 125907840344261) (lf 125907840344261)) (node (lf 811083) (lf 122056528855072) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3506535) (lf 1812045835) (lf 1812045835)) (node (lf 12416589993) (lf 1044959917515800588) (lf 12416589993) (lf 12416589993)) (node (lf 112713566560397) (lf 140747018567694) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 882806688208945208) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 1080966174210916410) (lf 1812111379) (lf 1812111379)) (node (lf 3288719401) (lf 1022425978070679588) (lf 3288719401) (lf 3288719401)) (node (lf 122609976631447) (lf 6789149499130388987926) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 17181687896) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 138549068939294) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639465) (lf 5903597691702104670220) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076771388835266596) (lf 1153018271965249562) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 1157564759124410608))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1144052857508446284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963880284776317062) (lf 720654011610693646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056363) (lf 999895885439959078) (lf 2056363) (lf 2056363))) (node (node (lf 1207006482650996740) (lf 3539315) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11879669925) (lf 140754333843470) (lf 11879669925) (lf 11879669925)) (node (lf 1712209) (lf 999890386673778708) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 1044943977818423366) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 16912072709) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1022431476434206768) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 828744800982728726) (lf 1794139) (lf 1794139)) (lf 141303956283577)) (node (node (lf 10805797013) (lf 8855247898978539700270) (lf 10805797013) (lf 10805797013)) (node (lf 1414197357163462698) (lf 675616915825278988) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 131407143297191) (lf 1153049058291286042) (lf 131407143297191) (lf 131407143297191)) (lf 3178765))) (node (node (node (lf 188423) (lf 3260753) (lf 188423) (lf 188423)) (node (lf 10846892702916925472774) (lf 1144052858179534934) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 999895883829346318) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 140748629147686) (lf 1941709) (lf 1941709))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062946280492531852) (lf 1022431474689376278) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16174948553) (lf 891794095985967124) (lf 16174948553) (lf 16174948553)) (node (lf 2023651) (lf 114361960726608) (lf 2023651) (lf 2023651))) (node (node (lf 10256777027746147745798) (lf 1080989262411497477) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11363716797751741530132) (lf 124808529936464) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070935) (lf 7674728322658879438870) (lf 14967070935) (lf 14967070935)) (lf 2056379)) (node (node (lf 1302559) (lf 7527109350565335220276) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1153018271025725452) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 828750298272432160) (lf 62129454227497) (lf 62129454227497)) (lf 3162391))) (node (node (node (lf 598057) (lf 3539291) (lf 598057) (lf 598057)) (node (lf 3288670247) (lf 1144052859253276774) (lf 3288670247) (lf 3288670247)) (node (lf 981896882577490058) (lf 104463134851086) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114718383) (lf 1153030368069730352) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155279) (lf 1022418281220735008) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569923) (lf 7674539171474529533974) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 122059078959174) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 138555109081095) (lf 5972893717) (lf 5972893717)) (node (lf 12819308695) (lf 124808529117264) (lf 12819308695) (lf 12819308695)) (node (lf 140752388227232) (lf 122055857766422) (lf 140752388227232) (lf 140752388227232)) (lf 140203773386943)) (node (node (lf 122606352326799) (lf 1135039059573211188) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 140752387670028) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 882793493800976416) (lf 136904835899561) (lf 136904835899561)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 138552155947084) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 855768601125404686) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1153049058693939232) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 3959808043) (lf 1022401787338113038) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697860) (lf 6493929535256949604372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057660081) (lf 1153035866164822072) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422773267) (lf 112159246368844) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914795094032) (lf 140752723410980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 999917328870719638) (lf 999890386807996438) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089207) (lf 140753059430504) (lf 2089207) (lf 2089207))) (node (node (lf 10671579283) (lf 8486529181489698734110) (lf 10671579283) (lf 10671579283)) (node (lf 8120639529) (lf 1152999579327774732) (lf 8120639529) (lf 8120639529)) (node (lf 130307497435301) (lf 104463940124698) (lf 130307497435301) (lf 130307497435301)) (lf 3293443))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 10773348921001831055364) (lf 138553766740046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 8560027918612425900046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584194661) (lf 122058408509478) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 3424633) (lf 1187981) (lf 1187981)) (node (lf 12684976269) (lf 1022418280415428628) (lf 12684976269) (lf 12684976269)) (node (lf 62127843434513) (lf 792714904183635988) (lf 62127843434513) (lf 62127843434513)) (node (lf 974931) (lf 1044949475376562256) (lf 974931) (lf 974931))) (node (node (lf 1243022086067363844) (lf 981902375571374166) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12148170915) (lf 140752723509296) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388745191374922) (lf 104466222333974) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 9445854497302812360888)) (node (node (lf 12684845205) (lf 1035923578652573742) (lf 12684845205) (lf 12684845205)) (node (lf 11585104749883086422042) (lf 855768600991186956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076843046387410583718) (lf 7305658338692754096160) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326221))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 1135039062123348058) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638077641) (lf 828740402936217614) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 1153022671488221232) (lf 7584211023) (lf 7584211023))) (node (node (lf 711647915559436422) (lf 783713205641134110) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1433647) (lf 1044959918186889238) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 999913476418306068) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 14899724376) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 138553767026788) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 17181728956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038111) (lf 891795195497594902) (lf 14967038111) (lf 14967038111)) (lf 1139548161054703804)) (node (node (lf 17044242358287) (lf 1135019268363616308) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 140750105968652) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 104466222415904) (lf 132506789404901) (lf 132506789404901)) (lf 3293463))) (node (node (node (lf 1384583) (lf 3277149) (lf 1384583) (lf 1384583)) (node (lf 3825541157) (lf 1022395190134030348) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1153029266276384782) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 140749300236336) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 1080959577141149742) (lf 10805715087) (lf 10805715087)) (node (lf 96218744414351) (lf 1022431475360464928) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376283332) (lf 1153006177068728342) (lf 16376283332) (lf 16376283332)) (node (lf 16980549813) (lf 1044957172629045318) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 139654889193479) (lf 10268893333) (lf 10268893333)) (node (lf 12819259543) (lf 1130531063778312272) (lf 12819259543) (lf 12819259543)) (node (lf 811075) (lf 140752387751958) (lf 811075) (lf 811075)) (lf 9445881521099197104318)) (node (node (lf 105014032031887) (lf 1135019268766269498) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 6493920524759159963662) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052579048063144) (lf 891800693055733792) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319057) (lf 8486529206778466173004) (lf 1319057) (lf 1319057)) (node (lf 56630151012419) (lf 693632414114856974) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941675) (lf 1153018272636338212) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 1400995) (lf 1022418280012775438) (lf 1400995) (lf 1400995)) (node (lf 1062962225558880396) (lf 8559964871516177481748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419117745) (lf 1153049060304551992) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 138552156414028) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 1022425978204897318) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882121) (lf 855780696290361366) (lf 66526426882121) (lf 66526426882121)) (lf 66527500640313)) (node (node (lf 12550627475) (lf 1135033560538595358) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 7305577262904345001996) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 999907979262738458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567))) (node (node (node (lf 303109) (lf 3408207) (lf 303109) (lf 303109)) (node (lf 12148056227) (lf 138555109081166) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 999890386271125518) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 1044939578295517222) (lf 16980517101) (lf 16980517101))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685025421) (lf 1044959918052671508) (lf 12685025421) (lf 12685025421)) (node (lf 101553901283135817486237712) (lf 936852086518841364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 17181409372) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 138552827101189) (lf 12147925139) (lf 12147925139)) (node (lf 1466515) (lf 1022431476971077688) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 140750106050582) (lf 122610245066907) (lf 122610245066907)) (lf 1153058410180968632)) (node (node (lf 12684894349) (lf 8855419035764380090414) (lf 12684894349) (lf 12684894349)) (node (lf 9224227823600260169882) (lf 720652912099065868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500755045) (lf 1153012774809681952) (lf 66527500755045) (lf 66527500755045)) (lf 3260687))) (node (node (node (lf 204807) (lf 3277145) (lf 204807) (lf 204807)) (node (lf 15503532199) (lf 9371981942711529554020) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 104466222268430) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 122058408591408) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 1035914784774340638) (lf 1187857) (lf 1187857)) (node (lf 11142328842871013425166) (lf 1022418280818081818) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6107586579) (lf 1044916484390453268) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 17181425756) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 138553900974085) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 15235268700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144036915530088606) (lf 1153030366324899862) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 210015244730486)) (node (node (lf 1288046537603203086) (lf 1135024765921837108) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 140200551768223) (lf 7674737324360576057356) (lf 140200551768223) (lf 140200551768223)) (node (lf 132506789404873) (lf 140750106132512) (lf 132506789404873) (lf 132506789404873)) (lf 3490079))) (node (node (node (lf 1384593) (lf 3375461) (lf 1384593) (lf 1384593)) (node (lf 7046897705) (lf 1022407284762116108) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 1153030365788028942) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312604388730732592) (lf 936852088934760504) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 98965106835508) (lf 11879456909) (lf 11879456909)) (node (lf 131404458745999) (lf 137999447457824) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154513055892) (lf 7231844335302459260950) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523817079) (lf 122059750047824) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 8043564129339985739806) (lf 12416393365) (lf 12416393365)) (node (lf 16577257623) (lf 127558583386200) (lf 16577257623) (lf 16577257623)) (node (lf 1859779) (lf 7674566195271317061658) (lf 1859779) (lf 1859779)) (lf 17249067261)) (node (node (lf 122606218043535) (lf 8855401027962940342330) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 1153002877996924942) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9150666052578913616040) (lf 936836689329520672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 9150621000632472748108) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 6789122473134578204686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 104464611246116) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 124804099932174) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551622) (lf 999887088138846228) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445818464107209818288) (lf 12752224348) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 131950321729614) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026295952) (lf 140752723427366) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1549304248486510616) (lf 1153018271696814102) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 13872496543862660726840)) (node (node (lf 14698373275) (lf 1135043456143392798) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280873) (lf 8559955859918876213260) (lf 136901614280873) (lf 136901614280873)) (node (lf 108203214782563847118798886) (lf 1044919782925336602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227913))) (node (node (node (lf 1351813) (lf 3539279) (lf 1351813) (lf 1351813)) (node (lf 15369412773) (lf 1135032464785047638) (lf 15369412773) (lf 15369412773)) (node (lf 5973352521) (lf 855780695753490446) (lf 5973352521) (lf 5973352521)) (node (lf 15906676941) (lf 8560226090190170095654) (lf 15906676941) (lf 15906676941))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15906152589) (lf 1022408384944848918) (lf 15906152589) (lf 15906152589)) (node (lf 132505178579145) (lf 140750106034196) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 108864402587718) (lf 2007267) (lf 2007267))) (node (node (lf 1482901) (lf 138553095569413) (lf 1482901) (lf 1482901)) (node (lf 31339638579237) (lf 1044959920468590648) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331803290) (lf 104463671722006) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1007675)) (node (node (lf 103364831690900) (lf 1135039059170557998) (lf 103364831690900) (lf 103364831690900)) (node (lf 16980091067) (lf 7674638245168773726220) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755017) (lf 999895885037305888) (lf 66527500755017) (lf 66527500755017)) (lf 3195157))) (node (node (node (lf 335889) (lf 3391835) (lf 335889) (lf 335889)) (node (lf 15503581351) (lf 1144052859119059044) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 882809990099271694) (lf 14698520779) (lf 14698520779)) (node (lf 17114734831) (lf 122058542809136) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 138549068546055) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510351) (lf 1044959918455324698) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 1153049057888632852) (lf 1728659) (lf 1728659)) (node (lf 8121131061) (lf 936857580050448454) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410071) (lf 138554572144647) (lf 3825410071) (lf 3825410071)) (node (lf 12819308723) (lf 124807858028614) (lf 12819308723) (lf 12819308723)) (node (lf 17248690337) (lf 8560226081394077073430) (lf 17248690337) (lf 17248690337)) (lf 141304358887647)) (node (node (lf 122606352326811) (lf 9371972909123995729972) (lf 122606352326811) (lf 122606352326811)) (node (lf 21475295264) (lf 936825694213242892) (lf 21475295264) (lf 21475295264)) (node (lf 136905372803301) (lf 104464342810656) (lf 136905372803301) (lf 136905372803301)) (lf 3244321))) (node (node (node (lf 1646761) (lf 3359079) (lf 1646761) (lf 1646761)) (node (lf 15637749927) (lf 124807321583628) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 78071500308494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363537) (lf 104465953423416) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14027202705) (lf 138550545121285) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 140754333990944) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788998) (lf 720658409925640214) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 1044957173300133968) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673615379) (lf 8855274911780210950174) (lf 32437673615379) (lf 32437673615379)) (node (lf 1107986675349635222) (lf 17181925468) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076773038304280644) (lf 8560027925209495666714) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751857)) (node (node (lf 8191075032088930599054) (lf 1135026965347778618) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490495683) (lf 855766402102116366) (lf 13490495683) (lf 13490495683)) (node (lf 892971) (lf 87967104958496) (lf 892971) (lf 892971)) (lf 3522863))))) (node (node (node (node (node (lf 155655) (lf 3391797) (lf 155655) (lf 155655)) (node (lf 2214846489) (lf 1135039059975864378) (lf 2214846489) (lf 2214846489)) (node (lf 15369576645) (lf 675618015605342222) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 140748226527264) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3359083) (lf 1812062219) (lf 1812062219)) (node (lf 15637815465) (lf 140752723214348) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323589) (lf 1044957168870948878) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 999907981276004408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5570207763) (lf 138550947823621) (lf 5570207763) (lf 5570207763)) (node (lf 7583703087) (lf 1022431475628900388) (lf 7583703087) (lf 7583703087)) (node (lf 122609976533143) (lf 7305658333195195957270) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 140753058463832) (lf 2040055) (lf 2040055))) (node (node (lf 50031738707987) (lf 1135024764445442078) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639449) (lf 6493893502061884063756) (lf 3825639449) (lf 3825639449)) (node (lf 130307766132933) (lf 1153022670011826202) (lf 130307766132933) (lf 130307766132933)) (lf 3162371))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 138552827101262) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 720654011879129102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1663147) (lf 1153018272770555942) (lf 1663147) (lf 1663147))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 12685025451) (lf 1022399588717477908) (lf 12685025451) (lf 12685025451)) (node (lf 62127843434573) (lf 8560036929110215540756) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 140750777450566) (lf 958547) (lf 958547))) (node (node (lf 1243006692703223812) (lf 16912072711) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3959840787) (lf 124806381633584) (lf 3959840787) (lf 3959840787)) (node (lf 51133398278171) (lf 999900282412793878) (lf 51133398278171) (lf 51133398278171)) (lf 136905641238713)) (node (node (lf 10805797005) (lf 1135006073821233198) (lf 10805797005) (lf 10805797005)) (node (lf 1414197357163462682) (lf 675616916093714444) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 9076870068535266394310) (lf 7305649331493499338784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1135032465053483098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1153018271159943182) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 1044926379995136038) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877965000844) (lf 124804636803094) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16174948497) (lf 999907978860085268) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 122059750883408) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044749778950) (lf 1080989263955099748) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11363716796102272647188) (lf 15235252312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17114587355) (lf 882787996511272982) (lf 17114587355) (lf 17114587355)) (lf 1153060609606975724)) (node (node (lf 18144022454295) (lf 8412553066105004310580) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 7231952416195958210572) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 828750298540867616) (lf 66527500738633) (lf 66527500738633)) (lf 3211543))) (node (node (node (lf 79791760605869320014184452) (lf 3178845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541159) (lf 1135043461646319728) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 122058542530574) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 999913478297354288) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 981880385338818606) (lf 5436088337) (lf 5436088337)) (node (lf 131404458762415) (lf 124807187529760) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 693636812161368086) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 1044943972181147718) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 138555109204088) (lf 3825475609) (lf 3825475609)) (node (lf 16577454265) (lf 138002668650576) (lf 16577454265) (lf 16577454265)) (node (lf 17181573280) (lf 1044917583902113814) (lf 17181573280) (lf 17181573280)) (lf 9445881521099734106334)) (node (node (lf 87421577519247) (lf 1135043457619787828) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 1153049057351761932) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803273) (lf 882793494069411872) (lf 136905372803273) (lf 136905372803273)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3359035) (lf 548875) (lf 548875)) (node (lf 10805829777) (lf 1135024767532449868) (lf 10805829777) (lf 10805829777)) (node (lf 47834058006599) (lf 7231817309306648477710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 6789149506826970382372) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 3959775267) (lf 1022405085873045518) (lf 3959775267) (lf 3959775267)) (node (lf 936861435992506508) (lf 7674521155976508391444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419314385) (lf 122058139435064) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 82814444134824463330082835) (lf 1080976068271767559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702697) (lf 1022413883576811558) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951382) (lf 1153012774138593302) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023655)) (node (node (lf 10671579275) (lf 9150611968144450551838) (lf 10671579275) (lf 10671579275)) (node (lf 8120639513) (lf 5534689831825006821388) (lf 8120639513) (lf 8120639513)) (node (lf 9003074085041039229124) (lf 104463940157466) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 138553900974158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1153011674090078222) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 140750106181670) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 12685025445) (lf 124807187431444) (lf 12685025445) (lf 12685025445)) (node (lf 62127843418185) (lf 792714904452071444) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 140751448539216) (lf 974899) (lf 974899))) (node (node (lf 10268876947) (lf 1035945571099918422) (lf 10268876947) (lf 10268876947)) (node (lf 12148170899) (lf 140754334122032) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388745191374874) (lf 936852086653059094) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1153058410315284664)) (node (node (lf 12684845197) (lf 138550142681134) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559963) (lf 1153006176397639692) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870067985174806694) (lf 747685504979615776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383))) (node (node (node (lf 1368199) (lf 3178841) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 1135043460169924698) (lf 11342766243) (lf 11342766243)) (node (lf 1663051) (lf 999900281875922958) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 891816092124102704) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 810734803405406238) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189316623) (lf 140754333909014) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151171) (lf 8560226080294565445652) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 17181425752) (lf 2056371) (lf 2056371))) (node (node (lf 10671546515) (lf 1080990361923141639) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 17181925564) (lf 103916265447573) (lf 103916265447573)) (node (lf 17114587295) (lf 891795195766030358) (lf 17114587295) (lf 17114587295)) (lf 2089087)) (node (node (lf 1288047087694594070) (lf 1080962874132250676) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 12819226783) (lf 104463000600588) (lf 12819226783) (lf 12819226783)) (node (lf 136904835916005) (lf 936852087324147744) (lf 136904835916005) (lf 136904835916005)) (lf 3326231))) (node (node (node (lf 1646727) (lf 3342685) (lf 1646727) (lf 1646727)) (node (lf 7046766629) (lf 1022399588180606988) (lf 7046766629) (lf 7046766629)) (node (lf 59929625501773) (lf 7674737325460087685134) (lf 59929625501773) (lf 59929625501773)) (node (lf 111225344864161882050265136) (lf 140749300269104) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879456911) (lf 138550142418949) (lf 11879456911) (lf 11879456911)) (node (lf 105015105904783) (lf 1130517866417356832) (lf 105015105904783) (lf 105015105904783)) (node (lf 14094467220) (lf 6789122477532624715798) (lf 14094467220) (lf 14094467220)) (node (lf 2007269) (lf 140752388145222) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 139654889267326) (lf 10805780631) (lf 10805780631)) (node (lf 12013854871) (lf 140754334384208) (lf 12013854871) (lf 12013854871)) (node (lf 811043) (lf 1153049058022850582) (lf 811043) (lf 811043)) (lf 9408965512754617893054)) (node (node (lf 122606218076303) (lf 1080966172667134010) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161633475) (lf 7674512145478718750734) (lf 14161633475) (lf 14161633475)) (node (lf 8855486620552901755048) (lf 999907979665391648) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1135032464113958988) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 999883789201260558) (lf 56630687883331) (lf 56630687883331)) (node (lf 1958115) (lf 103365099618340) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1532075) (lf 124807187382286) (lf 1532075) (lf 1532075)) (node (lf 1062963875027648652) (lf 7674539170375017906196) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107210014928) (lf 108864403374150) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161191059) (lf 117656804573262) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849681) (lf 1022431475763118118) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526426882073) (lf 792716003695263766) (lf 66526426882073) (lf 66526426882073)) (lf 13872496543863466164312)) (node (node (lf 14698111123) (lf 9371981904228622581790) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 7674512144379207122956) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 1153030366593335322) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 565253) (lf 3440975) (lf 565253) (lf 565253)) (node (lf 15369281699) (lf 139654889193550) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 1153012773601722382) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 140750240399398) (lf 16175177933) (lf 16175177933))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906349233) (lf 1130531059751780372) (lf 15906349233) (lf 15906349233)) (node (lf 12396716465226540187664) (lf 103364025843732) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 17181687996) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147957909) (lf 138552827502678) (lf 12147957909) (lf 12147957909)) (node (lf 12550824099) (lf 124806918504504) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 891817189890899990) (lf 122610245001371) (lf 122610245001371)) (lf 2056315)) (node (node (lf 12684796045) (lf 1135026964542472238) (lf 12684796045) (lf 12684796045)) (node (lf 12685107381) (lf 720652912367501324) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642343) (lf 855780696961450016) (lf 66528037642343) (lf 66528037642343)) (lf 3326223))) (node (node (node (lf 335879) (lf 3293529) (lf 335879) (lf 335879)) (node (lf 11745419427) (lf 1135039062794436708) (lf 11745419427) (lf 11745419427)) (node (lf 6107521091) (lf 103363623223310) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 1044938479454978096) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 1080950781048127518) (lf 1140973581) (lf 1140973581)) (node (lf 11142328842320922066958) (lf 1022425977399590938) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761491) (lf 1044916484390486036) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 17181687998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 138553901244518) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 16846143678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248805073) (lf 936831191771381782) (lf 17248805073) (lf 17248805073)) (lf 210015244730478)) (node (node (lf 88521357615255) (lf 8855419039062914973748) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 891789697939456012) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404841) (lf 891817190561988640) (lf 132506789404841) (lf 132506789404841)) (lf 3522847))) (node (node (node (lf 1646737) (lf 3391845) (lf 1646737) (lf 1646737)) (node (lf 11342766245) (lf 1022408384273760268) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 936826793724870670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363561) (lf 103366441795640) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14026940557) (lf 963869285364187188) (lf 14026940557) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 138003608764448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16376168596) (lf 7305631311597431685142) (lf 16376168596) (lf 16376168596)) (node (lf 8121147495) (lf 1044949469739286608) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 8486285987109820284958) (lf 12416458905) (lf 12416458905)) (node (lf 855785096216887446) (lf 17181925464) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1859747) (lf 720660608948895770) (lf 1859747) (lf 1859747)) (lf 141304358969585)) (node (node (lf 122608365592727) (lf 9150548933142830039098) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681079912863791333380) (lf 5903633721598635327502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909421) (lf 936836689597956128) (lf 909421) (lf 909421)) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 1135033563625603148) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 855771899660337166) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859787) (lf 1044939578161299492) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 3391859) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11745452171) (lf 137998239498254) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551566) (lf 8560009907512451268628) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445818464106941382832) (lf 14899724476) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013756563) (lf 131948912164871) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1022418282294476848) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 7305739397988488773654) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496542763149099064)) (node (node (lf 102815008776339) (lf 9372062969021915398174) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116994424494424216) (lf 6493929530858903093260) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563297027211302) (lf 122056126201882) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 1135033564296691798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 7231916388498450808846) (lf 7047094345) (lf 7047094345)) (node (lf 1941733) (lf 1153035864956862502) (lf 1941733) (lf 1941733))) (node (node (lf 81605370651179753903570950) (lf 3408255) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15906349197) (lf 1022418280549646358) (lf 15906349197) (lf 15906349197)) (node (lf 16174948557) (lf 104463537504276) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 122059079794758) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 138553095569415) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 140752723574840) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020317460381850) (lf 122058542596118) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072827)) (node (node (lf 103364831690892) (lf 1135043457217134638) (lf 103364831690892) (lf 103364831690892)) (node (lf 1548469) (lf 792710506137124876) (lf 1548469) (lf 1548469)) (node (lf 66527500754985) (lf 1153018272367902752) (lf 66527500754985) (lf 66527500754985)) (lf 3227925))) (node (node (node (lf 598033) (lf 3440987) (lf 598033) (lf 598033)) (node (lf 8486285992611741450374) (lf 1135039062928654438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 891817189354029070) (lf 13758980235) (lf 13758980235)) (node (lf 16175194287) (lf 1044939578966605872) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 138549069406238) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155303) (lf 1022407286104293408) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 855768601662275606) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 999913479773749318) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 138554572333168) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 1044959921408114758) (lf 12416606375) (lf 12416606375)) (node (lf 17181688016) (lf 1153035863883120662) (lf 17181688016) (lf 17181688016)) (lf 141304358887615)) (node (node (lf 88521357582479) (lf 8855473082258443518004) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475229728) (lf 8560226075896518934540) (lf 21475229728) (lf 21475229728)) (node (lf 132506789388489) (lf 122058542678048) (lf 132506789388489) (lf 132506789388489)) (lf 3277089))) (node (node (node (lf 7379454317793767374980) (lf 3408231) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653541) (lf 1022425976460066828) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 122055320862734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363505) (lf 122058542874680) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7674638256168252850316) (lf 138550545121287) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715618958) (lf 1022408385884373028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788950) (lf 999887088273063958) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 140752388227152) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859659795) (lf 9150422816960100646942) (lf 50029859659795) (lf 50029859659795)) (node (lf 1107989974287171734) (lf 17181925598) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 107598678076773038304280612) (lf 999890387076431898) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 17249050873)) (node (node (lf 8191210140627843104918) (lf 8855464078357723643962) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 7231799294908138962958) (lf 13758931139) (lf 13758931139)) (node (lf 909411) (lf 122056528822304) (lf 909411) (lf 909411)) (lf 3244337))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 2214846481) (lf 1135043458022441018) (lf 2214846481) (lf 2214846481)) (node (lf 15369609413) (lf 999881590177972238) (lf 15369609413) (lf 15369609413)) (node (lf 614443) (lf 1044957170078908448) (lf 614443) (lf 614443))) (node (node (lf 2885902347) (lf 3391851) (lf 2885902347) (lf 2885902347)) (node (lf 15637881001) (lf 140754333827084) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 140752387686414) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347153) (lf 1153030368606601272) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1812127763) (lf 138550947823623) (lf 1812127763) (lf 1812127763)) (node (lf 7583703081) (lf 124805576327204) (lf 7583703081) (lf 7583703081)) (node (lf 135804653068439) (lf 7674593214670058078230) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 17181687900) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707979) (lf 8855419026968287068190) (lf 50031738707979) (lf 50031738707979)) (node (lf 8120639541) (lf 7674485122781442850828) (lf 8120639541) (lf 8120639541)) (node (lf 134705812644005) (lf 140750106083354) (lf 134705812644005) (lf 134705812644005)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1080983764853276750) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 999887087736193038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 999900283486535718) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 3375481) (lf 13758472331) (lf 13758472331)) (node (lf 11879669901) (lf 1022405086275698708) (lf 11879669901) (lf 11879669901)) (node (lf 44535523155985) (lf 7305703368091958116372) (lf 44535523155985) (lf 44535523155985)) (node (lf 958515) (lf 114361826476112) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 16912539726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482931) (lf 124806381666352) (lf 1482931) (lf 1482931)) (node (lf 51133398212635) (lf 8560117995003019984918) (lf 51133398212635) (lf 51133398212635)) (lf 141303956185273)) (node (node (lf 12684894363) (lf 1135009372356165678) (lf 12684894363) (lf 12684894363)) (node (lf 1414197357163397146) (lf 999881590043754508) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 9076870068535266394278) (lf 999889287967440928) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244301))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 8855473103149164445786) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 7305739393590442262542) (lf 14027399365) (lf 14027399365)) (node (lf 7584211047) (lf 140752387883046) (lf 7584211047) (lf 7584211047))) (node (node (lf 96217938911371) (lf 131950455947269) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877562298508) (lf 124809469149206) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1080978823225868432) (lf 8560181044298291658772) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023603) (lf 140751448555600) (lf 2023603) (lf 2023603))) (node (node (lf 87421443301523) (lf 1117018060974129252) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363716797751741415444) (lf 15235530940) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14967070879) (lf 999906879482658838) (lf 14967070879) (lf 14967070879)) (lf 9445872513900345131196)) (node (node (lf 18144022454287) (lf 8855274923874838855732) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 7674674273965792755724) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 999900283083882528) (lf 66527500738601) (lf 66527500738601)) (lf 3227927))) (node (node (node (lf 1187975) (lf 3195229) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 1144052859924365424) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 1044939576684904462) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 1153035865627951152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1026916381612605486) (lf 5436219409) (lf 5436219409)) (node (lf 131403519221903) (lf 124807321747488) (lf 131403519221903) (lf 131403519221903)) (node (lf 14161584277) (lf 999883789738131478) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 140750776631366) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 139654889193477) (lf 5972959257) (lf 5972959257)) (node (lf 12416508055) (lf 138003609157712) (lf 12416508055) (lf 12416508055)) (node (lf 827491) (lf 140747555438614) (lf 827491) (lf 827491)) (lf 9445881521099734106302)) (node (node (lf 105014032031895) (lf 9372062981116543303732) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624713411) (lf 5903624714399380570126) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803241) (lf 999906880153747488) (lf 136905372803241) (lf 136905372803241)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 1319071) (lf 8855419052257054507084) (lf 1319071) (lf 1319071)) (node (lf 56630151028807) (lf 7305604285601620901902) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 8560036937906308562980) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 1022407284896333838) (lf 3959775243) (lf 3959775243)) (node (lf 8707800064226900869260) (lf 675621313871790100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419314353) (lf 140749837140024) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 138552155930629) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 1022418281623388198) (lf 11879702673) (lf 11879702673)) (node (lf 1108003719927611542) (lf 6789194535126662774806) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023639)) (node (node (lf 12550660251) (lf 1135032461026951198) (lf 12550660251) (lf 12550660251)) (node (lf 11511308765289616048152) (lf 6124985642184786214924) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074085041039229092) (lf 122058542628890) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3416479))) (node (node (node (lf 106501) (lf 3375437) (lf 106501) (lf 106501)) (node (lf 10773348927599102173188) (lf 1144040757645852750) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528773) (lf 6789149494732342476814) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 104464745463846) (lf 7315693645) (lf 7315693645))) (node (node (lf 1679501) (lf 3473785) (lf 1679501) (lf 1679501)) (node (lf 11879620749) (lf 124807321649172) (lf 11879620749) (lf 11879620749)) (node (lf 62127843418129) (lf 999895884231999508) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 17181409368) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 1080981567373705302) (lf 12147925139) (lf 12147925139)) (node (lf 1532083) (lf 124807187726392) (lf 1532083) (lf 1532083)) (node (lf 12765696388745191309338) (lf 103364160094230) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1121531563521933496)) (node (node (lf 10805747853) (lf 1144009971320078382) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150620029098) (lf 7231844329804901122060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 999890387479085088) (lf 1908841) (lf 1908841)) (lf 3211535))) (node (node (node (lf 1630343) (lf 3211609) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 1144052858447970394) (lf 11745435815) (lf 11745435815)) (node (lf 5302231115) (lf 8560117990604973473806) (lf 5302231115) (lf 5302231115)) (node (lf 8523735143) (lf 936852088397889584) (lf 8523735143) (lf 8523735143))) (node (node (lf 783713206245908614) (lf 837756401169678366) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11142328842871013457958) (lf 1022405086678351898) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5839151123) (lf 1153035863748902932) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 14899724380) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 1080990363466727526) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 124808529952848) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612319) (lf 999907978994302998) (lf 140202699612319) (lf 140202699612319)) (lf 1720444884832141422)) (node (node (lf 1288047087694594062) (lf 138550545334324) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 17114325167) (lf 104463000633356) (lf 17114325167) (lf 17114325167)) (node (lf 128108608659657) (lf 103364831182880) (lf 128108608659657) (lf 128108608659657)) (lf 3195163))) (node (node (node (lf 1253509) (lf 3318163) (lf 1253509) (lf 1253509)) (node (lf 3825606697) (lf 1022401787203895308) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 891790797719519246) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510795824) (lf 140752387964976) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940559) (lf 138550142418951) (lf 14026940559) (lf 14026940559)) (node (lf 105015105872015) (lf 124805307891744) (lf 105015105872015) (lf 105015105872015)) (node (lf 16376283284) (lf 846764700942467094) (lf 16376283284) (lf 16376283284)) (node (lf 16443547829) (lf 1153049061244076102) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 783713201815928862) (lf 12416393367) (lf 12416393367)) (node (lf 12819161239) (lf 15234465880) (lf 12819161239) (lf 12819161239)) (node (lf 1876195) (lf 855771900465643546) (lf 1876195) (lf 1876195)) (lf 141304359002361)) (node (node (lf 122608365592731) (lf 1116994970222968890) (lf 122608365592731) (lf 122608365592731)) (node (lf 1613893) (lf 999880490666328078) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 8560181050895361425440) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 9371972922318135263308) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1153006176531857422) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 140750106165284) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3506545) (lf 13624369291) (lf 13624369291)) (node (lf 1400971) (lf 1022425976594284558) (lf 1400971) (lf 1400971)) (node (lf 44535523139599) (lf 7305631310497920057364) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445818464107210014896) (lf 114361961513040) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403111059) (lf 125353386082382) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 124805710544934) (lf 16174686377) (lf 16174686377)) (node (lf 1549304248486510664) (lf 792716003963699222) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 13872496543863466164280)) (node (node (lf 12550627467) (lf 1135039058096816158) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 666609716570521612) (lf 16711622825) (lf 16711622825)) (node (lf 57731273252903) (lf 8560226083593100328986) (lf 57731273252903) (lf 57731273252903)) (lf 3178761))) (node (node (node (lf 1155205) (lf 3457359) (lf 1155205) (lf 1155205)) (node (lf 125906229436579) (lf 8855419057754612645974) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 6789194530728616263694) (lf 5436416069) (lf 5436416069)) (node (lf 1974509) (lf 999907980068044838) (lf 1974509) (lf 1974509))) (node (node (lf 43432789794827) (lf 3416479) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906250893) (lf 140752723279892) (lf 15906250893) (lf 15906250893)) (node (lf 12396716465226405969936) (lf 103364025876500) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 140753059151976) (lf 2023669) (lf 2023669))) (node (node (lf 1253525) (lf 1035947770123173978) (lf 1253525) (lf 1253525)) (node (lf 12550824083) (lf 124806918537272) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868874) (lf 936853186164686870) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1040507)) (node (node (lf 846764701211852940) (lf 1135032462100693038) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107381) (lf 999887087601975308) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243913) (lf 7674638256163890004000) (lf 62129454243913) (lf 62129454243913)) (lf 3490067))) (node (node (node (lf 598023) (lf 3342681) (lf 598023) (lf 598023)) (node (lf 127005338427555) (lf 1135043460841013348) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521035) (lf 122058408312846) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 140750106263600) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 1116979578067157022) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510375) (lf 1022431474957811738) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794259) (lf 1044957169273602068) (lf 1794259) (lf 1794259)) (node (lf 2007157) (lf 140753059168360) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1144040758250029158) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 17181728958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966988961) (lf 936831192039817238) (lf 14966988961) (lf 14966988961)) (lf 1720444884832141422)) (node (node (lf 88521357615247) (lf 1135026964945125428) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825606689) (lf 999907978323214348) (lf 3825606689) (lf 3825606689)) (node (lf 136904835915977) (lf 936853186835775520) (lf 136904835915977) (lf 136904835915977)) (lf 3178785))) (node (node (node (lf 1384601) (lf 3424613) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 1022413881831981068) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 8560226076996030562318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192074449) (lf 122058408656952) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879587985) (lf 1035926879402246196) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1044959918857977888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 7674566193072293806102) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 122059750080592) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 1135002774212558878) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1107989974287270054) (lf 127558583386204) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1876069) (lf 999887088541499418) (lf 1876069) (lf 1876069)) (lf 17249067257)) (node (node (lf 122608365592719) (lf 1135024766324490298) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940559313576148996) (lf 6124994650483552600078) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893027) (lf 999913477223612448) (lf 893027) (lf 893027)) (lf 3408175)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1135039061183823948) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 7231844330904412749838) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 936838888352776228) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758563) (lf 1044959917650018318) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758518798) (lf 7674584206371291693076) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818463007429755056) (lf 17181425852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161240211) (lf 131950455947342) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 124807187660848) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 7674674279463350894614) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141303956299961)) (node (node (lf 102815008776331) (lf 1144052854421438494) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 7231799293808627335180) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 140747823874074) (lf 131407277777063) (lf 131407277777063)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1135039061854912598) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 7674638246268285353998) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 122056931475494) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846773498378748044) (lf 124807187447830) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027432081) (lf 140750240251924) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 140750777466950) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 138553095938138) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363446580124630417428) (lf 15235268796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 23354646618) (lf 1044939577221775382) (lf 23354646618) (lf 23354646618)) (lf 2089211)) (node (node (lf 103364428988556) (lf 9372062977818008420398) (lf 103364428988556) (lf 103364428988556)) (node (lf 16980091061) (lf 999895883695128588) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642341) (lf 7305739403486046912544) (lf 66528037642341) (lf 66528037642341)) (lf 3277077))) (node (node (node (lf 335897) (lf 3473755) (lf 335897) (lf 335897)) (node (lf 1384489) (lf 1135043460975231078) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 936853185627815950) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 140750240481328) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 837765197262700590) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 1022408385615937568) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 7231817313704694988822) (lf 14430134467) (lf 14430134467)) (node (lf 16980582645) (lf 8560226107782356140102) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1144046255204073479) (lf 2214797333) (lf 2214797333)) (node (lf 12416606359) (lf 140752723689542) (lf 12416606359) (lf 12416606359)) (node (lf 14899871904) (lf 122055857733654) (lf 14899871904) (lf 14899871904)) (lf 141304358756543)) (node (node (lf 105014166282391) (lf 1135033562014990388) (lf 105014166282391) (lf 105014166282391)) (node (lf 175925618933792) (lf 1153035863212032012) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789388457) (lf 140750240350240) (lf 132506789388457) (lf 132506789388457)) (lf 3178789))) (node (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 124803965714444) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 140747018534926) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 140750240546872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 138550545801268) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 1022413883442593828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713690646) (lf 8560009908611962896406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114800375) (lf 1153049061915164752) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437673615371) (lf 1135009371282423838) (lf 32437673615371) (lf 32437673615371)) (node (lf 1107989973884518550) (lf 140753059471464) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 107598382910851810972958756) (lf 846773497304055834) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17249050865)) (node (node (lf 8191210140627843104910) (lf 9150611983537613340730) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15369543875) (lf 7305586271203111387150) (lf 15369543875) (lf 15369543875)) (node (lf 909387) (lf 1044923081460219936) (lf 909387) (lf 909387)) (lf 3260721))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 1297054836638023696) (lf 1144052856300486714) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8412634141899923931268) (lf 1153003977508569102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133264657432618) (lf 140752387833888) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3457387) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1022399588314824718) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1153049057485979662) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 936849883737489464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5570224147) (lf 138550948454458) (lf 5570224147) (lf 5570224147)) (node (lf 7583703057) (lf 1044959919126413348) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568553951430) (lf 747680007421476886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 140753058463836) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404224882845061103626) (lf 1135026963468730398) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 66524279119913) (lf 639588118806249484) (lf 66524279119913) (lf 66524279119913)) (node (lf 128108474179749) (lf 936853186433122330) (lf 128108474179749) (lf 128108474179749)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 10773132748219717271556) (lf 138553095569486) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575462789254) (lf 1153009475066789902) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941613) (lf 1153022670817132582) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 12684976293) (lf 1022408384810631188) (lf 12684976293) (lf 12684976293)) (node (lf 62127843434569) (lf 7674638249566820237332) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 122059750867024) (lf 974947) (lf 974947))) (node (node (lf 1243022085866012676) (lf 139647037456462) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12550840499) (lf 1044959919931719728) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 1153022669743390742) (lf 50033349713947) (lf 50033349713947)) (lf 1153058410315284712)) (node (node (lf 10403094669) (lf 1135019267960963118) (lf 10403094669) (lf 10403094669)) (node (lf 11585104749883086422042) (lf 8559964867118130970636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8781695141208057757862) (lf 6789149504627947126816) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260685))) (node (node (node (lf 1171591) (lf 3473751) (lf 1171591) (lf 1171591)) (node (lf 10847144907794660253702) (lf 1135033564565127258) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012101) (lf 7674674275065304383502) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 999900284157624368) (lf 8523751535) (lf 8523751535))) (node (node (lf 6420178585566483398790) (lf 16912539653) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877964951692) (lf 138003608682518) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728595) (lf 936830092259754004) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 12751437912) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 138553766739973) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740197) (lf 127558584074344) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587351) (lf 7674737329858134196246) (lf 17114587351) (lf 17114587351)) (lf 1153060609606910140)) (node (node (lf 18144022421519) (lf 1135009372758818868) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911243935) (lf 828739303424589836) (lf 105015911243935) (lf 105015911243935)) (node (lf 66528037642281) (lf 1153022670414479392) (lf 66528037642281) (lf 66528037642281)) (lf 3277079))) (node (node (node (lf 1253511) (lf 3244381) (lf 1253511) (lf 1253511)) (node (lf 3288670245) (lf 1144052860461236344) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140421) (lf 140750240202766) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992464) (lf 122057602564144) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 1035923580867362862) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904807) (lf 1022425977802244128) (lf 105015105904807) (lf 105015105904807)) (node (lf 16443285653) (lf 8559982887014198624278) (lf 16443285653) (lf 16443285653)) (node (lf 2072821) (lf 122059078991942) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 139654889250942) (lf 5973155865) (lf 5973155865)) (node (lf 16577405079) (lf 1044959922079203408) (lf 16577405079) (lf 16577405079)) (node (lf 843875) (lf 1044957169407819798) (lf 843875) (lf 843875)) (lf 9445881521099733975230)) (node (node (lf 122606218076311) (lf 1144052855897833524) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624729795) (lf 6124985643284297842702) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579048063176) (lf 7674737335355692335136) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162407)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 1319065) (lf 1135026966555738188) (lf 1319065) (lf 1319065)) (node (lf 47834057990211) (lf 7674539167076483022862) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941707) (lf 846773497975144484) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 1433771) (lf 1130500273023090702) (lf 1433771) (lf 1433771)) (node (lf 1062963875027697804) (lf 999881590580625428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789224625) (lf 140752388030520) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 138552155930631) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1130504672680280102) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568553853078) (lf 846773497035620374) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 14698143899) (lf 9150620975343705309214) (lf 14698143899) (lf 14698143899)) (node (lf 12416622761) (lf 6493920523659648335884) (lf 12416622761) (lf 12416622761)) (node (lf 9003056068993060733092) (lf 140750240301082) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3514795))) (node (node (node (lf 172037) (lf 3457357) (lf 172037) (lf 172037)) (node (lf 11342749859) (lf 138554572144718) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 7674593210272011567118) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 122058542727206) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 15906250917) (lf 1022425976996937748) (lf 15906250917) (lf 15906250917)) (node (lf 12396576851988690042896) (lf 1153018271562596372) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 14899707996) (lf 811059) (lf 811059))) (node (node (lf 1220755) (lf 1117010364392734806) (lf 1220755) (lf 1220755)) (node (lf 1466531) (lf 1022425979412856888) (lf 1466531) (lf 1466531)) (node (lf 12765696388194831515674) (lf 122058408378390) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1153058410315186360)) (node (node (lf 12684894357) (lf 1135024765519183918) (lf 12684894357) (lf 12684894357)) (node (lf 9224218816401005428890) (lf 7674566187574735667212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454243941) (lf 8560036935707285307424) (lf 62129454243941) (lf 62129454243941)) (lf 3244303))) (node (node (node (lf 139271) (lf 3227993) (lf 139271) (lf 139271)) (node (lf 127005338443943) (lf 1135033565236215908) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 1153022669206519822) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 103365904891952) (lf 7449927759) (lf 7449927759))) (node (node (lf 783713206178758790) (lf 963857190736281630) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328842871013457934) (lf 1022407285701640218) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6107586627) (lf 122055723515924) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 127556100358236) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1117019160485757030) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 138002669486160) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699579551) (lf 8560181045397803286550) (lf 140202699579551) (lf 140202699579551)) (lf 1720444884832141422)) (node (node (lf 1288047087694561294) (lf 8855401024664405458996) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 17114325151) (lf 140750240186380) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803303) (lf 122058408460320) (lf 136905372803303) (lf 136905372803303)) (lf 3408159))) (node (node (node (lf 1253521) (lf 3514795) (lf 1253521) (lf 1253521)) (node (lf 7046832169) (lf 1022405085738827788) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162573) (lf 999907978457432078) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488242360368) (lf 1153049059767681072) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715085) (lf 138550143148078) (lf 10805715085) (lf 10805715085)) (node (lf 131403384938639) (lf 124805307924512) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154513055892) (lf 855771900197208086) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007221) (lf 114355384025168) (lf 2007221) (lf 2007221))) (node (node (lf 10805780629) (lf 7895990176750040891422) (lf 10805780629) (lf 10805780629)) (node (lf 16577454231) (lf 16845078616) (lf 16577454231) (lf 16577454231)) (node (lf 1892579) (lf 7231844337501482516506) (lf 1892579) (lf 1892579)) (lf 141304359002353)) (node (node (lf 105014031999119) (lf 138550947987514) (lf 105014031999119) (lf 105014031999119)) (node (lf 55530505150531) (lf 8559955861018387841038) (lf 55530505150531) (lf 55530505150531)) (node (lf 9150666052579047833768) (lf 1153030366995988512) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 8855473095452583051340) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 6493974567954688507918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 936853187104210980) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 1022431474152505358) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 7674566191972782178324) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 12752224344) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013723795) (lf 126452897726542) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1044959919260631078) (lf 16174686353) (lf 16174686353)) (node (lf 1549287205854838808) (lf 999895884366217238) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 13872496543863466033208)) (node (node (lf 14698111115) (lf 9372026940224896368670) (lf 14698111115) (lf 14698111115)) (node (lf 16711622809) (lf 999880490532110348) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798918) (lf 1153035864151556122) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3490127) (lf 1220741) (lf 1220741)) (node (lf 15369314469) (lf 1135026967226826838) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 846773496498749454) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 999913477626265638) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684927117) (lf 1022405086409916438) (lf 12684927117) (lf 12684927117)) (node (lf 14027432137) (lf 1044938477575929876) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 122058945577028) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 1080983766396960858) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 138001058070584) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868826) (lf 104463671689238) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1007707)) (node (node (lf 87971266199692) (lf 1135033561612337198) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548475) (lf 8560027917512914272268) (lf 1548475) (lf 1548475)) (node (lf 62129454243881) (lf 792721501521838112) (lf 62129454243881) (lf 62129454243881)) (lf 3178773))) (node (node (node (lf 204817) (lf 3359067) (lf 204817) (lf 204817)) (node (lf 15503515811) (lf 9372063007504822370404) (lf 15503515811) (lf 15503515811)) (node (lf 13758980291) (lf 140750105985038) (lf 13758980291) (lf 13758980291)) (node (lf 16175194343) (lf 104465416552496) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 138549068546053) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155307) (lf 124804905238554) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 140752387735572) (lf 1728707) (lf 1728707)) (node (lf 8121131109) (lf 8560226106682844512324) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 138554572144645) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 1022431477910601798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248805025) (lf 999913476552523798) (lf 17248805025) (lf 17248805025)) (lf 141304358953183)) (node (node (lf 105014166282395) (lf 1135032462503346228) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475295280) (lf 1153030365653811212) (lf 21475295280) (lf 21475295280)) (node (lf 136904835915945) (lf 104464342777888) (lf 136904835915945) (lf 136904835915945)) (lf 3211553))) (node (node (node (lf 1646745) (lf 3457381) (lf 1646745) (lf 1646745)) (node (lf 12416524455) (lf 1022418279878557708) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 1153035863346249742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192074417) (lf 140750106329144) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 1080962875676033076) (lf 14027071633) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 140752723378208) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 720658409657204758) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1044949469739319376) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1135006072747491358) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270038) (lf 138004279394396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 57731139018789) (lf 1153009475872096282) (lf 57731139018789) (lf 57731139018789)) (lf 17249067249)) (node (node (lf 7010483411371519295630) (lf 9150566947541339553850) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953940561512800755716) (lf 6789077437138304417806) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893003) (lf 8560226086891635212320) (lf 893003) (lf 893003)) (lf 3457327)))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1135043459230400588) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 7674566188674247294990) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 8560226089090658467876) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 3473779) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550758539) (lf 140752723230734) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 8560027921910960783380) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 140750643232836) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 136348502523982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 1022425978875985968) (lf 3557187619) (lf 3557187619)) (node (lf 1549304248486395928) (lf 828744800714293270) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 136905775456441)) (node (node (lf 8043618172539877081226) (lf 810743595673223214) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 7674521151578461880332) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608413863) (lf 140752387784730) (lf 128108608413863) (lf 128108608413863)) (lf 3326217))) (node (node (node (lf 122887) (lf 3244369) (lf 122887) (lf 122887)) (node (lf 56627600613411) (lf 1135043459901489238) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490512069) (lf 792711605917188110) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 1044926379995103270) (lf 2072813) (lf 2072813))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877965000868) (lf 1022425977131155478) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 132505178579089) (lf 7674737328758622568468) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 114361960693840) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 1035953267681312868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716797751741530148) (lf 124807858847814) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 23354646604) (lf 140750240268310) (lf 23354646604) (lf 23354646604)) (lf 2056411)) (node (node (lf 103364831641740) (lf 1144052855495180334) (lf 103364831641740) (lf 103364831641740)) (node (lf 2072765) (lf 8560081960708442816524) (lf 2072765) (lf 2072765)) (node (lf 62129454227529) (lf 7674674284960909033504) (lf 62129454227529) (lf 62129454227529)) (lf 3326229))) (node (node (node (lf 598041) (lf 3490139) (lf 598041) (lf 598041)) (node (lf 2751782949) (lf 9372063008604333998182) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 104463134818318) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1153029268558086192) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 95666571952174) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221927) (lf 1022413883174158368) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 7305604289999667413014) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 1153035867104346182) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 138555109081093) (lf 3825410069) (lf 3825410069)) (node (lf 12819308711) (lf 140754334302278) (lf 12819308711) (lf 12819308711)) (node (lf 17181687968) (lf 1044917583902081046) (lf 17181687968) (lf 17181687968)) (lf 140204310257855)) (node (node (lf 122606352326807) (lf 9371981916323250487348) (lf 122606352326807) (lf 122606352326807)) (node (lf 1597507) (lf 1044912086343942156) (lf 1597507) (lf 1597507)) (node (lf 136904835899593) (lf 7674728328156437577760) (lf 136904835899593) (lf 136904835899593)) (lf 3195173))) (node (node (node (lf 1006739467) (lf 3457383) (lf 1006739467) (lf 1006739467)) (node (lf 15637749925) (lf 124809469067276) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 122055320895502) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419347177) (lf 7674728341350577111096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 963872583899070522) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1022418281489170468) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1153009475603660822) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 127550328897624) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029859659787) (lf 1135019266887221278) (lf 50029859659787) (lf 50029859659787)) (node (lf 1515577) (lf 5460875833932270125068) (lf 1515577) (lf 1515577)) (node (lf 107598678058756990325784612) (lf 792718202986954778) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17249018097)) (node (node (lf 8191210140627843072142) (lf 1135032462905999418) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758963909) (lf 7674521152677973508110) (lf 13758963909) (lf 13758963909)) (node (lf 909355) (lf 140748226494496) (lf 909355) (lf 909355)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p28999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c43ea8206909f228c427851ea04705b403d502185b6096a80fc39700f54076803872aa037212c3e0c8b10f81401e0b99006913722d444d86b28f371e6c031500d840e40343e25017909a1ee645987b8a00b10dc28f4ffb80c6026c7f9d0090f2d3dbe07f813e897f1afc35b84bf0e551e8e7b787a28e670124025837c897f3fec30a8ff30d32173c2f284bf0aea401431083970e6603cc161901705811cce2b2873f0e7a1ccc36486bf0e8201ec7a78049127a25ac48389530a1a193437b893309920e4c3aa88fd117a0c7480cc6db113b22ac44e86b2a02f0d2411d801b202b130c03d4803916a200a809c8a3109d404645887aaa01f213c806c8a30fb13fce7fd84bf200a1afc35b872b072e3fca7fbc6f70c9a143420487551f46165a7f9c5e50b9e1afc35b872b1fee16b42b287330d924034189807b1e9e01244a9850d0c9a1bdc7f98932a01b17942e786bf0d6e1cac7fb83930b5a159439986c90d7e1d0418b807b1e9e0124483895311de23f4286864d0dee0a2418e8933124a0e847ea887f10213fde39e896b072e3fda7f9c7551fe62492805c83d201322cc3d1500781ea01ea802c6bf0d6e178c393500381ee01ea7fcc0a9058512fe5a584bf0d7e1adc3954a158fbe1e5a25fcffb0bc60a147fc8a15097d400636486b709d91e6e3cd812311121ef27bcc43116d7147c542c0631ef2214225fc6150d321b2431086b709d213b41a58171007606cc160823b0052006c20384bf00f5285636486b71f063fe47fd868f16d60bfc2e7837f0c3e2a142478a1496f32de43cc4fff8872059428f84b51ffb213c5bcc8a3107d285650a846d16f1285639e8a11142a3fd47d84ffb8d7e1adc39347e191461f827fcc6c70c2a1adc2ec8695055616327fbc31700f53fd678b83d69fe722fc43f8fd49fe30c3c7f7c65b05f13fb60ac816709f53e561d28f950a5d3fae26d83e908413fa61be8375022a05b40a844f384ce089a275c4eb0d7613ca7eec73f0a7214dc30b8fdc9fcf0fa41f184e89fcb06946ec4333866a0ccc7d34faf8e7a19847d74f95902a207c4304f858e7a1c1432e876491071cec7c2484591562112303c6070cce3e5444148858c92128c303888509313f8e437883690bf191c37c885e9fc3207c40a487f912621fa3a7c7350e9e1aac1d04fdf8cd20bfc17a4fdd8d861daa7edc60d0c120f3c2f44f898ace3e227ecc25905ed3f5e07580c89fab10542cb4fd38b5e19a27d4c28107353c4e223807a9e231164788429d8e820a741d78f1306660cd47d44f0f9ef2018a14ec7410c460a7414f8f0e9fa3194c7ce4885910a22d44184fcf899213ea7e6c6330d25221e44386069f9719643b14fc98cb60bd27e3c4d50a693ce60cc8f389f8b10546374fc38e0e1d8a7e0c4a30cd93ce63a08f389f7f0cb47c64f218e823c827dec6350976123a7ddc6bd0da213b242bc64110ad3ee614983b710af02b416147459172215a1dcc3b90e821d12798c3b90e821b9c79847538ca21d4a7dbc4d30a153ed60c68fa187861d047d04fb389ae1364015450f8e1a053c1be45098a1e1b0c2844fb18e6a1bdc326874e8b37159c2cd4faf87921d927d6c3cd0ec93c7e2b7857304b5217e78f874c8f271e4c44186068f1f1e3c42f4fab916a21627d4c45f08ba00aa7d3c45b08ae00aa3c6c78d10b13e9604a83eb023a00aa7d1cf8b11793e8619683b09f3f15c42b9802a9f3b1cd43a94f9b8df21d32417c893105d3e6645b888a9f2f134c2864f959172222a7c9c6470e993e461968f7d8e820f0c14c8f7c9f1f0f0c149832d0e823df27c6c70d029e0dda3fcc0ad05811e463c887f89f1722ac43e42cd85120b3278ecf1d0c0d3e2620a859a9f0f02b4162474d8e6a1d327c2c6e70e853e0e0d984ec9f030a2418182cc9efb06341d842d18e6a1d547be82d08fef224c3fb4f7f8e6a0a2416987551efb1fdc44988be9ef7033c066801f00de05427bcc8890f353dde19886d302320dda7bac3e308451676025859d05be096a7b9c03904e6086c11d4f718f723dbe45987d68227136c29b4111822604443694f6d864e0eb27b5c70d02a13da619283769e1b1c2c7864f67888213127b2c5570aaa1a627b1cf631bfa10ec6f84f63887a10e46fb4f61806e05c403d4f5f8ade16843124f5d8dde0d4a7adc04d07ce1082244cf0b084e10fc22084889eb31d0414986249ea30a3c7a84daf84c209bc6d74f57809609dc03d4f558a6618927a9c28f0c8211643124f518cbe0bda7a7c04d088601ea7a6c4490e4a1a2c2f747df91661f7a7a5c4b700f53d26106854b0abd3d1e05b81cc9e8b112403d480b9172202a3c6c78d11753d0e0a7850a9e831b9c79f47498e761d2279fc63f1e7b1cec1df87488b1715b42c54f3b8e1a1b4a79cc4d50a6d3cde39f84590a753cd609c81b89e67230c1ed881d8f2220721d4c18107513cc631f87489e5f08e4796c56d080a1642795c74105260eba794c741065a0eb2793c8bb101b22d44064f25863a0e823a2c63f0dce1d12295c181051214ac35883a89e471d040bb8f2185260edc19683ae9e3f181c45d8f1d916a221278dc6d9070a1c5a78cc73703020e9278bc819116f22e445b4f158f1e2302789c53b0da20eba788c4d50a753c3e29d84e109c600aa786c56f0cbe09642d54f0b87ce10a22f4c7090ed5179e2f380790bd1) (ReplayFast.packedGroup 6 0x1144264887b11023eac7f188490a5e127c0e484fea1531e5c3f78240875b0a641d64815902a422a853c31d0745429604680ce9fff18e47ff4dab9b5616546fe50a3a0d239b2850c23906a1427e69f84f71d9542760e3849ea1371014274509982821f043c550978dd6162a84ac40509a61bac2745093811a0322848c6610dfa1d8a847c4590a69401e31c9006a11b18f444150878c6e220a835c0ed0199417e41a885ca0a318f43a15035850617aa813c4510a514086227852ca00f1bac7ffc4050b153fde2a084db0a693fa614483a69fab13dc6b54fad850617ba7cac83309f3211427c4ee581d60332720ce410b2a3b927c3c3e308493dfe3c1878a9ef71cd47fb4f6f805a40d27a1c7391f29217e39a885e910b11344424f25808e421a45cc56d20d522d63998fe885a3194c16848b381c63ffa458c6fb1fa922ae3298f7e8913013424443a98e720ea241bc567106d22a63868f4291471cfc82f48a18e7a414244fc73d1f59226639c8f24912701047b748918ace409a444c04b2041221e140900689e700c4279487980923dea439c6411f0d0e9639c83a48af315942bc45978ace165a114c031045108ae018822a844f00c411343f380660fca1f8c03307e10fd601983f4813f00b404f409b805a026a04ec02d0139028601680a0828301040a0413f808204fa0a1c041028504f6020813c824b00bc09240b9807e02e205ec03f017902ee01f80ba8487010c121424580860912120c043048104a6017812887ef00cc1fb422d806208b2123c043048d049e0178126824700bc0914419808a106220bc045082d1d4639a87508b33159c2cc486f916a21ca3cec8b90f39210645c8878904b222441247ed91121fb23f1c8890fc51e9e44487a68ffb22243fe47b191121ec2414c8891081208e44488288f0f228c3c3481f9146208a3f5c8a30fd51f1645187c48f77228c3dd47d3903e1f4a085c86f0215212643788488fa321bc3e848759126221a436c893112121ae45588a8900b22ac4024865915621d240bc81710d5209e40b882690ab205c42a4843902e210a415c81710551ffe43687fe8fdf21b43f747e590da1f923c2c8b30f09208645988648fcf22cc41047cd91661f323c1c8b10f051ed645887e68d672284359479f913e1aca3cec8990d65042e3da810a80c71e7c03147978f3a018a3cac79700c51e2e3ca806280231e2c00847898f1200423c3c78700211e163c28010902b205440f88c30e99422e0c083a30d621cd41d286050d5617fc3a690799176216645a88590a5d1d4e39a875287431ce41d043a38e720e8a1d3c739074d14b639b852c8a5f1cdc29745298e6e14a22bdc5650af515fe2b2857e8afb15942be45818aca160283bc04d20f140ce0239076a0631cf48194fd7808e3f5a7dcc56f20611cee3208fb8897f1cec25f4feb809a3faa7f8c28f1fe13f2e39e8fca9f871cf47e14f6b80923daa2cec2750b393dd60268f74a11319447cd41138e7e044a7b6c7411ed93d361428f4c84b7012c12d4425809a1092214c04d0851108e0268422884301342104427809a109a785c04d1e151d9e39e87668ecb1cf43b247698e7a1da23b1c73d0ec51dae39e876a8bd31cf42f445398e7e14e229bc73f0a6d0ec63a083b08a6b1cfc29a453b8e7e14ea7e3c73f1f8d08862b982208197011c06540cf808e033a2d5c56f0b5505460248150819b011c06640c7808e031a064c047019116362b6858c8b1f15b42c745a98ade16a22d3c56f0b4d16962b785a48b4715bc2d1423b807208ea203c03b080d0eb63a083ac875f1d041d745918ada16423a3c73b0e8d1d0e39d8742a0f7011c83d4f118e7e3c426b7c0391add411e31a90469e3f012c78f47838f060042843c0c7011e42160488624a10726ec1818a62a10310942b883e90da5137e26e84df005541fe30e861b012e3e7a83ecdd11cee0f5472a4f158a86118241bc64d0b311d5639a865109361d5478a8836a0f703b483b507987ce108a83bc091019141d614c83c105f141ce023804b05ed415e2b7825920ad41c639b873913f141be36f85d90e4d143e19683c30a1d41b639b8735149941ae2b9861d04760b02834ce8f07aa381a833c6f70df228ea7a1c5491e8538ce63382cb1c65374e1cb8dd2a0cb1c04831c6e10e551cc614983b703460b0a397c72f0d6a1cc2830c16d0e55417e37084d50da5374e1ca807a9ae71c0c2f283950e5132566d28c99067637125f2cc9717ca125c64a4d6f80d2006c11d4cf999922fb424b8cc299e3374c60d84971ba9307660e8cf1039235ba611cd7319f20724611505d8dc21c9a82dc8b710e1416601a803905893c5e78b83d89e4b0a2479250578b9e1bfc818505585461892829c5cf0cae1a52828c3c52065413e3708728906b224c41a504d863a0cfa825c2c12093188c248503f8dc240fa823c03500720c3c14782c0a08b186434c50438e720a241d082cf20831fdc408503f8e061caa81ec037007613aa81dc4391fe51fce45c87f2a073097c58b4ff39fe6018a81bc6e1205540d60318ff3014140ce32c8764a063195c2d2502f90162062816c7010e4d40ae381872690fb21f44558832897f12fc01b803b0d921adc2774877912621da814c73d0e820b841e950278c9a165a3ccc8a30f32018a812c4b316f32de40314a1580c6285411347ab8f56)) (q (ReplayFast.packedGroup 6 0x496618b8698a4af03cc34c5255888a101a929c315050a1a52928c8bb101a0e8a593cb3907aa2c9a927c6c10d721124393524d84fa08ea594caf716760f54594524b861e1a52372c07700ea17aa1dfc3bf0dca1d22924c197032600aa923c647248b1bc43a652438dda440a920c0950236067a91fc041247e301a542ca850a2d48fe0218c3306da319a91ec63b0b1548ee4128850a473310c1ea8c4e86d73dac1b552378c820b128fac6d723e948d6344867d0c4948ce264852ea203440445e52318cae173c349511f89a6447a34ec52f0f1e2304844469b8d3a182434d522f8c6612ec34948b18ace22c2916c16b02a148ae26d8506a453113424c52278b7a1c4a912c5bd0e2944863a091209e5b1bac79652238a82044a847c541211d488685a8596a43f1d342ff83a0a43b1c5490dc86b111d48661c2904ca42f16f433452158b92195c34952138cb23f0a908d1450e99483e1c2831d1136229c38a520d8a861d8a905c6c309ae1c9c904c447080d481e2e5872ca40b105484488bf240720d424c52018302429a8ffd02f07ad47f639e870923f70c9436951f98b5a401a42fc44f10bd3cbe3208f2ea16322fc45e887710d615ec38a8223216147b68f688bea3ef21bc4465161a2c222f28fac5bd0af1435e43788a6915b435c45651f3865604b41a95197858e0b0c1189196a3e3135487b51ef8b5e15e28f6c86d0cd147ae38183931ed147a645b874ca3cf3e643a651038c76440a8f2cf990ccd45ce2f2882ba07a01ea3d9c1c922e5089e19d8226822f046408b86d2801f003c00384970176105c41587b2a3c7197c17a51d7a3ae1e2a249c0ff0249123630486170919122e249860f091546f621683e1024646f41f851e18b2a090a8efc029080e1bac8eec23323b718ec2c651d9838245c28ebc7c10f6a04f412081c10592031a8eac6110c46123a8e9c6810cea18922c1c4470c66160a3e5c82b0f95474602280411a99473e32e876a8fff1e5c3ff8308a39b0fc48e5c8270f5139067208f02a26b01d489a51c9827a003412051b18fc21fac10a91b08f5b1eb4804809aa38f0c6414082830e5d47162218426a3871ad436184eca3831c243b151bf8c12185c24751118c8244428dec8270f7d46ee0b0917ea3731c243b351b7901646d640c83d8a36706c416051b1845216bc12251af80f20c628d6c32522cd46ae385865f04b216928d4c86d1035469e3078623057d1ba63748748a34b11fc2438624a347121c31a84c486f7012c0b4824d00f50dce1bd86c506e546860b080ff09ee05028cfc6410921160e2c18406a33b046c369519b804e10828ccc0ff0245465e14a802aa32b01f404d5193843e08ea8c8c5850475463e2c385f0a31b0494003809aa30b017c02d8009001a46128c5c7e3045146263d380a0a30f0d9c1ae86d286d70dac36951858136460e89b8122a3030854114517f8202048a8bec5030841224e44987c322f71ee40915179848a1f763da87dca2e701fc8b95177a0121eb28bac07f017945668ac87aea2e702ec3d69009013945c604380e7019145be36786c106f11d3e39c916d10ea204445f874ea2db1a9c357916b8e9a3c9c1d0516984f608ea8b3c70306e93c4e01d8f12a04b10e40719024a2cb0984122516389b6142a8b0c86b0e291aae35583a0a2bf041409e4db581ae03546da515d82e20d2c1cd515b810602ea60bc0e301b2305a8acc7c50279455e14782f6a2ab098412351538e1616aa8a8c43916cd2de612f8b78a29f2d6458a859516e140a607582e120523c928a6c6f71f623e8c448514b8d8a1b44285514985120b3a7c3c43f1f0d451e37b8fb12156451643588bca287085411344018b1610047c351418e820cb479d5133865a44ca89fc0e9019944f609287b90f8544ee329874c9837072460d513984d63c3a89bc7a70f7944d60378318a2670f0414c83b0a2630bfc1ee512f8de21d4288bc703222d44b612c837ca257402c04e5129822a0542893c1771e5544961448f18a2471c241e28764a2430cb436951178dc6445a88fc6ef0da5447630283a6913f1c24330889ea2371bcc44e5119865e096a1d4c2890751445e1c9872a86a30c941c98350a22b0a3c1615113851e0be2888c28f0c49443e37e8726a21b08e41ab4f5d82723d72885c27b063144262288655093d441e18083dca1431bb485051058dfa1d9a881c2390b193cbe3758f2ea20321ac38b50ff816e19541674d37838634da87ec623058543ee22880b70caa126a87cc5fb0e9943de377813909d943d6375843f080d43ce27684eb0dd6101a878c6050a5d43be26984eca1db0fec27450eb864e0d4a795c3b71e5543a62ac8dfa8b2308e431d8590a1cf066414e50e588b24362871c86b101d2de65bc84b0a1c3023c0674f6d85263db286fc231057d437622c8fc69fff172c7ff50db8e0a19743b150d98c8202b424750d790ee15e286ac5ad0e4d434e2d684090b45434626a84e8a19f197c2d150cd87c61082865c1c309f543260d784eaa18f197438285ab0b4609e42f850c58422158a861c4d309d143060e18d3e81830a6c06082f8a17f101c27450bd903e0fda85dcfab0a5142e61f8882700c542de36b8578a16b21044524dff9bfe37bc27b8cfe880318e4200858aa167226c45d50b186fe0d42857c08d018d42b614285eaa1571b5c2d887149093) (ReplayFast.packedGroup 6 0x17fc2fe86a91e854cde78691ab246f110c2104fd386063f4a0e6c653016e07343a6508f89b6423a8b4c641246e45a416153338ca60c0c7998f9ca43b48743345015898240528b9c5e322e53dee2b38f7aa633187c99950f589a643d291dc4372475403e0b2900ea58b055c962517b82c245ea950c26525413dc60ae8f70a36309c48d8502582ca4092840c04d2101221631588848a571ce429552cf887a4c6217dc1c905f54ade08292cea40b036c95b47b381a61eca007c0d9001d45b63289204880318e420045fb8bf645b21bdc03706f522e630588b8a657056c995481f887a207a987c445261d400e0249002a563036495852a782b64a9a955c0d925554a36075928ca4a718d4929532182ba048a8f0c26523c1089e1348226a34703cc8d150e98aa643a2855c6f32155443e3ba910ea5bb09fc96e531b88864c82960c27f2635162622285888dd30ef4374519184fe46421a3c27d068d4ace0b492c0a31f09fc8c751f5888e4aca8a1c25f228518de31491f4877f18dc1df52858c164a128d6c393235922c632788b0a42b18bc90a517d888245f28bac0d322e936d606c8db4982f039460b4fff8dbe3ffa41bc6f7106d224637b8890911309d444448a18e122282828c77b20a148fe01f923ea4eb039c93a51cf8e0a473a2c8c6ed0b214cd62209076897f183425f4f75887e3dd2999d19d012a067a984c30323fd4c161e28f2886570cac98443339f4e0ccc0c883aea4331b6490c51ffa3fe226288ac30f2229082e37e93048413082c104807aa66317cc2fc916a8a33197c2d3451588921a3c14185f080bf145402f85188b1f1bac2c7532f8882109a96ec44725b94cb627284e70da54cae27b81050281078e0f19092a65307c483553278082056c3cc532584ca15dc8c0528f8dbe16328e5c0eb01964a3c84243f380c2016405091cb07e54c8e14d82ef21094c862cf8422a63f03b498ec1eb21254c6e2c3823aa63309c498bc1670f314c5631a8696903f059c388851e87e300cc40f8799000a0fc2857c0eb215d4c4e33184c4a623431c2f34b2d838a2cb2114c05f00b608a2987c03b01e6121403d801d080d4c3607680ca9e8b0a0c7a2530b812a024c31252eb8dd64baa984c329005516262418589080d498e18e889924c60d0287ad1c309da13ac87a850ca00705ac8015307886a119c91dd23b07e14c163b98fcaa6073cac7ac9301832a06447cf52ff85b203ac79250518dba414297ec44108454566318888285f7456c082915885e70bec30c82f2859f192c16752fb8b9646aa4dec9bd1e1a297a97cc8c31f394bd663d84f718dd3bc60b592f502a2138c29a43ad865a0eb20e6cef1039947be31491eea5ef03a484952f582d64a640f3853a9de31f444604ee198f63bc424b8ee0a5e7195c2d14b0781fe2c1a8ccc15523313dae7b592990da54bc62818150a5df3c3c428851ca5db402496852eb8c5e1632123c7ef048d467608e919ca5d311b4973c07f25cd3cb631c8f2ca5cf034c04e52e5842a09023d1c7a301394ac604192b0a5c707c48b852e183c245c296fcf0f239b1f6c10347cb81da0322163c469239a4aa215ec2bd0c220b1a20cc1410f9610628bdc51b22f6213296ec5870bd948ee91d8516a5b7110421052d981d2032296bd23d04751616377858486cf1ad41b38352a553037c95452d581be4b4e236809ca5a3020404e52cf82ae070c806813ea59b0a1403d52cb89aa14ea583c155160d4b260e99128a58f045c0a8436f86d20dbc3694b0782461edc3e08b06a58b03fc7b852c388ce0fc2960c10d03de054295fc36306b21b4a95ec27f1e9d4ade80487e7256d4aee26a8536a5730a141cd52b788e20fc4005809c802b005400c807a8027004c00b807aa30b0f9420347e1851e44d2114c061230a08a43f087e30f4a1ef404d800702450d1e1a3823aa56b05748bf52b38b0e101a958c4970175456e0e4915a8f3700bc3cd52af805e058421c879aa55b07a485752ab80fe4aa6234809ca4b318d492c512b806a03bc03d44b1886a0364234807f225612c216cc2d905ca18928dec1012379079e0f39128a54f13dc09f52a580ea01dc2cf85eea547110c2cf9076a31f111c8c7500f840e403c28b45858b0a3dca950c043086616543cb87ef048944e6018815b008210f489c529f82ae04140e1900d02794a76080929b82c2048c80b8516a533140408c8150a52f008c065422b84be08541155295850a09f42c6529389a61b8427752918c661242947c08f05b2032a7b8c2071ee2048a866c43f21993d1607c8f44a51b0b7412d802101954a2e01984371e1d2cb604180b8963b2c741ea8b2ca50b1874942528987264992943c049009645ba54bc0d5152d4a16162927b05854a0e3328ae89e7b18fc35c8f3ca0730554583c0ff02792bee57d9039160d4a060738087018d49fe06d927d8102026a93dc56d0ae645a257dc26b04ca2bea50ac215142946363cc87950f4a1ee48c6527981d60b8418c5277869a499293ac087019549ce43a8811074d49c6038806f073549be1658a9ca4db01dc03c839a964b1994592526b827e406c28b526981361e8e3d18206a4cf15b42b782850bda01dc1cd52658ada15cc9264b6d966a1c445b6526390162002930c04500822afa92fc6c10d9a15bc2b884230a1949762b6857304fe08ea92dc27f0581))) (q (q (ReplayFast.packedGroup 6 0x13b209bc6ef09d213b41ff8136a23b4474297547984364b02a3ac5650c5a51d2a3bc617092151d639c8653051221d2a21d443101d51ce1f684e8a44f1b5c913547190d6180aa37c17703f151b64c892151319516e0c7945a826f04dc03d546b8dae18b42bd53398776268a845d08b1e4e4ce2a34c74d1f6219445155467851e196c18782f4a8cb134c87b54639fc2230c409878f09921d342fe852ea8c3196c17b545f8b6622c2a2ec2ff07ad516e2a292baa8af194ca2b54598c1e185c34a42a185420abc31254578ca226aaa2ac27f2029514e25d869a8b4f195c2d342f9818a0be2a28c18b018a07f2a27c0a508b6123aa26c62105f1512e05b9108a87f50fc3a154498c6a1a52a16c6572859511e30b82f6a74716f49d1544585224b02a21c805067d51061408f60a87f1aec29a50d3889a199c8698498a6bf4d7c423542d8c5e50b2a15c289285550f64008340a87716cc2cb54398f1a3e6aa1bc56f0bce2df2a1ac31d0de245ae329828922d50ce62bd83390e2950ce05782fca863060439c83a9273a4e8640793a10a5d50be42e82ff106a1a6425090faa85b172434a542b8caa11343c953d988a24f6227cc4f9117950a630c82c2a84f18bc2c554258c6a0b029a6d34b269a14d290fc8b71016487aa11c6510e99508631a82c28b3719342cd4c5f816e317aa0fc62910e950760dc81bf0112067a946c2752519506e196941983323caa9d8c32f2761505e7568eb50e2239da9a9c62308ba117c82c802a9b6705a49a94d119b6634440e38c388d671cd4359541588123c3244dc739101a226a9aac3cb26a93ee63858fb8a827066489954118e7e196c7a94603901e180a359c5fb0d6622747f08603917a487a2fdc6030bf5503e0ff81fb011a032a99dc65b26751376285850909ba108a746ce031d1a0f54735540d8156123a2a6c54d280146be03991ae8ecb1c243b2540b8e120f3c818489ba7ce226aa04cc611a72071c6ec5407851e215aa02c4512735500e1dd832705264c0c4398231066550061e785e8a7ff107c23053c781fe05549e34c35838e30d2099c32502660e441a953fd8cba168a9bbc30326ed46de1c291b711310f46383866107a1225e446888b112e20343f9881d27994fee18193fa8a9f0e1498443d18a9e0f429fdc64b0cd94fe638385069e4b03a479253f78cc20f461e8876aa7eb12ec87253f3864a42829f8c459091d446e2e491aa833b159c88d419b8d820cb41e18fa1033a1ccc0cd8f9ea7df05943d153ed82da3ea29f5c0e104de4b7a9f4c43d25dd42861dd90a0a7cf180c35783a0a2c71c048b153e5827608f41be53e388764b7a9f0c5ad07da162a9efc6ff0b451b1635e86c50e594f760e48c7ea7b71fac12253d98caa21d29ebc5ad23554f560bb90a6a7a7012c02685aaa7a3188c16053cf84821fb63f687c6a79b0c0c32593bf229207141ed47cd80f2096a0c3c7c30f9a061a805d00b095d4f2e10d8378a793086c12d47a38102036c3d153c7a27a04f2092c10102494f1610283dca78716cc37987149fd7192433447898fde1e22371c32f1fd50d463718350a25b0f2c89653c1831e151429c4f8d87963e329dfc28907494ef60a38174a3ab0eec05691d510ad4eee0c785450a6d4ee62b3864f10e94ede26d86d2a76b150491546ed829205d2054c3bb0dda16449218239221a428494a8447057a02a47b053b38a92053c0fd53b1866200aa9d7d0cd0b514eb638585a8a7570f2c8b8535d8c924e925e2d1ab26ba3c3231ec63d0dd12f0e5e2846717854ea603b80750be14e9e31485bd0ccd4e962518666a74718dc8fb866685e709dc17953a18c0222727eec18f1fb94d262d6924286530ca49a4539f8cba1c142d2539d8e72216c430889d1fc2180c1d3539b83023d0a424c415109222c29ccc0a303754e5e14185f100e60c629a4c29126913f762a18fdca72b45c40dd5393852e09541105391833e043c0df538f8cc20f342f452178c52485a9c6c027033d4e2e8ce819ea21b1bb488653898de646ac53053879d0e11a45e34db7816e312a61fcdb7187e071c68a5385834e0b121f2c3e508c14e0e4ca830312e94e0613b839a9a5f34bc0e38c54a6ff02b40df4f6d87663db27e0c6491f814df6531937b94a616c452d53798b7a29729bbc64b0cd14dd635883409b9b172c696c6ff0b49314e6298dcd038e34b21d6c3c107594dce0318843095d4dc60e18db6a6df013420f802aa443488438a536d8b5e29829b5c84111154da612c91e2a25b1c2c8964a518b6629427ebc2f51fae0bf29b3c02301914d9612982f2a6c71bcc32285b30b3242d438a53618c9e1054424859aa6bf21fc2cd43c785320f1c1d850bb9f36132485d88baa6bb0a1422185f0a6b718d434c50df8522437a9acc32504623faa9abc16d02a14d5612c870b23560dd42d6837f0e2947b618191eca6a704340a84feb852e094c110453ba3563c342218feb1eb614ea9a8c5ff0e994d3e9a592490a6e14e4271934d88be00aa12bc25704414d2e270845d0a69467e22c80ad233d4d261188220a68f06349a2c3271e553d2e25e8f4aa68718d414982bea2c3458492352738e7249ca9a0c2850be147b63238629248e16f48f6533fa24618649824fdf8cbe46ac12c85ad1fbd4cf632d828f061e18d417a8f73057d4cee14786350c494ce60c08f9d0ea2) (ReplayFast.packedGroup 6 0x1e04363819b057e06bc594419b829a3cf43c086c713264a1c01b810d1f3e1874305819b014606bc162419b8ade3cf43c089d916fa05343638993250e07940a7819b006e04347cf807d16762c245a48af7056208145418b5501360db43d291b11631079608680371b6626f45a482b116aa4acc0f2907e937b2ca40ee8b5493271b0430e86cf0c1615bc2b9837722de222415f874983660b02363c6cf0d720d542b6856f16fa2c2459d8ab50676264a0a6c6c10d9e1b1c2b6856f0ae61ae43a4823b1ee601e41ba83791e7a547c08a814d029642047df87811e560f4c5be8b3b16322d7416489bcaa3f00e49438f9f014600e49438f9f0ae615b43a48f3d0d821b3c7b9837906ea08ec03c927b0ade15c4942951f20fe07bc7df87812a660b242118b7d16762c645ae89bd93260e142ca89bcaa67184c30d86cf0c1654c698183d2aa3f1b3c360837507560234a89824d07a51d261dd8748a8e71b04367856f0ae6096c1ba951307a54d1e075831925271b0436782e105ba0dd2941c6cf0d720eec1a9861d0c160b0c0d68b1d963a2b8a937caf525062b7a7dfc6c10d721cb23a4cb490d721b04396860b0d721d243c04e139e7a1e0258bd4730af1279636686b909d9277e22384e893b33cf4532424d8c26187412682f6933749bc58b49978676384a1e1c56d0785264e4f289d90b62277a287c6110c321a521e3c5470ecd066e4cd89970b66264a0c6c65b20e901b60cd806d03190f0e26986eb22810ec67d88fa30b35066e036819b053f134ca8f406d80da00dc01d850f07863efc13b934725260e6a0c6c50f07863efc13b870d065a1ccc0a79347031a49b493883c70762082414f80cb03ed220e3bd88829e774ec479d552f8dfa1dd49064ef58bc6179403d4ee79dea31fc24b8ee69df73bec7758497190954b602680490a1154ae226916ca48b194492255298cba1c149e955279c0a16546f555258b9e4f7a95ec0392579246648e89190055548e386832f0da55486a8e8762aa3f1b848a0551d8c2e3f1a229c4530a5d546e38188a2a86708f4a19551982da079aa8bc293076e4c12a02c289280954560bb83cb03f9298e7a08a62aa270dd40f28378a8c71c249065351838a318a88ec4c928c644741d388bb26a154467d88fa3106d543e40286029f131bec7c4550d8276073aa0fc565283d410614490ff20823c62a85c0eb063111ee26c8fb31f4e0294248447388f617dc23955098ade15b42f655078f1e23044308fe10bfd54162d585a507ce48da6e4cc511b92071c69450eb9a62071c62b4f898c9e3e227b6c4510a590d5e9a2819503223e7c1d98f6d064e1bbc3a090eb02720d5c1188fb3257d4ede39f93b6aa07166c43e849ea9bf16aca6f85a4815318ec05455018eee3f2a610cc21092e37a28bcc21522f2450a50ac04314294f6639c93d89f9b19647e654ff8b6222c2a7ec4c9030214ba3fcc6410ff153d6a7a852ea7b3060422893d910222174a7dd4f7075153e62a593f6a9ef1ac42974f47830211447a387cf1f56203429786b11fd153d643087d303a1489e3249226a22b18d488a542b8e7250aaa79c3070f2907560ea92f6a9e337ec89f8c7aa74b16c444852278b7a4e928a2c6f1248e451491346aba35626ba2ffcf9d0ea217fc35553e5a7ca13fa9ecc28927b153be9ce852ea9b71ddca6d54ed8976158aa75c8bf1fa144f607f8155227920263f18808a6bf04ec11e935f09fd263e2d7898ea9d313dc0e854e78c8e3e72a72c5af1161212637d8848a9c746bca70c0f9098952262d79488a9bf110c13f85f08d071a0c31254dd808a010c2cd54db8cb24832a5bc451296d45863789160935b192432589aca9b316cc2d78a54a9af0c0c7e054d58e021cb2a69c3fb233d1de63bc91589ff318d47fc538ba6164e2aa68cf17225d533e0d784eca99b44dc8cc54cb803e0542a64c08d033d531e09a84eaa98b154c87254c3892e356aa60c4f718f952fe25d848aa97b0eec79a52cd88924b32a5dcc85038e35a2a5cc3850db21c52a5bc651217552d632390baa9671c0c39654b18efe41baa57c6eb0b1928067a08a00a95b134c45451c98dfa1daa50ac25f14291f163e287eb239152ae03f80b8a9531b743a154a7842a4a82456d0ab0b6222b2a52c3ed09d5528e31984bb0d2d0cce3208293076e21cc056840504660ccc24854a18dde0d5a875c3b502721bbc875549f8992409aa47c633291d527607f879aa937113c43a54378ada50da007c42f001d166e37b859aa2c715048b1419b8c3a066a12bc32f04ad443e370910ea87f1dc4a1f4347843e0d1a8ebc04323ad42c636b90b0a93308342a4855ea1af16c486b90aaa92f05743cd5495935e26dc20a89aaa87f150ca4a8743287e1ad430b920ca92b150c304860f241a1b0c29a4fc38a8e3f0aa49c6170a69524631f8882a7fb1c149fe548f89761a62a45c077291552363b89086a91701bc26254898c8a199a909c777242551564c885b3132907e60c781f8a0e718d499d828f208e0c3c83986950d3251548d352138a8e484aa43c28907413f063158fc0a8d710f454250d7a1ae51aaa42c30f2629520e1f18406a23b20347d5911ca9031bac91e524b8c6a196c925547f8c8e199a7a9c73f0ade197c7a9547d880a467a84dc6eb213541268248856a4d7056c93553e18cce4f8423a547b8dd6)) (q (ReplayFast.packedGroup 6 0x2bc2b7857305962a8c4cd825b04ee097459c838d16e12a8e36686b9086609bc3ca8b5d161200ec5538aa3009241fc0868aac95472c2401d8aa3025e41fc0258b1502b62ae2553cb6703422a8e2b78573154e2a8c12d827702b22aa25b3c1a1155b2a9c1b68aac96bb04842764b4582aa527259ecb090aaa29fa571c56d0ae2111c2038ae30d8215b42b786b90ab212ec2f390ad0e552b8e2b68571088e101c30d90d8907715b42b78ae2871b10c498b40bd8ada15bc2b88ae9088a2c242038a6f08c600b403f80d3013a1e943d09011017a0b2441d838d15ba0b2c56f8ae38d1e40d241dcaf515da10cc01f86cd0d724b3c2768ae124ee2b6c1359327156e0d8457243af875e2bbc40480af09422af21d7c0af094210bc40483af10762af655e81ad13c92af630d856d0c1615c4247840700d62794552c12f006d20ee566883b15492aae33185ea954b0364537807f08da402c04e483b83562b8a1d7c0af075e1b342b8856d08c61ae420384ed00d600ec0f2812f006e2b8a1d7c42f01b212bc41d90112562036404184af1076404405e82c9038220f4804809d22b620fc3dd81770c3a1b3c55283af168a2af459e8b4307a646ec2a38db315552a9636686b9154a533c5374aa583622bb48dd81b315492d562b78f74961315b42b8844516112d260b592c8968313dc95b4b3f941e27a40c0897e96770124026850c965f4e041be4b2582724a12277c04709dd2c8e804927c963f09d416e8f1e963b0b849564b1981ba49f2589c46d01412bf603f809a95930b847724ab5808609943ca4ab183163e7a52bcf331f61276630e860b14ad00de01b89d893bf00dc0f249938386071454344ef806e15cc2b8808d021e00aa096c12d16ad03c60788ae6871f0e3c21e843b16c10e3e8a88b7083bb10cc2188b70829b03747b7412d96ce165458940f195ba165457a4039a02e147a01acf3d00720dfc2b78a6101e2299c2b68a59215622bc40e814d025a25ac0ee86130ae213bc01a926d0562528c2038808806b00d41bf86130c160e3c1c8901528ba1a5a277c12d159103c64b581dd00720534309860b09de1c944b380f124ad13be01c8397072a07744ef814d0c261b342b6860b0d72264c5a382b10d2e4c3c277499383ba277c0d98b46825b00e40a681dd13ca04b41ca8171006a1b342b686b909d24c3c4c980f105623bd47a78047124e2d0459f8497152504b62b6856f15620a1493385ed00d604b2558c6cd0d722ac4274412d806a028c0968f9e956305c4558813907352ac6309856d0ae201e414094a3080d264e309860b0d2e1c9434c41dd807215bc0ee8afd13262ac41a68b1925ba2ad258cc03903ba2bf44c98ab106922b264ef8b469563077457e89930c3a182c1dd82c4932700e44ef814d0d821874367860b24ca499c16282c113260a047d4830f22ba05b4558837d15920f4c0e08b0695fb053401c81dd25120e4c1bf861d0c160b0417f830f140e26fc8ff89e692cf0e5c8b941dd876e1b3c30e83af0c1641644b59300807300e40ee89670d722bf436684ec962f187430582c095fb2c743a4c61d0c161d22516c27904b5259e4ef814d12ce28b252bc0a30589259e1db814d0072259c52b4a8384ea3c7a0eec14d0ade15cc57e8a8303b928b65a3868d1691077657e8a2d00724a1c0a686c10c26186c30e86cf0c160dd40ee8b1716320f4c82c9302963305341878afc962f28b40ee92870362069479083d3208e26f257ec60b0072187415f8039162d0d4e134826d15f900e64ef814d007249ec92e8b18807300e4943814d0d82184c30d86cf0c164a0c516827b061e3c7c1ba8353029e54c258ccb2715ea184c30586950ab21a5a585cb0d07aa2c7c2ca8b0a961b2c342ca8b2e962f187430591b2961312142034ab58d9a1ae42784a8384ea0c3c12d43538ade15cc4448a2d250e1b0436786b924f60aac1568353021a36cc959951320fd297e78f837494af4a1c36086cf061e0c541588f1f137a0dd2528c6cd0d723ea40b884ec93bf16b40a686c10c2615b4305856f0d7229644b5896714c216c453389df0d261a546b98729249e03e480f4a2d8d821b3c2b7857306ee22248b749df829a15b452c856f14c216c43bf8a6693b306b40d0907e937b1b0430e86cf0c160b044c9830f062a0de41e99473029607bc83f49938c3a182c160830f062a3c7a441d36d14b1066e3228649145905362b6856f029a066c856844710131b3435c84e8833705340cd89d90d8215bc35c88090e4e1dec9b686b90d821c9c3bd856f14c2202435c86c10e4e18a41c986451106264c33448838ef61b3435c888f10ca279c36d8b169013182c44188089327182c94486cd0c3a1ae417f82bf1f060b02404c56d14b1066e4ec8e1303351b1e5928b74871b09e478f414d9e7a0532126c07300e217aa0a6c56f0ada0534363928713b21b04366861d0d9e182c2b985710d7220241c68967060626fc27684e9088e17ac13f8279049a0b041bc8087021a00aa404c56f14c10e3658d856f0ada179c59181670e1e16b436686b90c8a29643148669111e13a44328f8b07da15e42be869f0db609a42cc838d1012450a363c56f0ada053436686b913be40d20cdd4370ade066a0f2c1a9025e06cc83f419b833616f42d78a5e833715b42b78a5114ad053636086b90e5a3cf40a6861d0c16) (ReplayFast.packedGroup 6 0x184c2b9807f25ce1e943d087992022097457d89bd00960b24015807b017203e406081c706a60d7c55d43af901200d436686b909da04bc09a90f716120ebc0d49284875f00dc4048b09088a1b3435c84ed0ade497c7c381dd117200ec2b68749075e35bc83f4749806e036c016856f1012111492f8f8724c215b42b8840708c62c2401d8573008e03b4015807b00fa09743a448b994d229f45358a7b09de13dc53687db838603c23a4c7ab0e9107760ee8b59087a2d6a3d5c16502ae2b0a3a4cf0f0f2a1f6c8048207013a29ac0e18a6c875f28449308a9d15322a345348a87152a10f40b2826b01b60e3e27b8a84806b202450c8993006a00ec30d856d0ae2436420389e500d604bc0f289d91f3d04b60228043162100d601b83af10121eac023814d025a00d43ba8a50825b202450c8047029a00dc3d58f3d14be264c30e860b0ade04b452e877f071e0afc3a489e4871f15bc023803b0c3646bc17090d913ca286c0978b51169a3e7c236808714f104b67d888bf10fe537452f880916aa011c50c8993071e00dc01d86cd13ca43dc0978f9f010e284445c8b1f15f604b48a780e302ca2daa52fc3af1012011c0a6870f14a122b636b88ac94a31b3487b926c8f5708042b143af901228644c9803704021eac1d78562943301e4034814c93271b342b6857321ee08ea3d5c9e5006e1b1c50b838f10121eac54e8a9915222a341388711006228644c98a9303522a2250cc045007a2a5421f814c93273c3c97787db09ea081c0e08db313251eae4f280370d8e285c1c7803f0f5628645288ad715b22b3c13880311e1e214440f4a51871e00dc50b86c713ca1eac50c803f0352069c5a38a1104e23c3c428881f1685286601f8b31166a2ce45688aff04d6069c018879514ee40249744a1782ca058c5994a11806200b453847ab807e00dc404856f038a1eac10382c90faa1f6c8088f75137a3c3c0188b0325622c024dec25d1e3e2bea3d5c1c50f562cb2363c0e3152d0ebe4f28809008e053403c86c10d9e15bc2b983af22de096c1768376875f13bc01b8201008e15c42b98809007604bc0158087029a01e42b686cd21ee08ec1ff8b55075e28643ae836d0d8e4d1c79089bc8d8f1b0435c872d0c26182c34b8b27142e038c3638a1108da29ec53e8a7714e229cc0b38031294d28465858a1094331b04404803b0d9e0dd458f88b88d8f1b0435c872d16da1b1c5314a1796420f545984a118ada15bc50b8a190b7a28421d7c6c10d9a1b3c2838db32566514452f414d80761b342b6860b0ae21ae420384ed289e04bc7cf4037806e27940d781ad0d9a43dc942412b810e02340de40f1820a49aa01bc809075e00dc54589e50ada15c40788447080e011c01d861b0c1615cc576814d15d2123c21c80e7010e00ac07e810d025604c455b8f1324ba056c12e827905062b6c56e8adf0062085407291d6829b15c42b680f115da111c20384630ade2c243458f751e9a20ec53785eb15ce2b8456f825d008a10c40b3814c81e3011c078844501da29444f2944115462bd2528cb09154d03c657a8aa515b609ac0188047007618743058ae90876279457680f115be49bc0728a51264e2adc0868f9f010e0b02528c0e5008e00ec41f8aef025e12d47cf846d010e29ba078cae901e2037c537808701d603242ae81f515c903c65528adb163e2b7410a80eb13ca2bb42778af515d210ec1358031008e00ec2b9857101e229bc043802b01fa043455b815b23ad03c656e804315da2bd4574843b15b609ac01880f11e1e2144528881f15c1294657a8adb15ba00c4078821505023d8421f92a115cd03c656e821515da2bd40b38ae105023d8421f8ae701e20ffc56680810ade2bbc236809d027229443ba87a50efe00d43f58a1726664782553cb17154b27945538ae115ea2a9436086b909de2bb4396871115520ab415581ba9553184c305926f0d2e298a553d27713c92a96023803b0d9a15b42b8844501da101c551827d026e4992551cae10ada15c4222840708c62c2453786cd0d722bb427684ef159a020404f87a52026207a1d7c037075e2bda54fc7a710a11ece1428f608a374b7416043af953e08348b8851b13c900de40480370f660eba541c62927451ece40480af157a27944048b090a3706bc59243af8ade3dd4573849715d215b42b88445080e118c5848a6f25ce1e9436686b909da404c5848a6f01a600b4222803b0ada15cc09c8aed08620ebc55b84f7264e056c12e851b04761c3c56d950904d62bd21d7c139015e01243d94037901215bc01b83af1eea2b9a3d9c1e525090ebe404856d0ae20ebc2228b09080e118c5aa8a7b015e1b3435c87b3157e012455284ec8f674b9c3d287bb0f66466456981a1155d266e0c48ab0875f20240578abc817b1e9c04d4037815e20241d780bd15c62af436686b909da05bc4cd8b3d0ada15c4222840708c64b9c3d0901122ea0b245848409015e00ec5518037034204bc09c907f00d21b0435c839b0ab21c9a01bc56f16362ce45418b0d025e245c01b4aa383ba2cf42b68571088a101c23192e70f4240448ba82c920121e94069802d007e00ec2b98aa320063c7c09c823b15f61e541c6815915852a8e01f80af00d209743ca838d02b22b0c086803693372cf42b68571088a101c23192e70f4240448ba82c90f4a4024069802d007e)))) (q (q (q (ReplayFast.packedGroup 6 0x2542304ae19f122b7e7d1908886af40f41ab4add8cc2197412d4adb82b204f256cc15b09ee125c01b412d808a04b2277cb1f09dd0e36022838c95af1be488e4a158062285256ac629244d2af63148abc94db128c5364ad38c2e54122b9c5732a452b4612f91789093193c424449382aa124a567c25f25c90f1e38383c688a7133c22949ad8c8e26b2566c0d3295504ce3778132958f1bbc8f94ac58dde47f2047c041011d2b0e377919095831bbc8584abf8df2432a55ec6451fa52aee307935293b31bc49c4461b8c364c621f8c6bb2415002e23483f10f4a0274000800b13b12ae694c836a825b038c0964ab78bf20e82558c3cd0cc2444a23dd03d080a11ea423c4c909fe442441a884682330df41ba811926ad2abe6b28c81038e380a556cd6503923202554c1c5180518de923905b0c6d2a9e2698a70954b013402487011f2d2a8e46a877911a52a7e026804700922fcc24b8cf2953b1ad435d850c95332ecc6f984691bc52a5e27b8eda952b05940b18716894b113425280b109352a4e5ce846d1a812a466a684971aad2a3602680471bea309424b8dea9517158c0d684ea86ab1bbc1aa4a8982da4a648c34a87950e2f642188bd0950f10bc21c8bd2912b3f8c44a4417864a105a411d03d2599105e386911e81771ec441180bb0016105a540c3e1085a0fd2122c215045616c41224a7f87c24b0a53ec385025129ee26987010a0d29e603980710bdd29de37a8649082a16cc43ec59710fa126253ac37322320dda539ceb918c2125c7604a718dc213b2537c64910da20d425190d294db1134324849894d70b2c7164a699e8226fa52fc70120b929466ee83d51cf9029e3208295014e0b0250cc1d325ed04fe0ad813e843b0af4161821d0475285e3bf9452942336fc60c84971b7922261bb888906f1279681e80492045277e2e8869293b300cc2348435217126f630486190589266e8d483d693270c74a21889892bb0c748b5494b9fc24be248dc6572a49242e7fa8f9c91731284a3f48b38c8e19a241dc04116892026370877f0e4d1eb602090988f57159480c47498a864e3a367c2ff0d811b360e48cfa8d8f35b460d8cee8d83190416046b980fe034c3d694aa8c3b1c340a7850b09ba1b4489646138e1a1bbc19293b68b43012c02486d10d860df22b8c04b008e188c30b82fc87a303b47b3408f8b422e9404780431a12474432086350c76184c6b3861d088215c46ab83d112151876047863b0c6a190401f8c0523a2520c6a2861d1aae03b4262461da3a2010c684808f0c6a18ec3098d670c8216845d283d108d2242a2d0c5a1007e49d4602461384f2110c2cf85ea8b43010c684803f180a0bb469d4571888210fc6ab84691a890bbe21f9482811f00fc602808f01d233ec0758d170086342469d835f07aa348a047c03f180a010c68491d1158e0bbc04743d18ae2199468b408f8196008c010808f01223d7c3e6842285df00fc60280431a1247445638ac505d20b7417793231a2e189406492a31ace16841e8869723564cd21e8d1d107ce112c48d861307a24cdc78543d1807e010c022841d07a2252c4ae864f2a05184e95191ab20ed168601f8c05008634248e8800500a22b1c56286630cca355c22084c508c635742d082e905de18947ad847d09ea48ec6a245a18ada032c2d0845b011e1892305c2dd063115c633180431a1200fc60282dd04ea542a2b6c0ed08824a5c21144ef85ba4a342d091ca875f1f7c992437ba79e04f20f2d13725a105360e392c4825b10bc78740c188663c3a055c0eb163901ee003879a80bb04043cd403b850a3c4a01bc439095e3ff428b4035806e202401d86cd0ada15bc2b886b9006a111c20384ed21ee04d4231925d00ba2c240d380ab14320534a8485eb1e9e0124023803d00961c3c33187ab0d8e01ec5b08b0516b22a6458a842f0062125c5bc407b91662b545ab8b411581017601a86cd21ee497440484470c1615b42b884070c36123c41d861d058100d601b880900761b0436686cf0ade1ae401a8445161213b409a80c10092079402e80d101c2036c03d8a6914ea3dd458f828106ea4a4c95993290a0d0176404803b006a2c2436686b9088a13b409780c10ae215cc024802b00fa15b42038463006e15bc096805d02ca285c53e927706ca3dd404e8b05162a453c1a9c7a5042a4f6a096c809007600d458486cd0d7211142768135025e03040f285710ae60124015807d0ada101c23190f706a604b4277899b153a2a645348db3087a027427a81dd953e145a096c5710ae6202401d8049005601f42b68445080e118c36686b909da2c2401b86c10c261874367856f20fe03b47ba807b03ba09740968db30a0e4ca41bd837505020bd2096c56d038207c40968f7314220ebc0228ad30f4629ea096c6c10d9e0dd493b8a11025a0ebe3ca9009013a29fa1a9c049101204bc5848037040200ec36086cd0ade0d841a9907f1eea4acc283932905c2154c594435389de06a454941e5901200d436686b909da030402490f7161202bc4ef92848183202401a84450d9a1ae4276812f026a43dc2b68571080e2c2401d861d0ae60ebc05780c11ade07948b440c1806e03542b78809088a497c7c381dd0f5649845848a1101822a0453e8a6b14f629c427b826b150903064048b09142200dc06a856d0ae2111420384630076) (ReplayFast.packedGroup 6 0x328c662815b01ba10c450a439187222bb22c4c3bb0b1113c607f814087d3433421083e909e13f8e016838e9faf4fdc065438f80820e3a64dcc9b192233445cc8cc5193e03846468041005a10c427b82671509384e0708e129bfb10f441d4ded865600ac10d94a09b5f36bc09487bd1e1e2d9c06b8b809b5f05840aa8cf6991b055c0b28c8c998310f42198cc099fb36bc6fe8ded086233f2709c0d7184d2dd619480a315dd162609c8b7d1c263f4c0de80f702e60bfc5ba91f121ee13ac36884d709b21114a50827d0b12004c398819e9fa704e487b84eb09ae11142429243080d384e09c81bf21ee13ac36884d7088a1214060d10d080d02f602280c08003058421e81291c261ef400080bc9f7f199417f8bdd163233927d3c0dd1f4d3ece5d38b1919cd2df61928b7c9f4f49f408087a50f76049a67ecc9b107633f27d2c63b0dbe162a7d1c03321713e7e23391bc9f2b0204713c43507c20b1a6d4c045008636a26b6ce2704c2392266dc6250a664e2a604c44f27352fe666d8d6d038e3022363c6c7038a070c5fc40078596001a366cf830d9a070c6024f8785d643827c1cd750d9a30927abd4cd01353d3e0af879a97af310c24b8e608e872e2424b8bd68dbb1db436e863f0e853d2e134826d1c213d1621a800a9e7b0a0c574479385121e4a79dc40b09313c661fd802a8e8b06043a2880b21e23c622b7c6ef0ade1c2c8fd4f338efe414a78fc55f0ab63c2e0b980f7104514760ad84f70a393bd621e82710e224bba75cc6bd0da213a2709c02f2319380e07481e126ce10826f1c0f90d1e1124262459d8436167402584470b0e0a8457a91849bbf04549ab4117822e48b26e9c4f701fe45ea6dfd16d0cca2b7a27dcfed07b2055c0b284fa8d9b07143664dbd9c3239e419d8cba982304ec61181c3038e30426b9cddf08e22eba6b2c4390a3d3576075882a9aaf355c5c980dd194d355e06f80e5171d351679394e684f3012c13c882a9353192c32486451351350605b875499cb36046cb86651b41304e67281c71825345e175907b0c4933ce227947499df16b460dc6f1297130663bf91169807117422f802a97e7132427f4bd389925012394c6ef07261ca25e8c44f0a5d2ece18e83a0974b480c42e47938c961e4a14cc65f05320f0412c91331fae023417e435584fe0a141aa4ba3863a1eaa5cec5c9284d2df61dd8f5c96f3028c0de4b75841a06fa5b8c74d1e4e429a5b6c28104fa0af25b3c02d01ba3c3a5b0c15b0a3a406c09f4b5d81be4b42442c567082a22123e2c04b04362c423d7c37f047a544a1bdc63b251d001e13087c50f5e02e4003800906f52d6e0ef8db296b31ac41d14b5793ea28fc4d7854f13a12d567a0898296a31c347db4b4d84e64f22128c2510ba63ee25a3c3db205e2262520cf4114812d160218789159d0c9e36190f684730ecc9a28293064e443431d823927092d0e39b949a96830ff4098802a967b17643494b398e0252c2599c23308f613a250bc6e10eea1bf43954947888a220607984c490df111426248418e0620222bfc4c32189137637e94da80633d04018439989860c5c34d403192be24844a880310afe24c426e870310821b7c39387750efe25944ab9089117e20bc1cc90071219210638189470b5e21022bfc4dd0e0215fc420c80912ad15fe26e8951124216bc4a386df205a1dd44b286f7284622fc4178399212a24321ccc02d006604de226862b094611d2018c4dd124225440188033026e255c1cc89470c5215f443888b7108222c44988b3912ca1bdca11439992a2248426e813712ae1b7c815877512ca1bdc56f8931284622fc43f889108122ccc46b8549029e142209bc77f026e251c381906e826f04dc438884111622d0449841378efe1cbc4638031006615f42bf862d0daa1b6c486872711f2285c3618399062e04da26ec9511242193c0198035006216b459e894709ba235c5a08931082a22c4424887b110224e44378fe30afa17dc314862d093e255c48680b7282223aa5a0c64f006600d40188b3912ca1bdc3a688bf10ee15f42bf86290db6255c47c877f097e105a59ccb392426255a26ecb3d128e16b44908951168221c442088b112621c042a4814f09ba110c2844b418b5a231c01880330afa18a43168957121a1dfc2f285e3097608242b14b3d8b5a24844a886df0bbe17644ab87031672259459988d709ba24c456fcadf116113762a4814f09b92cce59c89650ea6453445d8409082a3eac4988b331272114459e908b12052cf601a9141065a131c893852e9673193c3ba889f222e23ac47c83031e92235c05b8b39220a0f14481889910221fdc8a44b398a8e24c42a1884912712cd62698f7a96671c049da4b31806200cc36d858092a33d044a84b2d876e0eb2594c0dd04c22c9e7f98b18964b1bec20a864f08a213247ca8498841340f41044b21a07a3cea199d03d066504de81e8136963f40f49d84b1da07a4d3258dd03d28052c5e81e936e962b40f47a54b11a07a4d3a586d03d20292c2e81e9002865740f41954b09a07a439a582d03d24912c0e81e8f44960340f48cb44dfa07a137a57fd03d1f492bee81e8dd295ef40f480e4887a07a221a14ed03d05392bd681e8fa695df40f47d94aeda07a3d5a574d03d1e9d00ae81e802a871f056c1c74ae788d22e8a572c93d12662494424895295c7)) (q (ReplayFast.packedGroup 6 0x2f2a1e4cbdb0592101c009882b15da118c86c819f0ae20f243c0870f014233246618ccf17da2e5c64780df15b102865c384af01421e943dd87eb19464664093c129024e05840068d4923c2341a257ca87171e04a43df88550a3e12bc5ec4b8f82c205545d044af82521ef43df882910aa12bc28f8ee0970f016c02b81290f7a1efc3d388550a3e2e1c97380df18e52e1e5ec80d9170d2e160969243077604e40df8b75814602b41dd813921ee13ac26b84d91fe6101c0358b748ce303dc0008139066e13ac10785590aaa2f6c6568b810f6e1f047348d192342398201ccb8f177e2ee45dd8671170210ec0b085c700712e0e06980df18792e068cc812902c2344a5bec325072119c63388b8e964f4ba4735467197062efc5dc8b9b01b219c258cc0d317d52b967ae86d121ed2ace5598ae501be03645c04ae5975e034c60f4ab381b6038c06a8b84952f35dc61381c919fd1ca638187288ce310ec41d466f808e039c41545899b6a305c61e43559956329c5c7846d06a90e4609c83911eb90d566548ca71aae32245f48ad9194904b6331812d077604e433881bf0dde43dc27591c30cde1b44223840506aa3d7485685890e4a2bdc07a8349238d19c61dd80ad0cdf04e487b84eb0da2135c8fa94a08be72b9446d45eb841e084441545bf8ce217cc337400196fa0e4c0004589877604e487b84eb0da2135c26c8447294244348fa85eb015a215c320861927a62c02279c44707c60bbc2e5842280030004096c663077604b21dac60d0c3e123a1a4c65f27a508a614d908505ed084e06b8c1e825b04e487b84eb0da2463ca5040098bde54a4415400185fe04e419b858900120004672812d042619946668101024e1ef43d38fbe84270cdc5f18fa719b104b610986650002162409681b11d55084e000812d03623ad20f5c213048100061da84f3025a2df4004858902720cdc0de834921ee2e9c137866500022a5c0f5843d0b7e2f641148e1c952f010413782ff1aae324c5c98cc7005a10f40ad8b26800309bc6458b9f01ba00021dac139025a2df41da80ef036213cc137866502e6162487b84eb0da2528413e8bdb15662c64017815523321ef454b8ed9060e02f254bd1990f7e21540aa843d0aae2a5c28b4b198272155c6644ab396fa04b40b980ef027213ac0d890f70da2528413e8bdb04de19940048589191633846a98d47005e058421e91bb008a1ee4a7944f3956613cc0968b7d001204e419b81bd069243dc5d380e518ea328c3de87a71f662f7c41d82671af22c645db4bdf887212ac5ef8b5d1b3131d60728b9919a6324464f8cd108da0104133815b08723dba5d3c4d909a608349164ab396fa04b400484f3174e0ed407781b101ca05cc09c90f709d61b4426b84d9294209f45ed8c75191a01841308c97156638fa64bc0ff0aae4a6c27b8ee8991b03fc020883b255e10bc7714c7597b603946738d5f0202353c0228c7497b7013421f882a974f04e42ab8cd489e700242c48139066e36546658101024e1ef43d384f316322f6a279c3070b122df409683b51ab206c409c8ccb21ee13ac77984d709b2134c279883b04c238e4559c0a31fe513ce21890cd1db90ed60b990f709b2134c106815080130ed40048665025a13cc0d18589027243dc27584d3060e09bc19b8001107610f421990cd1db100066a98001173d0ed6004826f0cca04b4279858905fe04e40d190f709d6134c8668c9a80132df42c4812d0012039455984f30346069409c833721ee328c26b84d90f7a1e9c1da804101fe2e9c5ef8c75860a4aba5d3c0e51eae028403e846d09563fcc41d82611c850ed607283b489e751945a440099566068c0d2817302721bbc19b8b6917b63bdc5d380dd1ab246647ab87bd00fa002403f87a70fc613cc63a80a11c3e011c074847104fa20ac76b842b09da0fe441d84d91bda098471c4ab383460bfc09c8d5717322acc6698ccb08da02843d29013174e324409c90f709d63344269815b0872145c27b90cd19892e9e01a8a15882e2d221dec1c719c10ed65d38b131ac50e4613e94a083d70c1c41d412da3e216245be82ff02720cdc33194650aba158c87b84eb09b204b4332826f191a546450a81bf077a0ed41a481eb01f632741c890cd193600bc64b8f631b5236ba64dccc11935327613782ff066e10ac21f8c9b005e325c67a80411b5d326e6ab8b93198e322c7f18cbe991b43dc26c86d10d9204e427580350ac61574a3281b9077a0d24646816d1ed532366468c9719ea3d8c6f88d71253a13dc8668de6992f0cdc070815d02523fb43de8e171a6a44e475f4c8d9926325c6638c9d191a322c07091390386473250ac1ab2a3243346588a1504de03847528dfd1a55285667a8de71ec637c407f84f7253504b687b84d9027213ac2c485630aba51948f88b7d05fe0cdc6fb812d037e06dc1de83b5069254640f580fb19360e448668e1b1429326e331842b087e326c1828fed107634f20f5c1eb299104b62c48df721ee136426b813909d61574a328b7d066e38c41a48f3501123fcc866951919fa32dc0178ca302ba1ef41828ea9025a3a827f9c04b1bd938c687b86d102720eeca504df781c203946fb4e1b866e328c3de87e30cc63fb471891431c353fb63ae8fec9ed71bbc7b5854b1fdb0e4c3c04ca38252124c0b08d5e942b32446688b99193e) (ReplayFast.packedGroup 6 0x4c526acc6110c321a5a117cd87038634d2110c22f044134de69b8d889aaf2bbc876802a9a9f318c69d81c71bb535362de8ac097a313245e84ceb82b6059c6754d1f82c6055c68f46cb8d7e1b2c1bb469d8992114434e4d3d9b5637a25c6c6c309d1215e3208b8d10ae124414a82911e3134e62229184826304c46014d2f89aa29c2695c4331db1345637791fa9a270cbc1bc4cf782b233da686c1c71891342e0d384ea9a131b646834249852e0922683c6f124221c52681c6d70e2933fe32394390a5d226e18e889a97471ce45d14cfd8dc2434267cc6bb0d861c9a674d1730e4d339e148802a99cb461ca594ce38dc243b2342c45120f2508a33cc6790d0931fe63f90a68d33183c30b869899bf3c5c89d4cdd84de099c1308e0c99ab1bc418e94711e35334e32c935a99a335849ee8d9a8d0b1a143124ccf9aa235ac2ca8d0a999b3bac78485951c891686559898b022a1682644c28f2496196c6444ccb9bb234e40e18d8a977b038406d8bbc8493092417b4c7f901e201490c448d8c661232189cc7f038a366a188c311062620aa664c315062e20aa663c7350dee42cc7d84cc58cb6330e0619112998346fc34b448d891a1a6265fc5cb1f4932de18e86f722d532c6314921c995b40cc16c4acda5ce45dc56642e385ca3b9216bc2d705c61892655ce011ac2071c63f4ca98d7a0dd2609cc671a7e07246c74c0d982630340e38cde982707140e18bfc8d9b1b346098f82994f0eec7b94ca5a8aa2662651d4bb1c0d1ede8cc87b70f8213c264fc0df1e8904663688118993b34bc6e74b1381be2c4a16dc27505b51b360bb86cc993705946b2451d8862147253fc42d14fd325e37d936089e30554278421381c2084a2f0c25f23010dee2f0837a95bb09cc56e4c938c564f82648c65b20e50916132824490fb193c43e4b1b8c822c6a61acc351a19323e50085af13fd2f7e5ef8ec4991b35141d14c6d808a00fc6364c8b8c1a187c2484c8984f20bd2528ca511cb931d6320904a98e735346b385951a11001e6dd8c2701ae001a0f2c0df03c931ae0cd8e7a975b3e4c7cc88b295332eb454c4bc3978611b42388e7e981f182430882f4975b2eb46b94b85970a038c0708e62970b36e40728df4846f08dc5c240fb81f6303a623c30d061620aa601cc03259530f637c895c86f708dc1bd4c37a3ce19b25cdcb9b1c01308e7038d9f038635a260fc48510dd30760d5907c982f03640728c429823037406f8e64981f496c4154bad88da119c5d64c0ba1d637425ffc39b20f92fee375863b27152fe606a80db17112fb668c8b07195d001e6dd8c2719fe001c6d84beb8c820b0a5efc6651da92f6605681b69727190414882c08d8f1824a3b45898b121b1a1decb9317b207141de4bd9981e070c5ff4bcb986e35f40e48d0e977f31dc6cb81c91ab52eee2649430955b2ab46ce4bb99bba2ede8608d8e975f071463347bb983a1eec0e281c317f52a5e54b8baf182a071c67442cf86060b3a5d7c1c50386301a5d3cd1526e235fa5c9ccf5183e07246b8423184623602554cb9318222aa46114ba18bae20aa535ca6b1cad2e6e6cd81c31ac12e662cf8378972f116c04b42db85b60c625cac6610eb6503a5c9cc1119c52e469a5898a95bb086c56e4b8f85664152050c283014129ae5358c60895f12bc6e5434f869e0b0215ac2a5056a18925c6c60f21f92e2e30494288e371cf49cf93fd1eb63d7a247c641091d1c6638c869f0e352e1e04880ce833739641ea8dda802b191c0cd4013802a004c0cf4b858dd6476a5c1c60f27a12d1e1818b4697034b5c375823a96ff06dc15881b896eb53649bc8a4e80bb057402e4b6d8db647ba58cc27d07352ace0108ab295cb071c62e4ad983d2023417680ce931f11844c5c023271926264c7898b0b6626224c7c5bd131d2ace012819e950f136426a941c94eb1c2453a4a158e12039c0438fd722e11eee60581c719b912be2578e708d930e441b943c980820f222c4c0e10b111b1e10985888ce3038c06a8c468427039410945c1902e14fa2d0d30b005512be1ea8e4c88570f341b943c9808a010c6814391809609d44154355988636040e48d1885bf079c6c042c79b76310c0e38d18846336ec0e18d18825b319c6ee81c71a7d002e23492a900161e942e090bc824f10d416340a1808e357204dc0d11566011c41540398d8e2fe2000c12d24860eec09c80350cc62e1400080f71fa62b940de8b6d02e643dc27586c90da2135c2228a152942495441585a108fa19c418c82e3054100065c2812d24860eec0008139066e43dc2758b750da2135c26981bd072252847ae8b49046205cc1088bdb0142026c01c835523aa2e0c5c084070f7a01ac3d3919515dd026e09c83bb21ee1b44a50823101420e445c286630422083426991f10632026c2ad889f0aa10286023812b15dd026e5c28663025a490c09c84eb16ea43dc26b83bb0da20e44a508f5d02e6155c8e1821117b60c6486782c9055e083411884d3037a2d2426c86c923e23d043778035066e0f24035842b06ae2bbc9c5807d05be0b8c33087810e1e00c40508127095e026c3d0901117da33e48ba44af81be2c62093cb9517162e4c5c68b9917222dfc06c8265071d028605084af150e3d5c04d87a50f761fac0938ca2950f12b40698bff18d6374c63944af971e04a43df88550a3e))) (q (q (ReplayFast.packedGroup 6 0x126c41a94ea8e8b202c0c08b590e890e7e1cf852ea0df18ac9ae505b81aa038c24d437d841a0df282cc7032961282e7a08a0a9e8f43843dd4f43864a228a3d6c4510caa02dc8928289030241047a3881110263d0c07087f7106a1f4426882d3289643ec0e88261085e055c3d650558e021b84829c4d30da5412e2d988488c0f15942de860689f31be47cd84c909f1411e880912ea08b1b641c2871699cf00044d141939e22064ca698483852a339a23ec48308fa189205dc0d9092e02ea449c15b01fe224a741c4f71d0540f60f783789eb318d47ac48a981b6403a26fcd99202241ec7f8437d8a9222a4368870d029e0f2ca2884df04a60df23d7c64b0f5d40d614483a90d5e2d0a423c415108d40be5178303135540ae26993f89f671bec43e442389b61304386922b0a16108c0a48fb29a2f0a4c7f942f1a0d60bc468b502986f205d413c4d6d81da424a01ac0351ad9408e01a91d28cef00d433b47bb806a1eea792c0351e490aa601a82a88e3f00d438f42d7806a0b5a344c0350d11359601a8d64856b00d415a4679806a19e268ac0351a29168601a85a0a03f00d49634b8f806a2e3a5fdc03517f5336e01a8cda845300d41144d17806a345a08bc035022d167601a859c957300d455c4a89806a2a2220bc035082d0a8601a82a0a03b00d48c34613806a184a80dc0352a352c8601a8b20a03300d49db5017806a4e2a648c0351921405601a930aa02300d499d500b806a4cb216cc03505b1400e01a919c9ffb00d495f4ff3806a48d21b5c03506d53fb601a91209fc700d48884ac5806a2b127ebc03522813f4e01a90289f7f00d48d248a3806a228a088c03502213dde01a8f769eb300d47ac4625806a1892369c0350da53ece1288b0c853f00d414f4fa7937626e44db94951e593e0e20a944a8c6718cc9184f818c8e193452d4f6b8c2218643494f5f94ba105451f4f5d8cb652127aac6cd1aba0db48ab4f4f806a1c048328a5f151213cc28640399b6600e27a2c5c515091bce37983890b761c521a7c635051e0c3c1a791149c6338c4796c6f31e590ca67f98328995b3b9401a80eb19593cb6322943a9ceb46ac5004ce5806a33926edc36d22ae0f4a6aecd5d1bb50dbe01a836e9c3b0bc41e94e1b894608ba70bc0711c352cce3208b329bfb194c70e4d618ca639d268fc4a11ac1133e3478e16861b0c342674ce389ae338a240c64b1f01046636181188117022c2404b2982ca347a21ac65f1bf9002e21a800a94fb00b4594498f82ba29f21c7c431071d025604a898e972b1d645ca4f2788ce12d278cc27d057d3c5e0f98db2827f1f1c09f4683969a0dca33bc6770d0535fe57784ec9adb1cfc7aa4b879afe35b23ddcb870c490ef655487bb08ce0ef2373d08d0dcd3bfe35e923d068d3bde26a90f29b8318cc9f84cf7a1e6111c27546e78dce421c85f4ceb99d6347c67b8dc09de71c341bc42c3857a511416147178de2484438b4e3383e629423f5c7eb0ff5146e7198e5c891b523c25d8657091a1844822448d8d3618d428d848c9dc7143417784e8945b167c516448189020f92705c5171ffa12ca659c26704da098470542bb82ce057c65942a985520aec3124b99973252ca6bcc6b50d76142a6b0cd6108763bfa53ccd790b3e29e2675c16519d53b665d08d2c9daf46bc89a8390974317545d04ebf88722a12754c4d509d93a9656e82c0843b190410e4cdf870a1bc466f4ea18de20e1418e921f2369374e36884c7082a1bec4228f8b1ba539fe37090d49ceb252ca434e4d889a18ac43a41458b5a393208fc145023d2cf63178b3c8baf175c3964e718db60e146834cff899233fa731c37d06ee49b45764b6d87da2db2212c029084939662db82409ca33f9c2144e4da00e3832722c64f1c87105441a887f093e50cc7c4478d8f1a1d4a599c6e11e5a10145994e3f8ca2105457082cb093d38e632f93de998f159c6634e31a16a4f0a3d7c17706064efc408880b0fee20647c087af07ad387e228847a9c3b0a243a74e1b85b60a0c9cf4e17a26a2c0a706cb7526f937f612785d71a590b3e14482ce9bef0984120447baa0e53dc6ca42339e5a426c119847a9bdb1b7c3934de790164f9ca154cc38cbe09542d54b458dae489223dc64108f50ce643586d90c5216f419c87aa899f197c66143e78df646b49af91ea874f0f9c571433f8b661bcc2b387390db20e1418e94b91bce4d8c45384cf09a2203440183a7067e0a341458b449bcf1b649074dd78dd6509a6e9d3e51f11372e20a8a6c9b6b135c876457188be11742b8802a9b6310ec9b94a6f8c5629ba6d7c4a32a5521f620a887c95af0c7456b4cc5863a1b649ce4c8987960c3c6628c889b531cfc6d44dab827613fa6d4c4d50add366e37f86df240d366632d830f26b536569288f9c9b1b36348444d879b0e373a6c6cf27277d362630786170d252f7e5ef8e5c9b0f39d41ea8e509aff098c1368e229afb09b406b8f4e9af3110c9528278845f08bc6ea4d379a6e375a2eec34d0735176e2ee85db105535de040808317111a2683d86890cfa4bfa34bc60f0c2e1a5a5cbc29b172d35ce022803f18dd35c6275844521e5359e8668f5b25211d1e3188746998318cc6604d658e0634526b1c44704f1358621e84391ded0b5e16b83d29abf1f2c01192da9abb4d446c6471f8e461c7c3694d5b9716) (ReplayFast.packedGroup 6 0x2f04916802506ca388c021814d0f362ad412f8e6f158638420a6d171182d00de2aa8e65044e00da07bc0f7237636040ee814c844f075460b41dd834a39520e9c4d31ae100de0058d19169213d40e9816b022a39ac2aa92f11cca07545eb803708da0b1a0a6c0f71c9200bc0058d191b76157c2b1808d2642140459381290006077496f87d9070e213a07bc00b1a321ee43eb80f71b76157c28081dc81ef392407b8bc10f7e215440f8e6f0f7a1f8c0058d1902d603bc11384490299089e113800b1a32392407b8bc10f7e215440f8e6f0f7a00bc5958e650ab610e40ef851709ea48b416f923f1e1e2e1c7a5836d0b0a0dc47bb42df801634640ef9170844f392407b8bc10f7e215440f8e6f0f7a1f8c1138e650ab64b8460b422781de002c68c816b08922c2c13c827f1c46089c70840f78f7e215440f87b90fae1ef43f1812701ee036c1b58dba81ef39bc0058d1903ba03dc6dd41dd811a081a07bc44902d603dc0a6cb0b04f209fc7118e110676450a093c7bf10aa1ef43d38e6b0016346473285630ab610e4236816b0a2e2d7404ec4f505bd01d63d2927c801705341b58075195e002c60883f680170dac3ed8e6b1cd2156c03a8caf0016399421c8d81020a04ec04e926b03820d5497092d9178201f4969409d86d61f6c7358e6900ea32bc0058e650872056c0ee400b9cca10e40ad8d8109ea13dc73081ad17823044040846d013a1ea442190cd096a397c093800b07be48dc73743f7835a2f0203ac7db1b0239ac0aa810506d6399409187bd0f4e39a42ad8439253613d427b8e61219a397c2338b5d178203bc9708c1700ea0fda3edc7db034232ba3edce6b06d639940ea8c4302aa03fc16387d5a3064ba21b5c5551cd90b1e0d18bc0829b36ec0468e6d0ac605347348e5f058e43343ed8e61195e13dc449414d9b76055c0468e6b1cd20dac62180d5029a081c65787d7131e2f040d3929f1b010dae7368e691b76023409d931f1b020dac5e0917103ea2fb40d98e9c858f152427a85551b7602340b282c700b62c9c1038d190faa1f040a142c78aaa36ec04688a9178245c416348a98aaa36ec04688a88fb734345e081a71b024334730843109ee1f6a686c08d01b64334730843109ee403a1b5ce6b02ca023406d82070fae263c72f87b90faa1f048dd8caf1a1a346408292b7254e13d41b54d0d811a2c9c56c8c1d89ea403a56ccf171cb9263e21b920486d7433473042c7988608c606a900e818f00a4960408d95b22f044c781c10402031c11882c71a3239b498f8e6506d6023474180411a4230740b88e6b08da3dbc12e918910a204e41cd870f193639a260ece6b018e346465780ff15b22f0410082c71cda08c498f8e6526421ef43d38b1295b3031c10091d9058d263e0638d191cda080416381c1046241f472e81a9195e03fc98f8e6506d602347418041292e2b645c3436b887239a2063ce6d1cd2031c27a85031cc2263c6c08c1d195e00bc2808431008a34841b58a848a03036c06a8bc125c6310a1b5c1c1018e14047988b2b1a1a39245c382711e9639bc2c2814906d53436063850103822cac0b68a8906ca0d743778e2304ca39bc38f92b8983b08040d48d0c931f39a406385031cc210c4022850109ea07046908b2b038a310c72e8361131e3074657836f09ce397c0198a8501b63a0c0438bc0983b39a4218929c931f0db45c340c7838208046d980c71cca263c98f92e3036d263e73480c71cca2c9c0e08db31e6205440b68caf247e310c06a8e5d06da2e1c4c74b27886e10c472f8e6107c645f24c7ce49005e34840f5cf0f0f7a263c5b540c7838236cc798815102da39a469082010872031c0118b27247e310c0e28d811cba0db45c381ea964f01bc06440c79cba39a421c80e303823cc40a8816d1b6632bc017806f00923484100836d1c462e1c02187970f321fbc3d280c7188607146c081eb983a038c657802f0f321e945938bc0818f031c043808d178249f46c040c7818e00ac16481ea9e6304546c081c51886080400f81c1019203b42b14e8381a20322690c1651cd1343683e8a9186c23a72412d28120f6404203ac06700ea01dc2f543f782aa03fc41d812304ba1ef43df8ae917b6209442a8e6f1cbe0fdc2e29004844f08545488227195d2a460d98e548a170524386850a90e73a0c745433595223012199cd0d1a41087e1998293076e21cc10f83349deb036c0698c248e77059c77a4335876e0a4c439873b04f602b419a820f0bd62c543abc3ff09150cd679883b7052621cc39d827b015a1d049bf8135162a122c1ff900b199215742b187570e061e020c8c33503223caa199c293076e02b41999168a0a33d0450f4f4f8986496259ccaa90756314a25fcb390c661dfc25f86e109a63d3c177880914f53d3e37090c2901315247a746338c6620242f185e50efe17aca764633815a20242d6877f097618cc82890811b822a9410685f29f7b1c0c3bf9062901342043bf84bb1b123ef440481ad238542063bf94eca0ff038c9f150798332300a83bd0ff08a221643fa4da783021144a7d4d018a86262c2a3842093fb16cc2d789fc985b369c61681c71a014186830901e87172a541c583d8a0e710342dc914c9b9b438ca5c4d9b89a629ec3708d9b19ca13cc2744d9b94f6134c30a86e11fce13a421f8f75080e366c1b28dcc96b3)) (q (ReplayFast.packedGroup 6 0x1c343688b3a9213247c4b18909077e2512484c04d00925394497877b953a3cfa1a4c77b0efe256c7d888bf10fe0d2449288b111eb2a9449943498692244455289331b5e2492454cf21120d0d262d791f91291030606087750ef625aa060c009006e03041a4863d9e8225aa1a4c5930ee2152c2a1854712c6256c2d985f281831df43bb896a806f00dc0608897122d030601b80c10ef62492060c037122e54a4493891f0032005c00d801d12321bc4026804b248e22f443580c1124a18f447894b90b5a4eb2060d247117e21b449289090c5603042de83bf12290306025804711664ddc17f8f5111bd00de0048349006e03044a7877b12a503064aa80c112a61df44a685bd077e24fa060c557248a22f443586f1297203021a4c89700d20d24a9487811152013402593ac915301ac1df85f0869354a4026804b0ef60d2437f85a90e4a25ac025804906f20c9419687531176203448388ef113223f2060c8f507760302439c067009a011c0248069066e0e141cd8d1d1a36125c5fb40c1803a01ac09c937f1f7603042754335809a011c0248d531802125c6a442659e821e0201bd5290ee2254a004c067009a012403483352a521ddc3ba8009129a253ca96800112560e6c47a838510e6348a004c047009a0cd44f1806700ca01a43bb806b0eea0024025803d161622a44c78c6f1c6a3b6c1328ee102b62c840e381c9151a36440d18ee7006e2f52590c55d041a234c2d988d496170134025804918e5278e033806500d21ddc0358775001254a40268049122e247448f85b32a5a000448988f107360e144398d24866b3d044f18047009a0124492896b066a114402380492a5a24cc84484c9161622ec46d8fab041a51bc2974b0b88a201340239089099222ec7d5852f03924bd2572c4f718f5278e7a089e312792b6620a895293c7135495d90dd003a01ac2ae81a121e5266e0238049041a07e24c7c04b008e165461884971c6d22a602680471dd2320c24b8ef886931bfc1a44897809a012c449c65722a50b7e331806500d20b2418182de909f470c87784eb0a0e1bac17741d38ab6157c0d081d28fb746bc7d647d98b663cb49b585be8e3f373444c45ff9c2e0c622a6c6d90dae00044eb432b8dde0cac36945378a8614e429b86170d864832280c5432a3a518c2a187750eee43747e386170a0228c450f8a0514c618ac251938f0a9a26ec4cc889727f514062a190dd0eee14044e38a0313de27a41c2862b09464e3c4d293fb0606266a280c5431f8e185c95d817721ba1ddc9c7854d0a020e1463f90a70446202c40c83d705fe469c0d58b828a0327844e689c9134625dc44b94d689e318aca5c921b26b9139e05b94d7112a10b222cc70929b510b6324844d0946126a212c651016e2d621fbc3d30e7e116432082d7280d00e601c81b887e710544e843e18cfa2e2a1efcffd0e550e1e40888bf0bfd0dc67a089e286d737545728d3486b318a436d857886ab09b4138866884bf1c3412f434b870a1d14a1e433b9bba2ebc6c742299e8e08a406442c789a63b8a12fcb3b164102960528b96830f113c67f41278d6a2e3205ec049180e315c05e825f184e0b1c5f881b30352305454b81271aee04140c342c7809a31c40248c0701fe31f427b84312535097e0268c7118ae069460a8049180e06bc12f8bf0817b315c0268c710092301c05e81af034a2fc460a825f990a155463b8c7d085e13dc94e40bd98ae02f4627804d18e2012c6198049180e48fc613815706760d641aa8bf1069606cc0d48b89182a0dac093802d058e1f1c615825f1e1d0d665fc80e10562002a1aac049160e301a19dc049180e309c0ab839d18ae019c032806900d6070454b8ca3025a081400981a90a622fc401780bd189e0134638804b18660124603806700d22a8491f836306b234541cd870f0e3e321c63e826509ee4fa2163c02d1ade15d40248c0702ae0134638804b186648fc1638c690b0e321c63e826509ee51aa163c04d18e20dac016923f07c22a043f3879507e611c464040bd8092301c1aa80bd06760b1c5f8436b886231f219dc139017a0d54024804d11e605663868f96817b0cec61580bd056e315a05ec33700360cec6158355009601246198263180e05640268c71247e2e24016836b17e213c43e38c570556002c06e8b67017a10b464392c118d10dae5c483550092301c0ac8c8106d6309c0d08c15020a32140a087c320122c4c2aa8c7686d7315c19d8c2b06fe0aac91c433b86aa0124603833b17e2315c0d781b30352309c5fc92b718290d560248c07009a530463842df8632002a163d13d09e1089e33e8b8e83bb01fc0698f56829b03fc990412782ae457a07bc443145a167c212408d808a00cc21692de806f034c016903b25d1002e0058d19006e39a40b28dbb02ce39240b08caf021a02346c08153165639b42aa81df25e22a247328e6109ce06b472f8f951781023604681dd1b75023669080379cd239b40058d19006e32bc04681a11b0239ac5ad855509ea399421c81ad0a2e2f04426846d18224bb2046c00b1a3236ec2af8563011a14045938c1d001634642af803715b232ba04ec44904f100de0058d1901ee05b401b8dbb0abe158c0468501164e3dc48078101013900de736800b1a3203dc0178b2b0aaa077c5448e65087200dc6c091bb02024a743dc812709ea) (ReplayFast.packedGroup 6 0x5c0238049033e1b3446d403d869200dc113803d047e0eec7a4889f045508fe113889f1e9208fc46482df11a508fe0328069113e0c647a48019002e011c0248245033e08fc5e5890106062372122c5431d6508fe00c8017033e36140c0893705be238a115c50112b624f446d890711de24941819040844f502c22c82270032005c450819e844f089c3848fca844f08ac9098659001212ec01e95290e7a005c00e85550a863c5411381bb056a3cd4033806917fd08ae9098659001212ec01e95290e7a005c00e84dd041611842aa823f03760ad4115423f802e007423082278012089c115d4490b5a17ca01ec03d00120194035908d098900f6a1f948d2a521cf40048017003a01a403584bb0cb21de4318874708c218942f682270a1d006e026804b0b92169a004c009007a006c11f822b05be011c05e804d00960d24a4888ef122218ac19a82ff1ea2254c4928fb1094622fc76f886d048a4d7219ac04d124a3f0444588b71f623c344a9423f801200f400d822b0692118c16f8047017a524487280ad21b224f44928335089608fc9738acd0f521d4c0e4881711763eac29f852c869352444b54335809a011c3a18bdc845752444ad401b801200f4a94806900d60cd42f7801b1e920f141df8547045623541a488d10b660d32115c01b1e920efc01b822a878b3d2400d8037009a011c77d88d3120254a44a6804d0032005c2a38543125a24dc0cf84150302364a00dd529122e007400d80170032246419a891f0b6601a403585ef009a012c1a689130a8e33321a6c04d009601247768e4109ee333a19ac019002e006c00e83351232227c16f88de866b0cd47a486dd11b50d267a488ce866b0d3401b952903820efc2a18349125623fc4948567066a4f6431394a912650d260e08037077e150c1a68047078a0d2419a43c5aa52280449a84c9113e501447343bf809a011c77d434d809a01242a38508866b00dc19a834d11c10cd601b8335069b08ac84843358dfa23a419a884911c6150c2ad40378e120f1401b4349816e02f219ac5ad0b5e1c9c36f88e4864f1c24818403d807a0024762804d1d7a10bc02380bd01b2012469f83270cc63b2c27b815b1c1508fe02380bd009a012411f4327807a00240268047028202f211fd4c31aa1050676284971d79042e24b81c71a6500f6004810b007a08fc0048047017a013477d875f0282502c46d80b704563ebc477423f801245644b5422b808e02f40338065009a0124034806b0a86004c5df84971aa207246c9403d8012456401e41418012456201ec03d0012011c05e806900d624943a988bf10fe05041158949112e17b411f8952848b125c2ca8e3a847f16c49d284971df908ae01e89628427013402589491a0642ac2d685a712a5050601e800912c608ac10986d911fa013402380bd028248544a983632692012456f8b35126508ae1bf838527e623f2109c651008e02f4033804d1a0e05042d6869b24863ea20a0ce89092e3a1201ec009009a011c01e8efb02174564492403d8c661d2c00484bf007a1544060c20d0ac500f600e806b1a5e33f42b181a12596101c30b8b3c806f0cb43994011863a3582006d0071291002601b80c106921dec0048a630efa258a004c77b001a0efc004837f00960124192832706f10036492877d1239002601b800901823ec445e886b21560cdc3bd88730692230c40e88bf10fe230437b85930aae011c034806b0426224441b88b10e2a1c6420684110d461a9400681650a2e214c42687e50f721f9c115812907ea004480785890ce2035408581408023059428b88550b2600f41028a8504c208fc0088245008e0124034806b189a30d4085c68d0bdd00460e381c5016a042c00842458dde011c024806900d605042f7868d1a2230ec5478be909ca3ff20a0cbef069a30a2006c49502b6145c429884b0fde1f040a18141265600340e68df707b9084e01b800901823ec419b877b10e622fc43f8557009a012c01e80470b5a16ec2dc88c50926084c19a8d3d092a056c9e387971e1e2f943f787e50f8e0d340a184151f1209146d14335807a4b7c0ab81650669084e01b800901823ec4461881d117e20d432685570096011c10980e301aa12742ca8c2e8427011c10983dc892b012424a44938b5a00dc00480c11f62230c40e8557008e166c24982132789166e026804b0092080c69e815b092b2a7c67a4493818200dc3bd88730b7616e419b8fb11186207445f88350c9a00f43cc87971e1e1fec41f87ef0f7a1254249859b016e071c18483dc8b37166c24e849f089a12d22cdc04b008e165409c8be6892b012c0238049092a1654682849717e9125643f864d0e6a159c02680470092166c6a38bfd1a9612d424a80b708d6090410c8874918b0134025803d008e01245088b290ce24b7c61688f10b2a346a439c8c70efa23121dfc77b001200dc06083491f6222f443588bf106a193437b855700ce013401e804700d20efc463892511fa1b641cd86f3070a52e44398f1b142216e40ad88f111b64b7c2a2905b08a224f2478c04d0096011c0248c2d038e165462243bf8efa23dc1c290ab077e250a3bdc03701820d247d888bd10d622fc43f86f7121216cc00089150ef62b7ca5c88f08ef7013402494b90ef623ca48ac5b31f6222fc43f804b0092249447e945f0db224cc8b0837f1de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68427a85031d46068c5e48a1918ae01fc0698ead0862011465c802f1cee0aec2aa8a851d5600cc02941f381b207ae2aa8eaa80a7389c74f4003952207cc75180031ba2082473b81631d5a053415c81f1219a357c8b88db31d3e3aac5e481eb00a6327a15cc1f31d463ab40a68dd10006082491f82b903d507ce00181f305733c5c74e41f39d5a10c46e8804504122a440f5ccb903d63ab2019ce7704d200ca0f5cdd1005e39dc0b281eb1cee098c715836d1d3900ce2ce8e1480072a4401985031d4637441048e7719723ab42188dd102ca13d400140338a0a37441048033152207ca019cb4b00663a7c80583691d39082606d80d517924b8c62b41f39cee3ab42818ea3086201146e8816509ea07cc5428169021a2d2c131827104d238ac75a8e150b0a2ae20f9c1f31d39053621c884b01cf45f4755408d810e039c065814d0c6a0f4475187dd00160ae470a826701ce45c443781c1011a3a7a0a6c28f0fba002c0738b4b057e45c40e088511d3e053475a924b04de0f44751808d9d5a08346e880e102ca02320a6c1c10fba002c224827f041219bc6e8815301c20f541038e770fae05c40b687b9197205346984851888a21bc92590110b0e46123eec0e7055a385493a8de305920c3c16e8eb510de0f447158e9f1d46085499287dd23c1167673b8b4b04c609b41388e2b1caa167475a484f808a4334751459da8f22b1c2ce484b886210dc75183e31d3d07960f2917e906f010c53e482b8e0e3eda411c4d3109d205e98d8029145904a61408816800700bc28b929b109a214400187b91e1e0e040944817888a03e44f247fb850601a21fac2dd215d08d63779427046a0fd23f2c6470c9228ca3e0c13516fd1ece385879786621b4a20fc5af10f90bf632f82591e1a18c417e841f018a0d323bed2df02ca055c7e7477b89c6006a3bcc45103024f6435686a10d4e1abca7747738c5235323b7c42d0d72324a3b6c55d035a122a0e9c54124464d2c0e94749861e0a3ca124747835a12423a1cb230f291cce1db93428c7f25f44ca8975261225da105c9ef0e6625f45018659041627d4a97863f13f1082e501854704151cce501870f28161ccc531876f14091cce3b9876d14051b9e44f87710eea1b9a38cd41d200606e21f8c4ed07e213aa374c5b10b6627ea373c6e70a8e4e3a373ca0513ea27bc3738a030eee227a373c74913f21bd422780010946271c53b8a0127ae13c236ec64f27720a1c72146719e82269231fd10f0b5a173c4248a00849716f4a5c422184960882035c3d31bb9007e011801f014601aa303d391037506d632582890c0d0446088900303690d9e19286ef1b660d9c80f463d8cae13044ef4631829e44b22f9c31d2a1e41320a1c157201a050a2f6cbbd1b7203745da45eb887210f476e45db87fa006a195c0471fc50026004832a84670024119421f8012087a1bec00906f916ee0049078832700240c944838012120a211c009084516e60048f0a8263002409845a7801235fa2d0c0091db1166e0048ba08b2b002459944cf8012133a2c4c0090bb514b600494408a3300246ab44e5801233a226ec00910ad127600485a086230024188449580123322249c009188d11860048c0281f7002407d440d801217aa1fbc0091e3d0fd60048b408077002401d435780120d5a1eec00910450f1600487b2877f00244b343b9801245ca104c00904110d360048b1e8693002455d433580122c7216fc00916350a760048b1481530024054425f80122c42122c009161108fe0048b0c84570024895421380122c1205ec009160501ae0048b0080d30024789406780122bfa032c00915f501360048af680970024443404980120a72023c00915e900ae0048aee803b00247b0401b801200aa00cc0091055005e37094b28027191c61b400d8c525222004c00d1e82006400486f10df2258c25f89328013002400684bb1e822444492844d00321944250874d117e20d424c801328ca24cc44b823e80273d04006800909762444492844d09420064328874d117e20d424c801312c622f443580670096005c00e806911fa0e6c1c294b904261bac00d8953047e16544998b0f0455004e02684bf123608fc499400d9e82256c7a08013003200dc0068fe11186491c7c989630df223d2006c00111fa006400484a100ca0134025806b11322ecc47785f928fe16b428c89530b5e0034262403790da0e1a009cf4111523d0400980372a5a24ca01bc047033200da023c0190df2004c0bb80371336241c49294231176203485388fd0776011c00c86f9124a508c45f88350ca21d2c00484a1009a0f4c1fb8f0d122208fc9144047809a012475d8d3b09ee3b2201bc01902ee011a009c1770032004c0c78549006e24cc023c93d0d3a249201bc0090aa65242009c0090aa6007403580370026066429885410dce00242aa855300321d2c0268047009224cc09680bd1bfe0f4c0e38f0d1aa208fe56c8924802701a4033806b00ca004c00c874b0aa201340248a9d0e82005c00e822b89a6097a01bc0090aa6019c032806900d600dc00983b911b500de0bb80190332233446d80371fc2230c89794e71545089e2a98aae807b156478240378c7e429c37488ca803318f401e80090aa61ddc032806b00324374262401980ca00f401b80090092154c2ac877100322e54a0040198032) (ReplayFast.packedGroup 6 0x6b41dc850f284109a637081710efe03d413442718c6a0b12136ccf914e109a638184e4841709a4105884084d33ef43bf82638ac6130c2608064845705947bc42218ab613042af83f70096516210dc72f0417178c2f2840c828305046334209892a51220f9c37b1f4a177c20641eb8b5e2eb20f2c39b1f523c620f0c6fd1bd9077e3bb8fcc82e7358c01d837882df0a0ca76840d015a111ca5f4095913e1c242a3854b0a861cf40b9844f03be078432c8095135e25d433894fd030221847f090a713464ce41928b7d026608fc0f98cd2812b07842a5854703be150c0f582090982155404a85650ace26344c8862f0b9250b40f2871a812b08242aa81e10982152c0ef86590a861cf431a816f092a079431280950f81079614a82a3054a181a0b7c1e10a96151c0b981df0cb207940f589830c6a08244be82890992195444f94490b5a086c4c885c904a23ccc0b7823f133218b4a158871026a529485b420983c219649ad854b03c207ac104854703be25f4144898303ca195432c81730c6a0c5434985ad0436082c4c8421b8992113c39b88b11f6621ec7d58f1d08d614a2104c5650ace51b20f5c1e503c219642a5854703be05cc22781eb13ea08249ad8635062a1a4c2d688491402082e31e840d0ac508262a5854703be05cc22781e103ca07ac331820b140a08244e386d913ea132432c889f094213042aa90fb106620c44328fab0a5e05dc31a821b0d2a1f0424a421b899216b44248a010b9209440b7823f0c5a04d4a5285788413150c2a581df03c21c2432c873d0dde0c9409c820926b615541dd87188413152c2a1873d077607ce377813929420abc1569017037907ae32c81eb12621eb20f5c7790c4e0a240c084c929fa50bc83b41e58a96151c0ef8173113e260451189ab13de13241448c0883c3152c2a381df02e6113c44f81e103ca28bc4c089ab13de18ac32594fd10ba21847f0903483cb152c2a3889f02e6077c0f0844f03ca26e44ba8671030253f44308fe1214e339a0f2c54b0a8e227c0b981df03c2132438481e527062654251862b12fa19540008de712ee222c2a7866b1cfe26620f2c4e7280a280a0f0ca3d1446260c4d789f50c561de20b9c89f141613240b981df876e4cfa0b9ca0912fe269ca0289e882df27fc4da8a29280a26320abc5ab246e16920aaccd30aa1053639c8792825750fc280410182c2145a07fc633091903f605684dc81031bac040407580f201d2030c27300c103de1e582fc803f0eec00f40ef886217aa073c2910441038e269850a81b70b7c10f40d38dfe2e6205dc865067102863618dd2811b27244f4895d134d02062018589284d01d6375840325ae163a030cb4d1ee6086c20185cd1701014e35a8ca8809f151c415404185ba3b92001c0030082014c6e8404180060344759804f18ae078498e8040809f3acc0f98002808345c403a81bc800701040018d3100ea1edc65c40419d5a000c6988075197203fc0aa804109ea13dc75181230f7a013c945808c809f000c6988075197203fc0aa81230f7e21543de88291d5a13dc7518eb309ea2d2c030851f0e1e013c6e880811cee505c1368263088639547158f5b01ee29e416a86768103018412e817301023ad413785c71caa03d45ed85551d3e3aac7938eb0810305cc0018d3100ea32e407f81550b72110c7558e0304560202027c0031a6201d465c80ff1ee208040018d310382302c0e18d851d3a013c852408198ae2f243ea8eb080ff10bc05d407580fe3aac03a85551d6501fe040807501a6361403f80d101d203bc62b8bc91d5a028424b8ea3219a3a7c06d87c320124aaa06dc0d31b0a01fc03a80e918ae3ab40018d3102b607248af40a1800634c40ad82fa80ff3ab421c80031a62056c0698d8500ea05bc0208eb100fe2f24016846d01be4b443d287a920261e64421825d096a006428b851f09ee171c75184431d69013e56482ed009e002a040ceb3000634c4756815b09ea01d403f8bc90aaa3aac21c8517109a402404080a081a7068403a40a183423612040c0810aaa3aac96a8eb080ff06b403aceb300ea2f247588dd100a6000c69881571d5a158c03f931f1b0a070c95b87a309ea13dc2388ea3011b433474f407f800634c46e8815718ae302c03f926880eb01d46e8805300064a7c6984075834e3612029c0e31d562d2c07080db01aa39545e48c57011a49d423f848705b1000e0018eb2809f09847154033860a1d0a001c0030066013c5e480df03d5013e0198053009e3a8a029c00302d6077c97092f118ae009c06c80e6809f013c74f8003152239dc06981ad1b0a32e47568eb102ce3e7c0f5404f8006077c5488e7701a600cc0d68d8519720404756804f1caa46ec3df885502d6155475580d9103e315c75a84470141013e65c804f00b635f462b812b25b100ce756800300662f240d680d31b0a32e40808a911cee059c0298ea3008a10c43cd826d04d239541568e1480a7034c6c28101000603bc5488e7702ce05ac970814d247e1e6c12e827115d23ad2019ca911cee3ab40b380d31b0a000c0b581df00a63a8c281814d25e22d6c01380fd197245f475581e508d23a7c42780330f35014e548805301a601d46c2405381a636140408a911cee000c0b5826d04e200cc72a8eb500a602f475540759d5a00b473b838d00e9034e54880031692)) (q (ReplayFast.packedGroup 6 0x1c6201cc7590eba1c2439e803902ee02245fd81e913c227544e6837113a2275c26485bd280a21244d1805313b907a6853880f102621ac3c781e9146e29245258a430dea01f45a241e983d2112c2278451091e28220f4d2330a5e28f451f8a390d52092a044c98b034e02240d580ad283a0d3408a811d06ee49b487940398e121cf401c81e3036e36cc1178ccb03d206045d48b1308da17043d441e99492289c0a584a3141d078e0d9805980b213aa01cd3950071052e5ec90d9015a122c22d845705b1014e99b8f0d00a61bac7f3409f8296027c0bb820d079e3f742a594010c861dc43bb836914b628bc52494ad147a02fc250855c8297027c0bb820d079e3f742a594010c861c24a7c87710eea0da4a8b94ad0aba12840008b57024a04a405f8a0113ba29742a789b6825327544d98a4b0a9e27e2092c9cd146226ac2a789ee817f114420a8ba52465027e10683cf1fba152ca0086430c321c24a7c8fdb0ee21dd43bb836903fa07ec9d980af142a04ec0db8121027202fc17f82c1013e0c0c84189a3135e26dca4a86d9070a1bd42d99220813f088ca8b87770ee21dd4531809f0db20e141a2880710fe3e9c9318a02817f1ddc1e7877506d2152ca008fdb041a07f450a81bb0e1253e47ee93b303f606dc09c8129028e02bc3218125017e3ea48d782ab1f5a0dd4a57831b0296545c3bb87711406410c4dc414baa2e1ddc3b887750aba12845ba85bf111e22347c5880d1f4e22644f78a01116227d205fc20d0a960f3c0fe8a15280207ec0db8139028e18647ed877505822c642a594010c321dc410683cf03fa28543bb870929f207ec0a581b702723f6c160877506d204a41ba832f03c6006c05f855d1d724b0443781451cb5078e011930d0ab904a630c8add251a0b02092c13b041a1ddc3b8854b0eea0dc404f855d094227743ec83f31399027e4e789cb13a6276c4d086f5108d021e3258649133d01f61c289d480b71c24731405981160aa202bc48d00b6034402c80a300ae36e406b80cb1849015e068805900ae01f476b8dac80b301f46d6805b1b9e0ac40d58db901ae3094176917103f60d94635405780b613946dc80d7184a49d404f8da50252016c056863509ca36e406b8c2500fa36b41108e0500ae016457982e920220afc04381b3035608b464c8d750fc61ef4092409f813e016a094c05b013e0cdc2728db901ae309402d8af3104a01f46d6822101a2137413b812913ca373c0d5927505da07ea094c44524ea163c176933d03560d940fd40878aea15dc69c8de480fb121c03e85930442549c220842700b6021c3e5861d261901f602d92750252016c03e8db9055a369426e8ad080fb0b240948dc500fa016c11e82ff03c60bd48b881e903de07046ba8cfb020a45543f68ada83c70bfc09482eb18d504a602d812903c60c3c93a41e382520a0402d82211c0a016406882ad063202b46d282c9042a21bc1218de5075e1fa2094c05b1b7249d402d82211c0a0164164809f1b4a085412187e908fe1f7c9928de4813f0adc6e7407d9c0e016c93a90e905ca0b246dc805b22e2070406891550fd21fbc3dc87c91b9e01f46ba91bb08d101f60d481e319f640e464c405b8442141402d81290cba2ed477a85ed01be37d49468dad05ca15b4a9380d1019601f402c94e30632118c13d809f06a63692094cbb501be37d4282805b1dea17b411080d104ea4e7c09487070ed60b842b6902a825308842f68bb51dea037c6fa850500b6381c874877501a209d46d6939f02521dc4997952714b904a670287111b8a0a0493c85e880b709943878bb501be37d477a85ed044238140688af31c0e43a413a8dad05b63714140831905920b94696805b1fc60a841e88da51bd608548f087e90fe21f7c42a93250a3a37940948cfa80b72ed406f8df50442016499a952700b6091c429405b80ae016c28f42db81a217b45da8ef504ca0dfc11086c522ce02ac17082db1e560f4c381903c84cb0994703450b8dfe16a213ac2750c1514162f68bb501be37d4272c6911c0d137664a81b31b9d088611084879dea2ed461280d7090e36e2110c4dd0bda49d426e85ed015a13742f6848d044236e422488810d1641a2110c28f15e6088432f8f4d0abd08867df844923462204312868b04411376246844900ae2bcc34784dd09ca141416e82e508fa37946d682c90506142c1558dce8a17369456787e90fe21f7c42a85e10aea17c46fd870f20091416267848c89cb123434787e1017913766f1848d9bea2e1406f8bb5090f0ac46e7447f85fe17b45c280d7184a121422280d115e61fa43ef85e10aea461493a901110dd11a60d98c988887198c8d7441b8baa01dc039865f1c72168420d8255003510ae4bc80b713d50d9e3098366884722fc7c943f18c2a51321c6c45f00350da62a591ce80a71c1439e83cd1e1a09648d58bc50856014c9d48f7725e10ce686c80ad17050bf62de8cb085f7490c01d859085e70e6c7d482f285373d1c6ae40f781ee18c4786829705360cc458b42df892a4d6a16cc34d20150b562698fd685771504911934b10460684211855c818f031c8fa42b9937e02dc51942af8cbe3f62152d0dd1ded09ce4cb8e7284db1b84396421b8aae098c10d426995ca3012131c77f0c66098c13487230bb20fc2134c77f04da098e3bf826302e21dfc134857f035e) (ReplayFast.packedGroup 6 0x3d044e444f19e8227a2272cf411435138e7a0890c89bb3d0452144c59e822632247cf41136912367a08a2887f33d0450943c99e82275a1c7cf4114710ba67a089fe848b3d04527419781ba3fea007c00f0e423aa40d4833e81df1cfc1478571171e0bd204dc32f04bd003e19f872121a2135439f871d11461c9475493bb19ca458c8668171091a091438781a1034e065c5c883f9072a3ff41ad855300ca142c1e4809b0062003c07582e919ba3a5c0778b6b02ca056c67642e99c9e394c7078e4b1a1e09ac1c74197832e0ba2007ce971a523a4c74a8dc9001e3142246c725067e065c2478347091a3bfa247c71d114512361fe834c801f13dc0074487887610f4695448588ba117c174447f98ce036476243eb96f200aa1c6c3eb09c60e32234c32f2795039e19780e6888300e42a392131f86436c304861720563dd4108855b09d61d1c7b3442b81ea027a139c273196904fe57c8acb038e2a8203fc03112a216c42d98940801f01fc007813e884b2ce4a0444078cf61a1c80a4405a0d644fc2b143f3a63e07542b143df88a2072c3e787d31f56230c29786a928450f4617b93ab05e90c4622684248493196c1888248875f094c68941d39e8215048478b510576366c12181d2873f065479543778c0a0e7a1b4c27b2325078e80081e286a7195c00c85d304110cfe80d8331065e118219ac12d214a2ee20f5c6f703d50bf64ff83ad13690bae408889885d30d3480d42e58ace19345a142db8e6a22dc87c879c85b31c3482942cf9a4e371c94f8d82857f111c98842b180f201c426242ad97864e1c740411b84060e0c1ec4067a446150408d806685531be4009418b8b5a16cc13240c5841a3cd2052c18b018a0292150c3851a11099673a867084973fd43a842478e060f7a121c0390f0108be7a08998845b0694001422183022b5a10ad32f0ac507ee27581bf03d312144a3415d882a02dc62d411b8da20cbc08d8334823b50e4a7e409f8cc2442c4de40898ca2387a033c70d2031014e18e86d91139013e0c593988073027ca8b87770ee21dd401c938f00a6019c3388a03060625f45028001009e40ac4e384090db20e147188a01239e04941b08db71592391a033c05309ea00e49c7809f2a2e1ddc3b8873d00ce26544dc8957082e140452487ad145d019e04487750ee2545c04f803900a6019c08e86290c5605742a789d7212a27220aeca55212a287a08ec7750ee2545c04f803900a6019c044938f0a0204a408e93fb094205745a382010ab905764bb8779024904769c7888d111620343f98899059e25dc05b81248113014c39e841680cf1cf420b938f13460c7427a938f12ea140447688eb137604a4027902b0db20e140c0813b081231fc19f83a3044626dc408880f1026202c8e78835100a1f4440c812506c20db41a081d103960f5c324845109323a2c659815d01aa3afa029c039271e027ca8b87770ee21dd4029873900ce022408e89a3063a2d5c4ba850113761bd409486d90302132466293a107450476044811d06060a244bb89d10a0227540c084c920ee049208ec54f168e2264100881110261574436878f09424fec5ab8501133217dca7e81288113298c4dc899513c2140451e831d0db2292437a8bba80cf000456284c700a600e49c7809f0eee1dc44ca89b909aa2924a028a2e80a7545c01c938f0ce2027c3bb87710eea019c5c890a500a60c0c04491cf140225f450289ef0b6602dc63287db187102263ba87710eee545c04f8039271e19c408e80671722429402987090e7a1d6c0fd897d140a0c0c4f781e9016e40541a686d30dd602244e185bd18824e5c6414089816e02244fa41fba14a1aec26a9017140a25f40f4c9ef13ea02dc27380890c82270208ec7750ee21ddca8b809f00724e3c33880671722429400080538e12298c4f889eb0856318c3ad808900a62712044c337070a312c1af926d02ae10847e28a0080cf545c3bb877114061dc4a8b809f12fa545c01c938f0ce2192c18187750ee21ddc04f92bb011228144f789f513f2271c37a86d9070a139c17e89e913fe019c500865d0e7a101431c84eb1e8e36cc3b685590d9902263b887772a2e014a033c8490b5a401c37440398eea1dc43bb9517013e154c2ab875d0eb200e403385430a8e1c2439e897d140627bc0a581e313d236cc70d40678a861c2439e8bfb0a8e150c02980670e121cf408e81e9011207ec2758db3026a2cbc1bb41fb9316402c9bf840683d3014c4c592411d7207a486c840683d33eec6d98eb900f249b41ff8a750dce27a208ec5431316151c38481e701123ae41ff811c83cf3404863411da19a48242d140678a862acc4c585470e121cf40d48fbb09d62fec45a90cd194e08f403384ed0daa02242038641067212748638a0111120dfc08e93631405047653189f713da27f44f9884912f50226039807703ce398a033cab313161cf408e806729922e3c86c8ab12412101c9fe87cc80a700045014039813e00e402981770a86151c3b887751306261c4cc8981011225dc37a84c908a23314919405383d200e42a385570aa6027c38495170eee1dc43ba873d130626644ca898112ee1bd40a5838512fe18fc27880531949078e0dc81e3036d07a62ab94bc81131ddc3b88001132900e62a185470aae154c04f95170eee1dc43ba87090e7a00e437783bb0272))) (q (q (ReplayFast.packedGroup 6 0x134c1fe8725020e15642ab8b6519ca2d42083c7250dc21c0438784d3020e2d44579901c820f114427a85531ec62bac6f88a891f2e33d42048b6101e21264083885910610ff637090c3205a111c142840d15f208da154c22f0c921b9c92288bf10da0aa428e9095274e1312154c22f0dce491445f886d106a20bc324844d085a12a47e040bb8f0219243738b5501761474315844d09460ff41179245055222fc417883510da10b4254cad5098a1bac18184378d7218ec64943fd8f0202ec28e84a30c561b9c5aa866321120aa4a9588bf0d8a1bfc537865f108d02ee00086e716aa1e042c480bb211222fc43f83fd0d8a2b7ca7285ad200e13121fed089117e21b443b86e10df2198c37f8fff098a0ff42d6872d06fe46ac423824a87fb1b6c31485790af64ddc45983ed04461dd417f84e91d72029c9c9802a817716242318b550df21cd4403822f0db2491445f88bd10ee21b411984c50c5216f431b9145017651fc459857b086e144c26584a904ce3e8a1fbc31d070a429c1ec92b50681065689983c1075a06a40ca811904a6169a1e3d4b91e360e142d6843d07b20f5c975820504de088c3cd8344878b15642dc4237954e1b8486184d30e4a111c1e283f70ac612f4404419182ee0cfa03ac63b0472064484b823700ea0ff4206801b032a4e621c8c3171ff10d9e3bf88c6865318d409c86ef092a0c9e86f801f0b4d0c6639f813306cd0c4e09c84d709b20ca401541df8072196425d81df02de523a159c13527790a0e281919b25e1096ea6580c884570c4c70042158592317c43c90a5227e34da0fdc6fb083d06ce11584fe82bb00e429b405b8072227c02d41179dda3f54781405b80723d2401c832700b6057408b86c31309045e0ae805b00723e141e381b30d8628d44d88a45082a02dc3b291b903f644fc2aa811683f708546388def10f242945db41b382ba016c3618a2482bb545c02d80391f0a0f1c33585eb0c1617a42c985cd08a23e0c82f94fc822f18244c289b1144a045c05b90cd0912318462e8c5908ce283208bca35130a26c4512815d148903ce0d181a51715016e01c8f490072045c7c281b300b606ac108820f0632471c15582b305063b544c4858d0e120e4202dc1b300b600e41e3856301e606dc07c91af1b6614b407c91350d9106ce01c81fb0015016e02d81a3036507ee08b8846836700e402d8211034a027c3b240f3807203cc2b181b1000503ce0798c1f035606cc27541ab8072000a02dc0390ac61d9c0fd80391f0a0f1c2b1855f0a9610142a181172a2e2acc4d484a102ee1da412d81ab119e016c8948765226a146a467c7671f75146e30c86090072157c2a584051d4a146a12dc07101f2096c28d405b80720f1c2af85430a96045c7c289a90ac612840bb876900720c0c1dd800b226a471c02d476992de25cc4b880bf12d91d9e01c81a90005045e0e08039080a045c19d812d007246e41e39519225244d4528411780721d941088117034a068c04f41178072045c00143918dde1af41c8411780720f1c0e08405182648b4012873d0e12045c37786bd041e08448dc85550eca06c43b38391a35e471c1c88fa906e91d9e01c86190c120b045618bde813f027c5c546c38072150c3b387690d86524a466c0390a8f151c220855e919700e47a447278e5a003c3934403a90208dca3d8403026a0062464d4e9093d231e25f85510abd23166aa8ae71a8522d66cf8d6903923212454c64910ee21b42bd86671fd6088c25082ff0671011e32080ad0922122c02380e705391cae819931d259516e639585b90e4d1dee33d82b480131cfc3bd8008912f0084012832885fb3d0417e488d9e822d5a092cf41024904a67a0812880fb3d0403e42b99e820ae204acf4101291f967a087e4811b3d04046463f9e8218fa2a6cf410a9922267a0902e910f3d04a3448839e823e02440cf411ebd21f67a08e0c828b3d040a2487b9e82220a439cf41194921be7a08c8e90af3d045ba48539e822cfa355cf410d5521467a09494909f3d049bd484b9e82515a424cf412671211e7a0938290573d044ec48299e82419a412cf4120e1207e7a0906c900f3d0446c47ef9e82235a3f6cf4112451fa67a0895e8fc73d044b047e19e8223e23efcf4111f5090e7a082428fbb3d0449047db9e8225a23eccf4111d51f567a0893a8fa73d0449c47cf9e82255a3e6cf4114b11f2e7a089648f933d0447647c39e82243a3e0cf4113651efe7a089b68f6f3d044d147a99e8226ba3d1cf4113dd1e4e7a08a228f033d044c047779e8227323bacf4112e91dc67a08a548edb3d04518476b9e8228fa3aecf4114091d6e7a089f48eb33d044e347479e8224123a1cf4112051cde7a08a4a8e433d044c3471d9e8227e238ccf41146d1c1e7a08a468dd33d044f046e79e822672368cf4112f91b167a089908d2b3d0452e468f9e8226ea33bcf4114cd19be7a08a2a8cd73d044ca46559e8226aa31ccf41147518c67a08a068c3b3d04530460b9e8228f22f6cf4114a517ae7a08a2e8bd33d044dc45e19e8228ca2eccf41144117567a08a648b9b3d0450145c19e82289a2d5cf41149916767a08a488b273d0452d45919e8225622c7cf4113cd16267a089768b0b3d044e845759e8227522b8cf4113b915b67a08a088a533d0450e451f9e82269a28ecf4112fd14167a08a0e8a03) (ReplayFast.packedGroup 6 0x203490085cd1e4205641e083ad1da639f40d283f305e605240964159818a017ca4c8a630cd61ba42ea81130b3a44bc45d880d240217347908177070a1bc436c88bd10d61c5445f883502b213d43e785910bd2194c10f8529089e0f0c2f685c50bd635040e684a5152a3afa0acca630baa1bc4823405f818a151c2ea805f0b261bdc44181130b3a52643358159102a17320acc29f0189017e089859d018a17ac22885470baa19440e486a9293219ac02f856309420564204849910623eac0cd852e82b303142f581c90d52526402f855f02b219ac089859d08a2031409d85031e1a17a405b94f5033705dc0cd405f8e1a083c108859b19f21cbc032841d00be0d942d441c9818a17ac089859d0a8e1754a1188c10fa222fc41a84510ca2526433581c90ac612846a08499282a17a20e4c0c5293219ac2f5870d0402083c108859b235633e439785e900ca02dca86805e831f519406241198276072428684c70d09044e0628541018a044c0cc8177018a184c37481190baa17ac32885cd063a365208cc0c50c26545c09540c5818a05dc30585eb031e175408c869d0b39046608c81990189063ea8b81198bd603140bb860b0232063c2ce845124661e3c4609089119617520c7c18f018904662e6866b0bd6182c0628177023217a40f7859d13161324228933729fa164c42e86fb0d0a175433083cd051e39120f7c1190bd217342f581430e7e182c06281770baa1be43288b710dd21bbc9ac825f0a6215bc6b2859314c62b7c42785ad2205046630585eb0b9a19ac5e9859d0232175406282c9214a02dc01c854321b62e442c984291f89031630580c50baa545c02d85cd079a0f3c2f4866b0bd605745e9859c8337060479085cc818b182c37c85eb0ca2093c335874d117e22f441a8845018a17a40f783cb03fa127c057820d03ee066c09d8bf30b3903162f5825b0b9a194430586f90e9a22ec40688990dd2093c33583bb0189096e127866b05263e82127c60b1e4204642f4824f047a09645708592849f3c8408c85e903de1734328860b0df21d3445d880d1f5622fc41a81fd29fa127c2ce824f0dd2429c0e28ea1067e298a127c60b0ca21be43a688bb1f563c842e688bd108a04642f481ef03fa53f42ce873f117e21fc1278da90b2622c42d6924310f9093e19287031aca0e4c2638dab06f107f622684510a523c442ce41ef8c16102420a8f0d0b2504662e686510c161be43a688bb101a3eac45f887f0fee07043a582c9113202dc6d383d30dd222ac8a4859d064a08f417f80a90e7e04648d685ed0ade298ca7f8592833715140cd41db8a6a067a0eac84b0e99066e0c781fc832b1bc437c876a811f2eac57e8c1480ab099c0cb405184c2035c16590a88087427c75e4041a2660eb40d486e1053e065427640058086023c1b2804300aa01040478005227e0db4635400583aa010c02a8041011e0014028804505da31ac76980e902d6096c2ac84f51d763b0c766819b260e3ada0eac04300aa010404780af1cce0d9474583d51d920bb4a78419b9eea093c5ed4055811e07bc0ed8043008a0d9475d8b531cf6066c07582750c6a13ba021c08f00aa010c0ed913e8087010c04781d5008636b402a8ee51c42010c04782e31c5d0156021808f00aa07560f78e2e80ab010c717804300aa36b417083271c410156021808f00aa03a40ea816b1af6096c27a8e3d1c5206bc94e8ca0864f010c04782e387aa0d8471242d59a7e2c1c65e42c7918a2a4c2388467173d0aee3f5830885530134373428584fa177213bc70b0b4508de09c86ef0c6a0c3c1dd83268463188ca2341e1a11e0aea06dc5af0d89017e20e850c809b050c02f884701b61bf411886df0072002c0f0837b226a46bc02680bd0ac508c6262803900be19ac0a1877504621fdc423886d0c9618a433485ad157a08dc36240db80be050c423823110da19ac3ba864b045e036c90b84c481b7050c02f824304621fdc335877501b616b44398237a73e197411e848122461b4206dc05f028608bc118886d0eea19ac9bb862b0a3a036c118886d00be050c423866b0b7e090c00591af045e21fc32e82e30f021b147d68f2d092e321a06dc1430eea017c33580db1e5e1b442a78588846320440a1877500be19aca8b86d1000222642c441df87020d020a1c3cd00b5041e20b858880e31054362405f83be00e422c87090e420254a8040378f02233428e84a30f02134c01b8a710402017c0b8807116a215746cd8395053901c601b805f020e297c2698a7102e21b84861870109ea154c118843f1eea140c038860d0c2a187c11b8d2d058e5034576407189a629c40b886e121861c040a18071050209dc13e85a10c12186494a87f9058d050e37084d309ea2f6c0688ffd028634d211bc60d16c62da494a843d201e03445ed4231806e017c0838a5f0aa61b843808f9706c22d3c544410789a629c40b882010dc2430c27a8725050a00ec11b8563053a03b45b98aa109e608c42188b5e80bf1c04370872d0b5a000416a86490dce1624368831d0ea60e1c45d886d101a2adc33340378f0202ec27a864905521c3c38086e10dce041c832872d0b5a0ff41b785531be237cc02f884d104214fc14f906f006e1b421b7c7010dc21cb42698b5115e615746e2814906de02f40cd43fd954e15642ab81af1d4d041e37080670e42)) (q (ReplayFast.packedGroup 6 0x20d400786f1100e1fbc27f8499093e041409e84a1010603643e3855d0f623c3c10080b90712441a054c04d01760ff43858b5509920aa43c09089117a211445f8835001e002411786f1100e1fbc2d691ab0b461dd420490cd221213fc34080b3020a04f426287c70b8a3c3a04bc2a90f022d548448721117a21ac02684f90812105436280bb0e160aa4004822f0de219d42d685290e261b5c262400f96aa003c45d8fab012e036c0078b55015203bc6d4858881df2d5400780db01521b4445d880d117a21ac1548009045e0c747f4877519de46aa054c8bf10fe002411786c50152517c3c040a9855219343688009045e1bc45b880a90b121a4c2628325077614742d8862d158102a61548009045e1bc45b8858907760c9485080a902660c5c17d40dba8362d5400788bb1f56025e3908733246500de19688bd10d60aa4004822f0de217c4a5c858904720ecc395400f85522d548448780801300dc15480090c8e0cbc5aa8ff7090a00da004c2af073a013400483d3006e1cfc24285b880130abc04b8589063a00dc39f82a905ce003c00484df1ac21dd2004c2e706fe0abc1ce8009012e0aa401b873f0e06191c31f832f16aa136c06d8727203215cc80e85ad06620d6c7bd80ef0cbe1b1206dc2e706fe025c157839d0c7e00dc00786df0e46131476a91ab01b50b9e17386e10e5d0cbe04b858905520abc01b86f905db06445b842e78e060b9c265904e85cf0abc04b8589055216b427786c50dee54444ae823d0e29025e3818f43006d0026157839d006e1cfc381804d065e16241c983251a2a0c641a8837909c23da4234821300120e341e982ed05ce028c04b432f806e1c0c45182af05521af419783310e5e0d2400887748e5f013401b806701750d2601b873f069216e21acc3e31f2d0abe1ac86d0806f1cbc25f82af006e1cba157c2a90c8e1cd43a482af0eea1e043a988bf117620341ac86d105122264a0f85891e5e13121acc29f0e5d0abe14787490552191c3c08753117e20d443683590d8a4bec8d58f0d098a16b420486291166127c17f80af055d0d661548753117e21dc39786e1212a0d642d784c48e931c84399c4510f011cbe02680bb0415176e2d3802b025e176c274435989a6000484a858909d213141f683588e571dcc26247158ba21dd202fd46100bd07860f0805e846f08dc02f43c7878e017a380d05900bd198e3bd805e813f198c04f436786ce017a1c8c39100bd0ca6194805e80f301e402f445988b2017a215c6630855101e203805e8dd33d7402f46e79126017a1a9c35300bd01fe331807e83d3198c0f442b18cc60ac215fc663057d079e33181e68417082c02f426384c6017a10dc21b00bd1b9633194de8d93210402f427184e2017a104c20900bd0b7e16f805e8d873dac02f415582aa017a040c08100bd05be0b7805e846b08d402f463d8c7a017a34ec73300bd1a6ea12805e8c7f198c31f46998e92017a34bcf5900bd17fe33185fe8d274fd402f43e187c2017a319c63300bd12fe25f805e8d233d3c02f468d8cc6522a26fc4df00bd1a2e7e4805e8d13345c02f46878cc62222340cdd700bd0d3e1a7805e8cff366402f467da046017a33dcdc100bd03fe07f805e8cf3508402f41458cc6051233ad2f300bd19ce6c4805e8cd7322402f465b9ace017a32cc68900bd195e6ad805e8c9f1a5c02f46499982017a31bcd5900bd18d634c805e8c5f3fbc02f460b8cf2017a304d44900bd125624a805e8be3198c43945ef8cc65382126c663049917b633186e48bd7306402f457f8afe017a1ccc39900bd0946128805e8bd32e7402f45e79f72017a287c50f00bd06360c6805e877f0efc02f43b98772017a2f2d24b00bd178e88a805e8bbb53b402f45d59922017a2e9d21300bd1746a33805e8b9f446c02f45cd8cc64d022e4c663178916e6808805e8b5348bc02f423f847e017a2d0d34300bd1676450805e8b374c5402f45939fe6017a2c8d25300bd160e2c1805e8adf198c89a4547a0ae017a29bcff100bd14d67b2805e8a63198c2f745298b92017a121c6630485146e2e9805e89e7174402f44ef8b9e017a265c77f00bd130e346805e89831a2c02f44bb8d0e017a25cc68100bd12a633f805e88e319f402f44478cf6017a21fc67500bd10a6339805e883b196c02f44178cb2017a1fec65700bd0f3e31a805e879b18bc02f43c18bca017a1cac5e300bd0c5e18b805e861f0c3c02f43778d22017a1bac4bb00bd0dbe33185f0867f198c2f343278986017a18ac31500bd0c4e25c805e8613130402f42f38d26017a171c69b00bd0b863fd84ea854b1b643db41eb8c5207aa130d34b0549086e10d8260846b08d497542cb87760c4a142c3bb026509262a2872a80f301e412442758d620dda05fc64f017d09863bf856284b714cc571424f82e20a12040c077010108a601c920c83fb00e47e14005800a35ca0f7c70300ca0dd20e4c16528d5066e6568228831f18ac42f4159841a157a089c899070a48641fb83d907ae099c3de82050ffa0c22062c7090072150ca90405f80be03140ac85cc818b0314089866b06fa063a089c05f00721754089908b0b39063e02f80390baa03142f48fd1117620340c785cd11325194374418f80be0566062829f0485017e0c780c5119a031402f94990cd61ba45318385022616742ea912f1176) (ReplayFast.packedGroup 6 0x22fc41a84c7289602dc20481d102761432059c0090e9615443d480b718a9021e16f83cf0b7212541718619214a03ea041c19907a50056056813301ea02cc00a83ed0916531c25b80bc802b021c05982ff027e18a400a85ad0b1e22cc5d6888f0d3e21942bc4015826602cc07c830b01ea1b843968015072e0a7200ac0b3010e020c07a813301f21b8439687270556087c056864121b2122c8df944f076a112c1ff811100962a9c2d381b707d2330c0bb80150eb2163c23d857481f303e404380b305fe087c09f85ad099e436422589ad029903e60998ce3043e02cc2b7844301060a8c07a86e1015a1904396828100960a742ae91bf289e0ed40a58cdb069a05aa043c08301660a8c17f80f5043e04cc09f80ad0c8203f4221856f017a0fb446680870c52064c334888f11163e2c3f987590f6e1ddc2c281630902539456840bd891613ac07c80bd0a5a09b20c9c5ad0b5e1c6c2b8414d8c52159433487590f6e0534445416b8eb21ebc3db40fd810602cc099873d05561b843308fe308b603f4088c12f0dc60caa07ec6e30b4d02ce05980f5010604fc3148133046602b432080fd051e10d432f82c10476464c1118ca7005200840128cc30b4a106c2d6811107da15f4432888f02d61cf41da88b90b1d05ae82a8420822302b4645905502ad03f605980f5010604cc09f86e1046602b432080fd194e044424890c315a5044611186e107da1edc08881630b5a34b4285861520aa43320b1c6290afa47dc9bb4111a3260d1c2eb40fd8dc202b463a86c11726029c1fd8621090600ac3d940b381ea04cc37080ad016631d43608b93014e0fec310848300561e5a059c0f502661b8411980ad0c8202cc07e84911916116c22b834d0da613643968397008d03f61fd83ed01060a9c1198ca7044603d410f8133027e18a437080ad0c8215c406d86450afa2194447866726ee128442490e5237e513c1da82f505ee0d3480583cb25b2078c55985a6816709fc12685ed016601a4224848a81eb1c0c099408382661c0c09986e101ea08cc05680830c2a26f436391bf04f60da41ff80f92016006410781be8107190404184d51e6e43740c98034810715d410f81330dc204fc04180f505fe209411980ad0c8218a42c787e50eee11443a981eb117e15c4436941f0cd20a1c2d682c51ee6169207ac0ad17d603f41488295013f04bc2d340838dc208cc05686fd013e020c15e821d04fa1cb204fc11119c61bf439e821f0dc202b432080f5013e058c0de8ea9202e075c0ec91c882c702b407a873d0466190409a812f09060b1413d83690032402c25b848a8223338c37e873d043e1b8411980ad0c8206ec08880fd09060b148b483690042228c465819e827f08cc1e4413384660f24099813d8486000a099c62906e216f4119854d043e02b43208243026642dc2bd83ed04461244245919f18ea112c250882505fe14542df888b116e1d643bb81b51092227c41594230b1d04ce31485bd10e2219445b888f26ee212444f92470b1d04267b986e4820f0a3c78691ab0b3e0c3479e91e2820b1b643ac40ef889e11d206dc5710b5e0f2206cc3cf0c7a0d4a05dc3d306da017a05cc4b905e102ce13f8aaa8153009c916401d8012158c6b68ca3003a16740cc8550803b00242b18d6d025a0d8c651813f06120dd419383cf00ae15444c584170b22405c35d801d1ae1015e299854300ad025e323933107b60f5c5d6866d02c60d5483f40838c8202b4161904880e351e48a992dc80af16e41e9404d881a157201bc1a50abd003e20b91c080130aa4004822f0de201343a6800f00ae1b443a08107001208bc19b88bd10d60aa41c28c1b0b5a015c3688037065a22f4435800f0e1a0024117821f28320e7c1e184c521561b141fe867527fe1a5a01bc0570da201c414c803680e31dd402b86d1001e0aa4004822f23da0f0c262405780ae01341548009045e1bc45b8807080a341cc461881d117a21ac45f88350de21bcc1c5805108221e143ca905b07b6039406b849a80a3230c40e88bf10fe20d42cb83b10932127c83f805107b5015e45f804d001208bc154873500ae16b40418781012e16f42f884c52356401c3ba851d0512393204bc09703c2003a04bc78105521cd4004822f0de222f4041805700e2014c3908527001208bc45f8835009a003c27a82a919aa3a8421e905b201d01c6038800e81070aa42fa860100ae16b42b386c5235637f43ba4057801e015c038d4650b11015e15488bd10d6002460d822e809b0134154400f8552003c026c6510f01003e02b86c5009a003c0bb8009045e0aa46d4941b0a76162436894350ee9015e02682a916aa1e0484488bd100a22fc43f800f02ee0024117945f29fe2b7ca0d84c50b5a1b441e692cb0dd652bc22f8ea9044608d490c8588809b1e045aa80b900e21e045aa80b9081e10240268009045e025c05d85110a261c8422882a9211222ec7d584c9204e154445e886b117e20d443b800f02ee1bc439a88070fde1c2c0548f0d0dce19d43ba852909e613142b286d71a06227408480d900ae1e2c3cc8795107e1f9c059849b01061e0c190831f0da24d142c440b394fe12d423590b680af0344059905b019a09e402b816b04d103660048389045d02e60268b55001208bc04b85110a260aa43c090890e42132422885511186207445e8845117e)))) (q (q (q (ReplayFast.packedGroup 6 0x26c3118617007241542ae86eb24564bf408482568073078401bc03700b2097c010805b261a07e40048d4f0d9a06642af803907a5016ea2d85610072016412f8021006e002406786cd0106353a02cc05928b6097c01080c901da157202cc25f0dc6516c01b87c50012327415582311f8d00dea2d8036807708c429c40379b66097c012815100ee098200ec03b007200dc44f800f00121c2400e8059000202fa02cc00f02ba08a40d1842b01e50076a8b8039001200742a1812b0632016200ec00f00122334000801c806f00ec004803702860eec466801d817e003ca8b8129024a007402d8039111a023c2af8563209619c45008095060612f405c40bf801e545c0948125003a016c01c844104222234047904b0ce2280418180b98bfe002a032c76d016e1a3a01dc00f0072000c02d803701721d8401d85630072227c20288cd00b6545c37e873d00121b848878a1720c2091c224835f152e135c0328bfb01f6093201dc0390006083c108910f142e00ec86440b980721bf42af855b0dc20f1201bc03902ba150c01b40a9802a1402049c4490a61023e0c08039011e367c116855e811f024c0c0808f0072545c1f981c11566262c02d875f0ec21cf45fd80950c8202b480a849d003604bc27583ff219a0afc0f3814517c6336464381dd1ad5023e01c81c1011e227c202408f83823054058808f0ac62a5c6d981b703d213aa047cc151b3a15546cb84a3092e14fc6c98869219a1e9c545808e8127090ca8b889f0002049202cc1c119464294611401d803a1cdc3b681430d1e0164a8b875d0ef218a41198770803b007402cc8cb001100768288737003a016434a401d8eda545c3ae873703024144315877909461a3c05f86610039016622795170eba1c1432e876d14de2174a7e801d83fa1daa007c8cb2a2e003c00e81af0355003e00e8039082e016400785550422083c1e782e105e5016600e8211041e174c01c841723861d8c29a855505c63eec2758583015205ca00cc51b09e6006200ec01d012606e40db8459082e1cf402c40938012003c00e805b0ba63c5c0498039152d024e049800f00b6174c01c84590e7a2b2405c81548127016c01c841701262b24304409380b600e400785d31e2e03f400ec00f08b200740d380390ac61cf42ee898b04b606a430380930b2619e200ec00f08b2262c01c801d0bba096c20b873d01be182200ec05b001e1d7c39e8459082e00e42b184b9202e177435e849d0ba615fc2b1898b04b619f4049819f021e0c2400e9028801f00e400740fd952e002207dc70502ad037e5c782b5037d031e3078cad018d00b601680df08da4b448048ab481f31ba406640f5841e0ee436440c7a0f618d205ec4a1021633c2059d1c309d63e5c1f190f48133132c03e409181224c3203ec35705260edc982806080eb1c342698077026a0524275835921e5018603080990de21d441db821f01f20184a0d809905263ed41968f2b02ee00241d688bd117621ac7d5807d0f821edc28f8c1b089e16b491980750f521c3405e80c680fb0edc10f80f900c2506c04c82931f6a0cb47958391075a033432988bb1f561bc40bb8009075a01f407a80b30ada2f443c940b391763eac2289233016503d646087d1117a21ac45f88350a0a15d42e08719089a3c6c05b88c880fb194c45e886b02ee0cb4378874109ea0f0c38682d90daa031c05e81cd00fa1f4c3ea84dd040a080c68387170b863d12063c777091a0e1460d91470b5a19bc1fe8675074e1a5a04ccf8f00c203d445d8fab1e4205dca0d87370012087c828844f24661dac3b6821f076e02f2040cf8f0011018633b8293076e03e41e78741283602647c780fb00c249b40f28171298e06fc040869d0116198c34485628103087c063807523be4932030c32d1e56087c2ec858f070a0edc14980610b4219e483e8d87034e154c27584af07da031c23580750b361f341fe88ad0c3901861968f2b02ee0edc149839f075a0024a0d85ab043e1764227874100c2069c04081750276052452084c9057253d2040c315047e158c27583e50cc5018618a858f070a0e4413881bf044604d424a823f010201842b187cd0986435c2f3861c81f70edc149821f0bb20cb479586770b1e0e1436c80f907220f3c0d1820f0e6203ec13881e5062a125440d8223047e020443b82ad0f9a0fb4316858081333e3ca0d85ab0cee163c1c2821f0bb203e41e7832d1e5605dc8108861103a026407dc20122621cc204cc0f9043e1764a0d85ab076e0cb4795817720422174417887705260e441d680cd14d2002433b858f070a1b6404c83910cf209c40df8315044604d41278019047e31247438bc7010202dc23784b10b021f3204cc21f0bb2506c2d5844f0132342c1f680fb08e611e434e84a10c5a158c3e684c300e903ee10f85d9283616ac22783ed018e11e403a862d0f9903e61db813c80eb1bac1db91dd00e903d689783b7075a3f4434740bd8f1a13d42288177075a0cb43a084530a5e1aa42689423117e22f4460883510d61f4405e85010a3e0f0c82a81cd289602dc87d83f920a2080c21781d1070a42ac20c40bd8ca211440bb852f0d52508c45f8835094a23043e8870d09ea0eb41968741073a02f43e487d90f6e0f0c82a82fd0d1e4114738843d0b8a2a140e4815b039502f622881770a5e1aa4a1188c10fa2) (ReplayFast.packedGroup 6 0x1b4278854f26122574828837f0dee1424272914b1af2034a024d4650a02074c282804900123e7445d880d240213c4032c29f00f90176a32850103a61414024837d00123e7445d880d24022cb4278405b90ce0a2c146878680af074c28294ad001212fc82886f10092205403e84f0809319442b6403f88a212643aa8409023100be00085008053112455540278052225a007c67b00690016108800501ea01f2002c20f04220364106800f004e0c242aa823f092a0974005803f084e2dec78080051dd610c40248cd702c200bc5f081b10baa0f4c769402f805e037403d819680932dec1e780091b6606b40d081af116a0f842f18f24807f208c26981ad035e1c3428383e1057a4af43044027841a0024108800f0cfe156c1e98ed11d963b1421c80cd18ce11fc01384f5007e140c0a084b3107e20f4809900902024ba465e81ad179d00fe05981a11825009e106855b004a003c2a84025801e00842a08545001200d401f8049004e155403280030cfe06940124027804e1354024803f006a00842a280090a82003c2b18d711b6604d454b812d047e084c03c83d2804f012401f80350042151400485410e7e003c013802908ba118402d80570b7204b402e806b1b6639f41ea800b08e2037a02dc0350ac5012601085450e7e00d406392cb049201cc037805b064e45c4043403f807e00d40cc804880cb13547788db308ba33dc339403f89aa008401a85450a82158c1938249007e36cc6b88027005216ea01fc021006a15140048199152d00d6265803b007e1db489788bb101a00d432a806500fa1e8a032c89900c900d601f803b0042132c3b6912f117a21ac2a081950aa600d2032d1f10eed00d620e84d50e7e0f3c2dc828f0dd200d422e85ad19ee52e43bb9359026100fe010803b0a82132c033803f089611349658a0b02ee01f46c684f0807f132c03e803b0ca200842a084cb032a508c45f8835007e127c204806700ca22ec40688bd10d647c4034808f070a2264125875b1c7e2802047c585082a15c2034c3fd1b52454c13b823d0b5a22aca5c875880cf00842a28009007600fc032854109960654a1188c3103a22ec40688bd100a22fc41a865100ce01a424f808f0ce221446d482a502261eda047c0210a82132c01d8651032a508c45f8835007e01a424f840900ca22f4435887f09aa154c39f841d011e3c342dc830f051e1ba431c845d0b5a166467b94b9047a16141e8834e811f00842a084cb007619440ca9423117e20d401f8069093e102403285531e1a1054a1188bd10d61ba42d694b923e215c203bc4091416147c20a8f0d09c901a639f844b089a16e428f4067a3e200fc0328021007615042658195284622f443588bf106a1944a09851f0f6e113460d849f0b5a1024428870b0ce900fe01085410a8a00ec00484cb032a508c45e803f0aa6155c402884500ca02bc05b81c700ce01a46d98ea90dde0714328800f00fa01dc041c41d061e376c29b40778ce22dc43db40698042151400485570aa61cfc03480770332015a03bc1c7038a02bc606849719c101a605780bd06d5019e26a80210a82102486684e909d61b5437780210a8215146d981210012019c505850109fe0e149ba4067858e069c1de403f80ca00842a2803b0a82132c0ca9423117a21ac26a85570aa61cfc01f8df91be2019c24b8de91e36433428081271a2900fe0108545001202dc058803f00ca00ec2a084cb032a508c461881d23e20f6ca68816707120e142c287e10a221ffa032c0210a8a002401d854109960654a1188c3103a22f442288bf106a19442ab855320a21f8c3f4844d094a01a40328499093e10e403b91f106e20f640b3838116d501de21c87e90fc600842a0876b108a20142a2800902ca326c0e38b6b109a13fc8f887b90d461ac426683710246077a032c0210a82151401d85530996155c0048195284622fc41a88bd108a4144034876b0812220427b83fd00ee3c34032407780421514004844d284623043e885410a421d540e781d1193605dc42692cb1042117422f853d266e033c8a98aa906da3182034c009089a1dac32881950e7e01a46fc8eef1d8e01dc2048881092e0ff4786827718f212a47c387ba80d3002432884a5089a1dac0ca852100ce080c29e886700d201de84e84fc80d31fa43f1876b032a1024440840b07fa3c348a987990d1e019411e830105a1019e6f8846d08ce2ec46f09171219a3082024c4d50042155402492cb08ba19cc0d78cf680b7008407482488077003c0108545001200ec02d85e528360f4c1cc80cd0572319a02ec009066a377c19d405ba83600ec0108545001215040078553099619dc37483d323e2178452087db0b1e18c453482b90dea1b641c291b70e3e22649318993042a0814409826b087a1f4441d805d03a101661e08d2f19fa15fc09a80688077008401d821b078234bc09a823e8077003c33b91f10b5a00842a280090a82003ca0d8a410dea163c31886d92972229c457880d100620740894039a0a241bc3b64037912a41ba012c3d31825008601081e1006e083412f8025245a3ce40628039006e083412f91f1257606940d08e9b238609841e9926d075d0086a0d803904863b4c01b803904860314106825f00424b641e986e304a6000c15581a5007500e604d901a806f00dc38686130e7e097c7fb934b00ce)) (q (ReplayFast.packedGroup 6 0x394400088cb010a121c2d6870f0c561f9403d81c110521d3445f88bd118620bc41a8845103a02340098307060a024c24c849b008a023c35c813707da3ae409384e91efa1cb4263837f01361d6c5d19481071d026ea9587070efa0f62049c1c10fda1e4c2e084c90efa37c427d8b6a811b232c02487e510521d34461881d117e21b400080850382128c3328f910eee1fb43d1831d012d021631587e5011a20a43a688bf117a22ec461887f10da21147d5881d0cce41bc45984ab095a1fb433787930b820c142b385991122063c91984c91f22104c04282190f46060c27d8f7e811b1784520861d09463eca015c06b048608342a9802b0e4a378c1e58c6a805701ac2a984a104861b84106802f0c56232c02487e5000202342228eb909d23df4263803710521d3400983cb117e22f417f9451106a21b4015866704a64d9460780af0b16126c43780db17461232046c6e1041a17bc98980c307960fc4a2881ff26ca00ac672406b841a232c02487e5000252642b184a10d1a0ac4035839b0126023422285ef07962942046c02f0c563ae47be8037290220a43a6885723c901ae017862b0e0641742d68f910cce00dc445882923d10126046806b0092029404d80a5041a197c0008563096e027c35a86b70d761af437086eb02124e4c14787f90656124c0978189023d027e32f8db5012a4b6c14b8cc30d7e11f4093409b8cbe090c37086ff19c6055c12a8095813e1462024c08d00d602540248242812b01ac060868d0796041a046c0f700d7232c3f2807b000229a432a87b700d601cea5687a880d701ac2fd831d0e6a070437c8603243e0e1c416888b28b620d43e084c90d66014c3d586d50d1e123c7ff863b00e600ba03dd4ad00f5021e41488871176203444c80870eed01ee02b807b000202343bb8793187a1782046c05700f60004046839d0592223404390890b1e153c33b408d80ae01ec000808d010e1d4a046c2890e720e7432580370b1e22642ca8811283e1f32043c289117e22ec436880d29ae2ecc054407b9f1e1e8ca2d864b03823e3c318875b0e3a1be484484c9296e22fc45e88c3106a21b4422881d29ae14fc41087d7266613ec82d820680f3526453d824280ef1654017407389461dba036d0cd298d01ae7c7867080d3114479d403780ae1f9401b94ad00ae00dca2d85ab148213240358a690c6200bc18180690aca159c35086a70f9a187438580010b1e153c44d86770fea172c1668cbf047a4eba034c28928b616ac3158b4310222264034406b806e0106017805728b616ac020817706fa29042f0844f00da29b482f923280830f2ca2d85ab089e08343e587db276629042f084c9094601b45368833108a3e2c020861d0df6539453b88b1164a028427f87cd0b5a16d42db815b080603445b540418796010201bc03700ae00bc000800903a616ac2f0806b07da430c27586e1024201bc33b406b8002128c0e985ab09a601ac33b8a830f9a1bac877812100df163c36c8631063a0d2a035c4a30c6200042c7831d0302113c3e587db0c5629c409090a70e8a20444098801105a20d43c780ef094a10b42978453016a2bf435186ad09a21e941a19273042e1e1a01bc0571482002431887390f961f6c017862b006e29a4144806b0bc20ae4226842d106220e44068f1d0f2215a42b586af21fe0b4c7f4916502fa05e43c4406b85121ce444285e0806f015c5208631005e00dc30e806b0df6178422684a3083e29dc0378fb2806f015c01b802e80d716ac227806a806f3c3420491ab0b5a178401b8a6c80df19dc3e685ad0e061b7c393406d88121054786861c80d753f44308fe103020e8c18e80698002163a033c44d089e1702017c02f00ae176202cc57f0d9203d402c836680af232c00e40499e1a4cdc3708fe680833c3486694c7020d00be035802f0092282c02b80090df20104278806b0c8e01a4033406b80ce012450580410df2132c03584e50a8e13bc394808c80d7019c02084f100ae00240248a0b0df219342f5850100d308845b881910a09019e03380690a3e01ac11b850080d7019c02084f100ae00240248a0b0442009428240698092282c37c805700120104278913b117620347d5865300ce1f0c27180250a0a214c08e852b0752114c22a832106461e1c433853e80cf019c28f802f0092282c0208c3d09e1019e82880491416015c00492471176203445f887f008213c40008501044214142b6945f09ca4f5429d405780ce015c017406780ce0f2c14782c900920c3c2e8856d26d208f403b83b109c9015e02b90510db20104278831d00ce0f2c14780491416516c28284c90df21cd4323924705b6331c45e888b09ca014c2fa8fde80af019c1e5828f0092282ca2d85050382010427886f90f86138c02b8501063a15b43288451211222fc461820b10da20749988fdf012e36fc27240678a3e012450586f9008213c489d88bb101a2264280805d87761bbc1068139009e0b2c276405787960124505945b0a0a13248d6825909ca19341f384150ad901067c78041041601f2020c057008200ba02bc303165a147a020c07d00ae010428f40578012012450594e7118620741ed82050c8e242c1c183810f86138c79180572836141202bd4e711763eac45f886d0df2132491986850bee4ddc6d893fa8093017428f94650a02015c024814f0a92) (ReplayFast.packedGroup 6 0x2b43a58009005a154436f858709161244363907b0c363d5201bc5ad0c8e3e74461881d117e21b43a588b30b7e0f6c31584a1040200bc87285510ab9005e006802b0e0600040088009003a00dc18194e71f32005a01bc7b70ce2422c18e87c10322323200bc011003a1d2c1e985ad001222cc2df86270c5618a4250802f21ca00b486c86df0bbe0dec30f86170c361544206829a801b00ac00e800d0606539c461881d07ae0dfc00b400d80220074000802b006e00243238045105200342114045a3561aac33886f921162dc40c887c0801b004400e8001005600dc0048647001a006e4148a0121162dc40c88706801b0044004801d000200ac01b88290c8e00343ad908b16e2064438c400d90fe0074a6e8011001220a47c988c3103a22f44228001005600dc381870f001a006c01786e1008a1d0c38e84c9030e1cb41bf83d707b20c1c18281c303662afa022c01100120074000802b006e20a4006801b005e1b84315887f29ba3e4c461881d023622ec406882f0e06191c8458b711766004c145828d0fa605e402287a110c6011c102927f0a7a11dc3968d1f06fe1e2c18283d6808f0044004801d000200dc009908b14ae36fc2e04045a9ba1ed43c18413112239641d84041867a1a941a2402d89ba422c174401b80220074056800910523e4c461881d11763eac45e884510fe20d4323874b0aa2011438e87a30082132464b84510036527c56f841522da1b7c200868509f600b45ea4045a1161704a72823309b900364368647008a4394250800d05da51f41744045906a00bc01c8dcb0f45010617494e50f4500e632382ec806f002432387590b0a3e6c1c388bb11861fdc41a880d103a4f343db91ab0eee023c53680a8805700040088009003a1d2c030813d005616b401b92470b6622fc45d88c30fee203440e80390eb215c49e691ab109100e692388c3103a22ec40688bd100a171c2de838507ae0c0c0c586d924322ecc1fb828b23161ef201bc3710eba0c748458c8d1ac21cdc1c384d502ee1a3c41a8f37235600bc3b6888114d900ae323802b006e0dc43ae876b063a1be4646921f09aa05dc4458f37007100de92388bf117a21b44358c1b002a00bc837877680573e7445e886b0056422c2ba8c1b0e6d00ae3ae8c1b0eb100760008011003a00ac00880090fb61f2c2c78631006e1ce423180451e2216ac90081811022204c020878f0b2a1f342b286290fca17842288f6d08a614bc43a853f09a2016a022c02b006e0044318858f02ee429c408880b1032010437085950f9a18a436d85e1115216b443d86ff0e4e1cb4559837f012a49341eb82ff014d01064058819101e201431880370cee153c1c29219015a29a41eb8223051e1b3a015c0110012087c0179517076e0eb453484e70bc1006e2538068802717f4302831d12960e82008c00128b600442a587e5008200ac00d8f9d11762034023804900260114119802e808b004c37580010022152400d802b010e516c020854b0fca3e7445d880d008e22fc4368835105e070425184370859004e00080110a92006c015808728b601042a587e51f3a22ec4068047117e20d4022802f14da004c42840478c0a11445d98574808b00442a4801b1052152c3f2802b1f3a22ec40688bd00820834a2d800103820054853817717b204d40978045048a18e45d184c90e0d01167ce831d117e20a4461881d10da21fc43b94dd008a0e3c5b68046808b2b7c6df807f012d006e015839d0082516c008854b103e1524000858f0b56290401b831d08a21324024861d0ace1bec00d87cd10f618a436d88a90f3d006e008854b0082516c2d5845100f629a4015839d006e165400d404180823e3c3d14041a8b61704008854b0bc21f942a487931f36230c40e88bb101a22fc43686f900021ddc3f687dd03820c7404b83a10d0e18140224011800200ac465804100d61ddc2f080110ca901ae01588cb28b60004039860508a215d403585aa80e700ac46580410002070403d80490f6e1f243ec8a690f7e0c743a986f7117e230c436881d012e36fc03940418056232c106945b000201042ba85ab063a01ac30280490e0e1bdc90f855d0026222c2508233001a1372035d45b0b822ecc7f088c30ea5010601588cb000201043bb85e1008a18146a28bb2808b011426494ad0f25011646585e100021ddc18e80490cde1bdc30185fb0e722e8c029848d0eda165400940418056232c106800108a201240ac82430082157400992fd0942165403c80451052508c3aa88bb015e203400a9515214d011630e8a4103f61f32020c24319c6004a015cf8f28b61e8c38e8451119601243188a011f6222fc43f94ad0eb622c48b6945f10de128c03b875c8037090c015844b2782019c01780a50c8202b4119849107960fec1ff80410312006c073836f2356051476a40418056112c9e08067005e090c32080ad09220ffc00080150466070402085c90b9a05147818be3041a36849f78e088083112c9e08067005e02941218641015a12441fd834d04663e3499b8145067e01046d08f07070a149439b4041848605147488233067d00ae009824300920b240e08463028a19040568233067e3c0c5f18acd190e00ac2448f091dda0fcc0f884311b42045c0788d6a8057090ca4c401386fa012403582430e1e00c4106945b005e00ac02086e10092))) (q (q (ReplayFast.packedGroup 6 0x5c42af81ed05a9001e00b8055041a0cdc2af800d0086378c193820d00b60ee495c8e33001a0c9c10681c119d601040fa800680b700346f1843f041a07040128153028e016c0fa800702e2078a003c00b1c260b3c1ea8007102e37fa02dc00d028e0c9c1e7820d03ee49d40658091036e0a5431281710d95010e0068de3061213d4335828f0796051c9b491c5008501560068375002e43640b78634802f005c028c00d004a00a200bc00d0986130421484cb09ea0cdc19c80ad0916005c038404f815a006c24a404980e63b42020c3dd013a0dca015c5b900e500a6008800d0002132c014871d0eb21d740828385005a00cc015802e806700341c2803b0de2092c3a888bd10d6306c13787470e86534410282031e3610f478787bd00c621543c588c3103a22ec7d58845100a22fc417844f0a2e1324919817f02f64a7c8dd803309fe0d0402082e9063e15dc02a862d0f0603bc2079024805b0e1401d86f10e8e1d0c38e8009009200bc02786710ca6337c89d904502ca22f4461886b103a00b460d404f801a113c01d841d07960c3c14787a326d2491450088bf1c8a52b43ad4049870a00ae0068375007643643d186170ca2491468388c30b5a2074a2e859a8053003401d8001099601241b886f10aea01ec0238009009e0c84191831b0d4a002401d87df0fc2541c1c3912f04ea22ec40683a502ee061402d87b70ca61ddc0288571001a1c2c106803b295a00ac1e48cf3005e0dd4014405180a244ba02dc03b225e22f443580090de21f7c3f093550eee15c4328805188a20142027c00d041a00ec8b593310f6e10741e587770ca21144044874f070e05dc14393b30b0a0c3c36e93690ae1012601d831d00921bc436c8ea119aa0e1490f86b30be6200440c88a506820f5c60d810301c2099c21e8f71292e422c3ea4049801a132c03d8737001a00ec8458009041a0c7426580131ac20e1c347841d07961db43a98089117605dc40693b307421dac14385f90dba0c3c9b48694805b10f401640459552155c668402d805a0f5a01fca9907aa0ab201dc001007e015c03486d90092018437a803b008a1324008805f009e226c453404f801a015c02d8011046600bc02f803b008a113c02480610e721324000803f00d21b6402e94fd001208341c286eb079e1bd4a5c85ad23ba16342ed8223052a013c4c982ab00ca10741e582f880b7000401f805700d21b6402480610dea00ec02284c90022017c18e873900f215943d5879d101e22941c294b9113242ac2d680652356016a02bc00d041500ee006803a8093003425f800d009213d4008805f00ee01a40e994ad28ca0114004803f0302015c3d68c7f02420194111900109d616e4045869880bb003418e885b10c206747f0805b1132173c03240278012353c24e8d5c803f1bac8ee85da8003004403783bb0272009c00083cf0dde017427690010b4e2a1c1f5801f080e0012037c28507760004056801b0651015e02b806e80b3015c02c408380ae020a043c0570175021602b8e1c80ff015c16b407b80ae207a03cc0570f9901de02b87ca80e7015c1e9406b80ae1542034c0570ced019602b8a6880c3015c520405f80ae18c202dc0570c39012602b85e0808b015c2d5403f80ae163a01cc35f00bd00de65581a519a100ce08d83c6805b4fac1ec402b801a1bac29485e9219a19d200ec60d0c2a0bca00dc3130ead005e866865b0626122a008c293001a0edc1c8807d0132004200ac3950d91004681f83bf206d003600e94e70022002400e8001002a00340e98575003622ec4068bb30c0a429c0bb88bf106a1c3432385c1002e08040e2842d093600bc2508029815a0ed40a540178022002400e8001002a00340e98575003622ec4068bb30bf20a1c461881d117e21b443b801707b20f6c750837f05fe1cdc37094d50b5a41bca3f802f0942011200dc015002e00340e9871c802b005c000801d0c8e00440048f9d117e22ec41a886d101a006c01780ad002a08cc90082e90f4618a436d88a90b5a21bc2d785bd04ca1d749fd944b094210248df93de80370034008801d0002005c00486471f3a230c40e88bf10da20d44178521008e046c84587470e86006c3d1906f1f8229b425284e70b5a0c14219806304ca00cc41385af150204da00dd08b0e8e1c343d1844f0c8e3e7445d8fab0a5e134435886a90d4622f440288bf10da20d48378fc1094629b4252803f060a10cc1ef949707aa0d0200bc065001b00040088009003a00ac00683b7065a0eb4a0c821f1e5600bc0bb801709ce17043238f9d11763eac381844f0a5e131c3708fec802f1ea40c387c0801b004400e80010056003401b8305060e0bfc00b85ad0c8e00247ce88c3103a22fc43688bb0e0600a4a3f84a100364394017906f0eee1e8c3c986f90071006e43685ad28fe128414782c9101a21fc43b870f0c8e011401784ab008e046c024802d25f600c400d94dd2a221e2c3da824104320c7c17283a10e390126436947f095621dc32387350db62cc42bd8579044a119423383ef283e01243ad94b50e39012684590a7051a1f540bc8f7e808f1d648458574808b16b405687f90446122c1f685870afa00b2014c011003a00dc17f828f0012189c3158629005e1fe4014802d008a161c0f9402984fe43947a9919f0b0e00a2022c011003a00dc17f828f0ff2) (ReplayFast.packedGroup 6 0xa4005803b000e190c20e83fd1f361edc3bb8571117e20d471f4007800600340008057001e00ec1b886f10052001c00a8751117e21fc2d68777116215c43488018802b0034007801100521822009c00d015a03fa008c011001a001c0274011801a001c24a800d001e0c240148005801a00142b1400f801a005a003c00d000e00a401094c50049001e001800d0002015c1b8803b0de2083c2b185dd094200bc01280670eee1944a1188bf106a531c09a80750932157c866808f00d61b9c0e082b3028e0d7c16a4003801a001c001837521b2193c18a80ad001e006c026400380760034003800f004200a42f283990006004c1fe80d904ee038c036400f801e154c02890e50051003e01d8011001e000c00680070732179400983fd01b209dc03a806c8023003400383990bca028c056801100260ff406c8277000e007c17794c680270034105807d0eba1a3c65b8694802302b4001c00d0de21b6401780070bca082c03e81d5117a22ec4068003004a00b4019871c8007003400186f10e6a0c744ae93e700a60e8c29180250f81003e006800706ea46fc2d4400380060024a2d8029001a001c2f2803b000600247c7800f00060024a2d8011001a1f0438e8719097e004a008c00d001e00442288015097e18cc380875b0f5200bc020838e802b003c00a875b0f5206544ae4015800652b40044011801a19543d18793097e50d43b6400f80060024a2d800f002201543e0871d002750d439b4011801e52dc42587a3002642ea007c0810007003400780030382001c008836106ca0d7400a8375064e0c240f7801d0c22188430c850f0336154c2ac803500fa009a00ec00d000600441b0800f06ca070400a868b20d629ac0b6823f04fa097472b8e2d1c32318456780d7057500560068011001e0cdc001816d04c60e6c13e80070c6e1a6c0068011001e0cdc001816d04c60e6c13e926d06c20d9400386370d1607049408a6b1cae3b3c7608e2d1c3210ec0728acf0fe2210c2598a7305063b32008c00d000607040088db303a6001c007801500520b8a00ac00d06ea00542ac8004802b0034001801102d208fc1288327038236cc269870d021a00542af8507266a4bf40118fe701921adc115860b0526076a00ac00f0aa63a32008c00d002a003c00181c1002200740c68d6d226500760068007010617946b691710ab206da008c02b00220072015c00f002a0edc0e080731cae39e41ea8dd90aaa3b3200ac05d001a001c00780150c6e00ac0068015000e003c2cd8e571cf23b3c7608dbd19760f541fe843b169a0adc0af8fe51c5a2f3441b8d8a80573ca400e4015801a001c00782e30996070431b8003002a01f40434015801a001c17184cb00fa003400380850b35003e00a800e803b07040398e98802b00340e08011061e00dc01c8048801f007400781c1006e362c6ec81c518c1003e006802b0382000c01e8563001e439401a400f801a0704001800f003a00ac00a803d0ac612ec223803102d21bb40354031800604540e0800702a24bc427a81d318da09dc24e8b3715362dbc5788b7701aa1c44018873a807b0034003830906ee11c4104800d08e2003c0b486ed00d61cfc29980de805700342ae83770abd0056003801500f9007600681c1061e3b9200ac00d0d91003e006833727da132c02c4003866e000c00e803d001e158c006820f009600547d4400f801a003c00e800303820cdc2658fa9041e00aa01ec00d003a070401e830f20d500f6006801d00060c240258042803b003c00e803d0aaa089a01ec01d001e00f4655401d801a003c00382e3008a003400382e3001e0074a0480398aae3b3200ec00d0006003c0038637003a0b8c0e080730072155c2124039801a001c001800f0c6e00740e0807307563aba00ec00d007218ba007c00d000e003c19b800304c649c40e080f8801f0704835803f001a001c2f24003801a000c0e08007001e007417185e520d5007600680030382007432c8ac90d95007600681c1000603ac00380f8801f003400181c1007e003c00e84bb088e3f4c1b98ccb0d960b74792403f8382154c2ac8d6d1735003e006805b000607040039171001e1924017805d227e2e6c5d381b7199601ac039870d0e820cb4805803e80bb003400386e880b7003400181c1000e1ba4852401d81560fd41b94003803a000c021c1c1005700dca04401d80060704015801d0aae3b3401bc00d00220c3c039402b801a083c0018555047e00dc668827b0085007600681c10006007400386c300560694556402b801a09cc0d68270803b0034003801d0ce6084410783cf0022179406c807f0d05000e00680070056000c2aa855705c5000e0068007005600dc66881a30006156432b402b9956003402d8aa9281230fc0e08007155e0f54629855315e20eac327802a80b70ccc6e14055801a001c3644043834209ca020d47505d5001e01d800d0082001c25f807d001a074c25f873700521d748459499001101062d6803b1836229445b912f0075005e3498024800f003400385ad00761e4c32882a104161daa003c00d09ea005c02a8025000e01ac2af800d09ea0154012800700d6005c19b820f04220ee495c80191d1e47141c28eeb11021db2003c017041a158c006820b000e01546f1820d002e010452881ed2145010600b820d000e070419b92b902da)) (q (ReplayFast.packedGroup 1 0x3c0148057000e16143bb803b2932002400284a106221edc20e8575089e0dc43788755015e004483a8046800f0034001800f000215d4017844f0022) (ReplayFast.packedGroup 0 0x3c00880290026000c0068001005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28999 : (runProg 6 (evenMask 217) (s28999,get4 s28999 0) p28999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h62 h64 h78 h86 h91 h96 h103 h106 h108 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28999 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,(R Z5579 u62 62),Z758,Z758⟩,⟨Z1750,(R Z6912 u108 108),Z1750,Z1750⟩,⟨(R u53 Z2731 53),(R (R Z7483 u47 47) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3791,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1013 68),Z6022,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1957,(R (R Z7033 u64 64) u110 110),Z1957,Z1957⟩,⟨Z2897,(R Z7708 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1187 32),Z6374,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2228,Z7216,Z2228,Z2228⟩,⟨(R u121 Z3028 121),(R (R (R Z7847 u47 47) u64 64) u108 108),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z615,(R (R Z5010 u62 62) u103 103),Z615,Z615⟩,⟨(R u32 Z1405 32),Z6716,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2585,(R Z7342 u64 64),Z2585,Z2585⟩,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R Z5707 u62 62),Z859,Z859⟩,⟨(R Z1813 u103 103),(R Z6941 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2750 117),(R Z7575 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3841,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1103 86),(R Z6100 u64 64),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2030,(R Z7104 u47 47),Z2030,Z2030⟩,⟨(R u57 Z2916 57),(R Z7752 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z440,(R (R Z4545 u62 62) u103 103),Z440,Z440⟩,⟨(R u57 Z1253 57),Z6470,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R Z7244 u110 110),Z2295,Z2295⟩,Z3091⟩,⟨⟨(R u78 Z679 78),Z5204,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z6759 u108 108),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2658,(R Z7397 u64 64),Z2658,Z2658⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z938 u27 27),(R Z5816 u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6979 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7626 u64 64) u108 108),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R u86 Z1125 86),Z6210,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u112 Z2073 112),(R Z7153 u108 108),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2936 121),(R (R Z7783 u31 31) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4677,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1311 u30 30),(R Z6546 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 Z2428 112),Z7266,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z705,Z5328,Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z6828 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2679,(R Z7439 u108 108),Z2679,Z2679⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z976 4),(R Z5868 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1919 u103 103),(R (R Z7005 u31 31) u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2847 117),(R Z7672 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4220,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1163,Z6306,Z1163,Z1163⟩,⟨(R u121 Z2126 121),Z7182,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7824 u47 47) u108 108),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4723 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1373 91),(R Z6654 u108 108),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R (R Z7287 u47 47) u110 110),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3257⟩,⟨⟨Z740,(R Z5413 u62 62),Z740,Z740⟩,⟨(R u1 Z1663 1),(R (R Z6882 u47 47) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z7463 u108 108),Z2707,Z2707⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R (R Z5661 u62 62) u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1765,(R Z6923 u31 31),Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z7488 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1038 53),Z6038,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u110 110),Z7041,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2901,(R Z7722 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z404 1),(R Z4472 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1205 u22 22),(R Z6398 u64 64),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2237 u108 108),(R Z7224 u47 47),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7852 u47 47) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z5042,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1412 32),(R Z6730 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2605,(R (R Z7365 u31 31) u108 108),Z2605,Z2605⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u22 22),(R (R Z5741 u62 62) u103 103),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1817 u103 103),Z6957,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z7594 u30 30) u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3860,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1110 86),Z6126,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2040,(R Z7113 u108 108),Z2040,Z2040⟩,⟨(R u57 Z2921 57),(R Z7757 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4592,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1270 121),(R Z6490 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2316 u47 47),(R (R Z7248 u30 30) u31 31),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3100⟩,⟨⟨(R u78 Z684 78),(R Z5263 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1473 u31 31),(R Z6770 u31 31),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2663,Z7416,Z2663,Z2663⟩,Z3380⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z944,(R Z5833 u62 62),Z944,Z944⟩,⟨(R u68 Z1863 68),(R Z6988 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),(R Z7642 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z329 u103 103),Z4056,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1129,Z6226,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z7160 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R (R Z7788 u31 31) u47 47) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4688 u62 62),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1325,(R (R Z6566 u30 30) u64 64),Z1325,Z1325⟩,⟨(R u112 Z2434 112),(R Z7273 u108 108),(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R Z3209 u110 110)⟩,⟨⟨Z716,(R Z5361 u62 62),Z716,Z716⟩,⟨Z1594,(R (R Z6847 u30 30) u64 64),Z1594,Z1594⟩,⟨Z2693,(R (R Z7444 u30 30) u31 31),Z2693,Z2693⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z984 4),Z5954,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z7015 u64 64),Z1937,Z1937⟩,⟨(R Z2881 u64 64),(R (R Z7681 u64 64) u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4240,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1167,Z6326,Z1167,Z1167⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z7187 u64 64),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 Z2979 121),(R Z7830 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4731 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1379 91),Z6668,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7291 u47 47) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3261⟩,⟨⟨Z745,(R Z5530 u62 62),Z745,Z745⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2714,(R Z7469 u108 108),Z2714,Z2714⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z5693,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1777,(R Z6928 u110 110),Z1777,Z1777⟩,⟨(R u117 Z2741 117),(R Z7511 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z6058,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1975 u110 110),Z7051,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2905,(R Z7732 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z421 65),(R Z4508 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1215,Z6422,Z1215,Z1215⟩,⟨Z2250,(R Z7229 u31 31),Z2250,Z2250⟩,Z3072⟩,⟨⟨(R u78 Z631 78),(R Z5049 u62 62),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1423 91),Z6741,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2611,(R Z7380 u47 47),Z2611,Z2611⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z895 86),(R (R Z5750 u62 62) u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1827 4),(R Z6968 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R Z7603 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u86 Z1116 86),Z6162,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2053,(R Z7131 u30 30),Z2053,Z2053⟩,⟨(R u57 Z2928 57),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4613 u62 62),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6510,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,(R (R Z7256 u30 30) u64 64),Z2334,Z2334⟩,(R Z3104 u108 108)⟩,⟨⟨(R u78 Z692 78),Z5288,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1499,(R Z6788 u108 108),Z1499,Z1499⟩,⟨Z2668,(R Z7422 u64 64),Z2668,Z2668⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u91 Z952 91),Z5856,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1885 53),(R (R Z6992 u30 30) u31 31),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),(R (R Z7649 u30 30) u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨(R Z1154 u31 31),Z6250,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2102 57),(R Z7165 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,(R Z4701 u62 62),Z541,Z541⟩,⟨Z1336,(R (R Z6586 u31 31) u110 110),Z1336,Z1336⟩,⟨(R Z2453 u103 103),(R Z7277 u64 64),(R Z2453 u103 103),(R Z2453 u103 103)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R Z5388 u62 62),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨Z1599,Z6863,Z1599,Z1599⟩,⟨Z2698,(R (R Z7452 u30 30) u64 64),Z2698,Z2698⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),Z5974,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z7021 u64 64),Z1942,Z1942⟩,⟨(R Z2885 u64 64),(R Z7691 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4272 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1175,(R Z6336 u110 110),Z1175,Z1175⟩,⟨(R (R u106 Z2187 106) u110 110),Z7194,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3000 57),(R (R Z7834 u47 47) u108 108),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4929,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),(R Z6682 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7301,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R u112 Z3293 112)⟩,⟨⟨Z749,Z5555,Z749,Z749⟩,⟨(R Z1734 u42 42),(R Z6900 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2718,(R Z7474 u108 108),Z2718,Z2718⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5699,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,Z6935,Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R (R Z7535 u31 31) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3833,Z228,Z228⟩,⟨(R u117 Z1064 117),(R Z6082 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1998 u47 47),(R Z7079 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2909,(R (R (R Z7737 u30 30) u31 31) u110 110),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z428 65),(R Z4538 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R Z6446 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z7237 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z5054 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1435,Z6746,Z1435,Z1435⟩,⟨Z2635,(R Z7390 u108 108),Z2635,Z2635⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3688,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z908 86),(R Z5805 u62 62),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1836 4),(R Z6973 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2785 117),Z7621,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨(R u86 Z1121 86),Z6182,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2068,(R (R Z7136 u30 30) u64 64),Z2068,Z2068⟩,⟨(R u121 Z2932 121),(R (R Z7778 u31 31) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4641 u62 62),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1290,Z6526,Z1290,Z1290⟩,⟨(R Z2345 u110 110),(R (R Z7261 u31 31) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5308 u62 62),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1536 78),Z6823,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2674,(R Z7431 u47 47),Z2674,Z2674⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z961 91),(R Z5862 u62 62),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1905 117),(R Z7001 u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2834 117),(R (R Z7657 u31 31) u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4115 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1158,Z6286,Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7172 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2950 57),(R Z7818 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4715 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1368 91),(R Z6634 u108 108),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2500 112),Z7281,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3245⟩,⟨⟨Z735,Z5407,Z735,Z735⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6869 u108 108),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2703,(R (R Z7457 u31 31) u110 110),Z2703,Z2703⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3784,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1006 68),(R Z5994 u31 31),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,(R (R Z7027 u108 108) u110 110),Z1949,Z1949⟩,⟨Z2893,(R (R Z7701 u31 31) u110 110),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z379 68),(R Z4305 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1179,(R Z6348 u64 64),Z1179,Z1179⟩,⟨(R Z2210 u47 47),(R Z7198 u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7840 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z611,Z4975,Z611,Z611⟩,⟨(R u91 Z1391 91),(R (R Z6700 u64 64) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2581,Z7318,Z2581,Z2581⟩,Z3301⟩,⟨⟨Z753,(R Z5564 u62 62),Z753,Z753⟩,⟨(R u106 Z1740 106),(R Z6908 u31 31),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2725 53),(R (R Z7479 u108 108) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z764 32),(R Z5582 u62 62),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u106 Z1752 106),(R Z6913 u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3801,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1015 68),(R Z6026 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1962,(R Z7034 u47 47),Z1962,Z1962⟩,⟨Z2898,(R Z7715 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z396 1),(R Z4413 u62 62),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u32 Z1191 32),Z6378,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2233,Z7220,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7848 u64 64) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R Z5027 u62 62),Z618,Z618⟩,⟨(R u32 Z1406 32),Z6719,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2598,(R Z7352 u64 64),Z2598,Z2598⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5723 u62 62) u103 103),Z864,Z864⟩,⟨(R Z1814 u103 103),(R Z6942 u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2751 117),(R Z7577 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3854,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1104 86),Z6102,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2033,Z7105,Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4547 u62 62) u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1254 57),(R Z6474 u108 108),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2302,(R Z7245 u47 47),Z2302,Z2302⟩,Z3093⟩,⟨⟨(R u78 Z680 78),(R Z5206 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6760 u110 110),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2660,Z7404,Z2660,Z2660⟩,Z3373⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R Z5826 u62 62),Z940,Z940⟩,⟨(R u68 Z1854 68),(R Z6981 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,(R Z7628 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R u86 Z1126 86),(R Z6214 u108 108),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u112 Z2076 112),(R Z7155 u47 47),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2937 121),(R (R Z7784 u31 31) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4680,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1313 u30 30),(R (R Z6550 u30 30) u108 108),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 Z2430 112),(R Z7268 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R Z3205 u110 110)⟩,⟨⟨Z706,Z5334,Z706,Z706⟩,⟨(R u91 Z1591 91),Z6831,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2680,(R Z7440 u110 110),Z2680,Z2680⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3742,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z978 4),(R Z5869 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R (R Z7006 u31 31) u47 47),Z1924,Z1924⟩,⟨Z2859,(R Z7675 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),Z4224,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1164,(R Z6310 u30 30),Z1164,Z1164⟩,⟨(R u121 Z2128 121),(R Z7184 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2976 121),(R Z7825 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4724 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1374 91),(R Z6656 u108 108),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z7288 u110 110),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,Z3258⟩,⟨⟨Z742,(R Z5415 u62 62),Z742,Z742⟩,⟨(R u65 Z1689 65),(R Z6883 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2709,(R Z7464 u110 110),Z2709,Z2709⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z786 78),(R Z5678 u62 62),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1770,Z6924,Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z7490,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1041 53),Z6042,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1972 u110 110),Z7047,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2902,(R (R Z7724 u47 47) u108 108),Z2902,Z2902⟩⟩,⟨⟨Z410,Z4499,Z410,Z410⟩,⟨(R u86 Z1209 86),Z6402,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2238 u108 108),(R Z7226 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z627 78),Z5044,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1413 32),Z6731,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2607,(R (R Z7366 u31 31) u110 110),Z2607,Z2607⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z888,(R (R Z5745 u62 62) u103 103),Z888,Z888⟩,⟨Z1818,(R Z6958 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2756 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3861,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u86 Z1113 86),(R Z6130 u30 30),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2042,(R Z7114 u110 110),Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R (R Z7758 u30 30) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4604,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u121 Z1271 121),(R Z6492 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2318 u47 47),(R Z7251 u30 30),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u78 Z686 78),(R (R Z5266 u62 62) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1476,(R Z6778 u64 64),Z1476,Z1476⟩,⟨Z2665,(R Z7418 u108 108),Z2665,Z2665⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3725,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z945 91),(R Z5835 u62 62),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1871,(R Z6989 u47 47),Z1871,Z1871⟩,⟨(R u53 Z2810 53),(R Z7645 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4060,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1135,(R Z6232 u64 64),Z1135,Z1135⟩,⟨(R u57 Z2097 57),Z7161,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),(R (R (R Z7790 u31 31) u64 64) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4695,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1326,(R (R Z6568 u30 30) u64 64),Z1326,Z1326⟩,⟨(R u112 Z2437 112),(R Z7274 u110 110),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3211⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z5369 u103 103),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R u91 Z1596 91),(R (R Z6851 u31 31) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2694,(R Z7447 u30 30),Z2694,Z2694⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3749,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),Z5962,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1938,Z7016,Z1938,Z1938⟩,⟨Z2882,(R (R Z7684 u64 64) u110 110),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z366 68),(R Z4245 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1169,Z6328,Z1169,Z1169⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z7191,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7831 u47 47) u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4732 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1381 91),(R Z6672 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7292 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3263⟩,⟨⟨Z746,(R Z5538 u103 103),Z746,Z746⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2715,(R Z7471 u47 47),Z2715,Z2715⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z5696 u62 62),Z811,Z811⟩,⟨Z1779,(R Z6929 u47 47),Z1779,Z1779⟩,⟨(R u117 Z2742 117),(R (R Z7527 u30 30) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z6062 u30 30),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1976 u110 110),Z7062,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2906,(R (R Z7734 u30 30) u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z422 65),(R Z4520 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1218,Z6426,Z1218,Z1218⟩,⟨Z2252,(R Z7233 u108 108),Z2252,Z2252⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z632 78),Z5050,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1424 91),Z6742,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2613,(R Z7382 u64 64),Z2613,Z2613⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z897 86),(R (R Z5752 u62 62) u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1828 4),(R Z6970 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),(R (R Z7604 u31 31) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u86 Z1117 86),Z6164,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2055 u48 48),(R (R Z7132 u30 30) u108 108),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4616 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1279 121),(R Z6514 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,(R Z7258 u31 31),Z2336,Z2336⟩,Z3105⟩,⟨⟨(R u78 Z695 78),(R Z5290 u62 62),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 Z1531 86),(R Z6789 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2671,(R Z7425 u31 31),Z2671,Z2671⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3730,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u91 Z954 91),(R Z5858 u62 62),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1888 53),(R (R Z6997 u30 30) u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2821 53),(R Z7650 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4108,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1155 u31 31),Z6266,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7168 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4704 u62 62),Z546,Z546⟩,⟨Z1337,(R (R Z6592 u31 31) u47 47),Z1337,Z1337⟩,⟨(R u112 Z2488 112),(R Z7278 u108 108),(R u112 Z2488 112),(R u112 Z2488 112)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z732,Z5393,Z732,Z732⟩,⟨(R Z1603 u96 96),(R Z6864 u108 108),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2699,(R Z7454 u31 31),Z2699,Z2699⟩,Z3467⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),Z5978,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1946,(R Z7022 u108 108),Z1946,Z1946⟩,⟨Z2890,(R (R Z7693 u30 30) u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z373 68),Z4280,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1176,(R Z6340 u47 47),Z1176,Z1176⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z7195,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u57 Z3001 57),(R Z7835 u108 108),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4932,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1388 91),(R (R Z6688 u64 64) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7303 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3295⟩,⟨⟨Z750,Z5556,Z750,Z750⟩,⟨Z1735,Z6902,Z1735,Z1735⟩,⟨(R u53 Z2721 53),(R Z7475 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5700 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R Z6937 u31 31),Z1794,Z1794⟩,⟨(R u117 Z2747 117),(R Z7537 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3835,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u117 Z1065 117),(R Z6088 u110 110),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2001 u47 47),Z7080,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2910,(R (R (R Z7738 u30 30) u31 31) u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z430 65),(R Z4539 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z6450,Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z7241,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3078 u64 64)⟩,⟨⟨Z637,Z5055,Z637,Z637⟩,⟨(R Z1446 u96 96),Z6752,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2639,(R (R Z7392 u47 47) u110 110),Z2639,Z2639⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,(R Z5809 u62 62),Z914,Z914⟩,⟨(R u4 Z1837 4),Z6974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7622 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z303,Z3882,Z303,Z303⟩,⟨(R u86 Z1122 86),Z6190,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u112 Z2070 112),(R (R Z7141 u31 31) u110 110),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2933 121),(R (R Z7779 u31 31) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,(R Z4643 u62 62),Z493,Z493⟩,⟨Z1302,(R Z6530 u64 64),Z1302,Z1302⟩,⟨(R Z2346 u110 110),(R (R Z7262 u31 31) u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5310 u62 62),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6824 u108 108),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2675,(R Z7433 u64 64),Z2675,Z2675⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z966,(R Z5864 u62 62),Z966,Z966⟩,⟨(R u117 Z1907 117),(R Z7002 u31 31),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2836 117),(R Z7658 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4116 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1160,Z6294,Z1160,Z1160⟩,⟨(R u121 Z2121 121),(R Z7179 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),(R Z7820 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4716 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),Z6646,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R Z7282 u64 64),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,Z3246⟩,⟨⟨Z736,Z5408,Z736,Z736⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6872,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2704,(R (R Z7458 u31 31) u47 47),Z2704,Z2704⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3786,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1008 68),Z6002,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1950,(R (R Z7028 u47 47) u108 108),Z1950,Z1950⟩,⟨Z2894,(R (R Z7702 u31 31) u47 47),Z2894,Z2894⟩⟩,⟨⟨Z384,(R Z4307 u62 62),Z384,Z384⟩,⟨Z1180,Z6350,Z1180,Z1180⟩,⟨(R Z2212 u47 47),(R Z7199 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z7841 u47 47) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z612,Z4976,Z612,Z612⟩,⟨(R u91 Z1392 91),(R (R Z6708 u47 47) u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2582,(R Z7329 u47 47),Z2582,Z2582⟩,(R u112 Z3302 112)⟩,⟨⟨Z754,Z5573,Z754,Z754⟩,⟨(R u106 Z1743 106),Z6909,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2726 53),(R (R Z7480 u47 47) u108 108),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u32 Z766 32),(R Z5584 u62 62),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1755 106),(R Z6914 u47 47),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2735 53),(R Z7486 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3803,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1016 68),(R Z6028 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R (R Z7035 u47 47) u64 64),Z1963,Z1963⟩,⟨Z2899,(R Z7717 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u1 Z398 1),(R Z4415 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),(R Z6382 u108 108),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2234,Z7221,Z2234,Z2234⟩,⟨(R u121 Z3036 121),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z619,Z5032,Z619,Z619⟩,⟨(R u32 Z1407 32),Z6725,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2601,(R (R Z7361 u30 30) u64 64),Z2601,Z2601⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5728 u103 103),Z873,Z873⟩,⟨Z1815,(R Z6943 u47 47),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z7585 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3858,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1105 86),Z6110,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2034,Z7111,Z2034,Z2034⟩,⟨(R u57 Z2918 57),(R (R Z7754 u30 30) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4548 u62 62) u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6478 u110 110),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2304,Z7246,Z2304,Z2304⟩,Z3096⟩,⟨⟨(R u78 Z681 78),(R Z5233 u62 62),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z6761 u47 47),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2661,(R Z7408 u47 47),Z2661,Z2661⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z941 u27 27),Z5828,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z6985,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2807 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z321,Z3958,Z321,Z321⟩,⟨(R u86 Z1127 86),(R Z6222 u47 47),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2079 u103 103),Z7156,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2938 121),(R (R Z7786 u31 31) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z520,Z4684,Z520,Z520⟩,⟨(R Z1314 u30 30),(R (R Z6558 u30 30) u47 47),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u112 Z2431 112),(R Z7269 u47 47),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3206⟩,⟨⟨Z707,Z5336,Z707,Z707⟩,⟨(R u91 Z1592 91),Z6833,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,(R Z7441 u47 47),Z2681,Z2681⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3743,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z980 4),(R Z5871 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1925,(R Z7007 u31 31),Z1925,Z1925⟩,⟨Z2878,(R Z7677 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),Z4232,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1165,(R Z6314 u31 31),Z1165,Z1165⟩,⟨(R u106 Z2171 106),(R Z7185 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2977 121),(R (R Z7826 u64 64) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4729 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1375 91),(R Z6664 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7289 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3259⟩,⟨⟨Z743,Z5416,Z743,Z743⟩,⟨(R u65 Z1692 65),Z6886,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2710,(R Z7465 u47 47),Z2710,Z2710⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u78 Z788 78) 112),Z5683,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1771,Z6925,Z1771,Z1771⟩,⟨(R u117 Z2739 117),Z7499,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),Z6046,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1973,(R Z7048 u108 108),Z1973,Z1973⟩,⟨Z2903,(R (R Z7729 u64 64) u110 110),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z415 65),(R Z4505 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u86 Z1211 86),Z6406,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2239 u108 108),Z7227,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z628 78),(R Z5045 u62 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1418 u27 27),Z6735,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2608,(R (R Z7367 u31 31) u47 47),Z2608,Z2608⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z890 u22 22),(R Z5746 u103 103),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1822 4),Z6960,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),(R (R Z7601 u31 31) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3862,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u86 Z1114 86),(R Z6134 u31 31),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2046,(R Z7115 u47 47),Z2046,Z2046⟩,⟨(R u57 Z2926 57),(R (R (R Z7762 u30 30) u64 64) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4608,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6494 u30 30),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2319 u47 47),(R (R Z7253 u30 30) u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u78 Z689 78),(R Z5267 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1495,Z6785,Z1495,Z1495⟩,⟨Z2666,(R Z7420 u47 47),Z2666,Z2666⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z948 91),(R Z5837 u62 62),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1874 53),Z6990,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2817 53),(R Z7646 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4068,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1151 u31 31),Z6234,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2099 57),(R Z7162 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2942 121),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4696,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1328,(R Z6578 u31 31),Z1328,Z1328⟩,⟨Z2443,(R Z7275 u47 47),Z2443,Z2443⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z5371 u62 62) u103 103),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u91 Z1597 91),(R (R Z6852 u31 31) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2695,(R (R Z7449 u30 30) u110 110),Z2695,Z2695⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z987 4),Z5966,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,(R Z7018 u110 110),Z1939,Z1939⟩,⟨(R Z2883 u64 64),(R (R Z7686 u47 47) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4247 u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1172,(R Z6330 u108 108),Z1172,Z1172⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z7192 u30 30),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 Z2981 121),(R Z7832 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4926 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1384 91),(R (R Z6674 u108 108) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7298 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3291⟩,⟨⟨Z747,(R Z5539 u103 103),Z747,Z747⟩,⟨Z1712,(R Z6898 u47 47),Z1712,Z1712⟩,⟨Z2716,Z7472,Z2716,Z2716⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z5697,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z6931 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2743 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3831,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6074,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1981,Z7075,Z1981,Z1981⟩,⟨Z2907,(R (R Z7735 u30 30) u31 31),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),(R Z4532 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u86 Z1221 86),(R Z6430 u108 108),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z7234 u110 110),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z633 78),(R Z5052 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1429 91),(R Z6743 u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2623,Z7386,Z2623,Z2623⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z899,Z5792,Z899,Z899⟩,⟨(R u4 Z1831 4),Z6971,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7615 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨(R u86 Z1118 86),(R Z6166 u64 64),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2056 u48 48),(R (R Z7133 u30 30) u110 110),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),(R (R Z7768 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4632,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1280 121),(R Z6518 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u110 110),(R Z7259 u31 31),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z699 78),(R Z5301 u62 62),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1532 78),(R Z6790 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2672,Z7428,Z2672,Z2672⟩,Z3408⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z956,(R Z5860 u62 62),Z956,Z956⟩,⟨(R u53 Z1891 53),(R (R Z6998 u30 30) u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2822 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4112,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1156,Z6270,Z1156,Z1156⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7170 u47 47),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2946,(R (R Z7796 u31 31) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4708,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R (R Z6598 u31 31) u64 64),Z1338,Z1338⟩,⟨(R u112 Z2489 112),(R Z7279 u110 110),(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨Z733,(R Z5395 u62 62),Z733,Z733⟩,⟨(R u32 Z1623 32),(R Z6866 u47 47),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2700,(R Z7455 u31 31),Z2700,Z2700⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),Z5982,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,Z7025,Z1947,Z1947⟩,⟨Z2891,(R (R Z7694 u30 30) u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z377 68),Z4296,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1177,Z6342,Z1177,Z1177⟩,⟨Z2189,Z7196,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R (R Z7837 u47 47) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4935 u62 62),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1389 91),(R Z6694 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2560,(R Z7304 u47 47),Z2560,Z2560⟩,(R u112 Z3296 112)⟩,⟨⟨Z751,(R Z5557 u62 62),Z751,Z751⟩,⟨(R Z1736 u42 42),Z6904,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2722 53),(R Z7476 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5703 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6938,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R Z7552 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1067 117),Z6094,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2002 u47 47),Z7089,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2911,(R (R (R Z7740 u30 30) u31 31) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z6454 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u48 48),Z7242,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3085⟩,⟨⟨Z639,(R Z5056 u62 62),Z639,Z639⟩,⟨Z1447,Z6756,Z1447,Z1447⟩,⟨Z2646,(R (R Z7394 u64 64) u110 110),Z2646,Z2646⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z917,(R Z5812 u62 62),Z917,Z917⟩,⟨(R u4 Z1838 4),Z6976,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R (R Z7624 u47 47) u108 108),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z304,Z3883,Z304,Z304⟩,⟨(R u86 Z1123 86),(R Z6194 u30 30),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u112 Z2071 112),(R (R Z7144 u31 31) u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2934 121),(R (R Z7781 u31 31) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4644 u62 62),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1309 u30 30),(R (R Z6534 u30 30) u31 31),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62),(R Z7263 u31 31),(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62),(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5311,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1545 78),(R Z6826 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2677,Z7437,Z2677,Z2677⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z970,(R Z5866 u62 62),Z970,Z970⟩,⟨(R u117 Z1914 117),(R Z7003 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R (R Z7659 u31 31) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4200,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,Z6298,Z1161,Z1161⟩,⟨(R u121 Z2123 121),Z7180,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2973 121),Z7821,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4719,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1370 91),(R Z6650 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),(R (R Z7284 u47 47) u108 108),(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3247⟩,⟨⟨Z737,(R Z5410 u62 62),Z737,Z737⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6873 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2705,(R (R Z7460 u31 31) u64 64),Z2705,Z2705⟩,Z3488⟩⟩,⟨⟨⟨Z175,Z3787,Z175,Z175⟩,⟨(R u68 Z1010 68),(R Z6010 u108 108),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,(R (R Z7030 u64 64) u108 108),Z1951,Z1951⟩,⟨Z2895,(R (R Z7704 u31 31) u64 64),Z2895,Z2895⟩⟩,⟨⟨Z387,(R Z4308 u62 62),Z387,Z387⟩,⟨Z1181,Z6354,Z1181,Z1181⟩,⟨(R Z2214 u47 47),Z7200,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3026 121),(R Z7842 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z613,(R Z4977 u62 62),Z613,Z613⟩,⟨(R u91 Z1393 91),(R Z6710 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2583,(R Z7333 u30 30),Z2583,Z2583⟩,(R u112 Z3304 112)⟩,⟨⟨Z755,Z5574,Z755,Z755⟩,⟨(R u106 Z1746 106),Z6910,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2728 53),(R Z7481 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5586 u62 62),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1761,(R Z6916 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2736 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1023,Z6034,Z1023,Z1023⟩,⟨Z1966,(R Z7036 u64 64),Z1966,Z1966⟩,⟨Z2900,(R Z7719 u110 110),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z402 1),(R Z4416 u62 62),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1202 32),Z6394,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2236 u108 108),(R Z7222 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3037 121),(R (R Z7851 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z5034 u62 62),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1409,(R Z6726 u108 108),Z1409,Z1409⟩,⟨Z2602,(R Z7364 u31 31),Z2602,Z2602⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u22 22),(R (R Z5730 u62 62) u103 103),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1816 u103 103),(R Z6945 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2753,(R Z7587 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u86 Z264 86),Z3859,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1107 86),Z6118,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2036,Z7112,Z2036,Z2036⟩,⟨(R u57 Z2920 57),(R (R Z7756 u30 30) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4552 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u121 Z1268 121),Z6486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,(R Z7247 u64 64),Z2313,Z2313⟩,(R Z3099 u108 108)⟩,⟨⟨(R u78 Z683 78),(R Z5256 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1472 u30 30),Z6762,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2662,Z7412,Z2662,Z2662⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z942 u27 27),(R Z5830 u62 62),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1860 68),Z6986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),(R Z7640 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z328,(R Z3966 u62 62),Z328,Z328⟩,⟨(R u86 Z1128 86),(R Z6224 u47 47),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2083,(R Z7158 u108 108),Z2083,Z2083⟩,⟨(R u121 Z2939 121),(R (R (R Z7787 u31 31) u108 108) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4685 u62 62),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1316,(R Z6562 u30 30),Z1316,Z1316⟩,⟨(R u112 Z2433 112),Z7272,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R Z3208 u110 110)⟩,⟨⟨Z710,(R Z5338 u62 62),Z710,Z710⟩,⟨Z1593,(R Z6835 u110 110),Z1593,Z1593⟩,⟨Z2684,(R Z7443 u64 64),Z2684,Z2684⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3745,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z982 4),(R Z5872 u62 62),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1935,(R (R Z7008 u31 31) u64 64),Z1935,Z1935⟩,⟨(R Z2880 u64 64),(R (R Z7679 u47 47) u108 108),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4236,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1166,Z6322,Z1166,Z1166⟩,⟨(R u106 Z2182 106),Z7186,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7827 u47 47) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4730 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1377 91),Z6666,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7290 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3260⟩,⟨⟨Z744,(R Z5417 u62 62),Z744,Z744⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2713,Z7468,Z2713,Z2713⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z5685 u62 62),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1776,Z6926,Z1776,Z1776⟩,⟨(R u117 Z2740 117),(R Z7502 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z6056,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1974 u110 110),(R Z7050 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2904,(R (R Z7731 u47 47) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),(R Z4507 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u86 Z1212 86),Z6408,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2240 u108 108),(R Z7228 u30 30),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3052⟩,⟨⟨(R u78 Z629 78),Z5048,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1422 91),Z6736,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2610,(R (R Z7369 u31 31) u64 64),Z2610,Z2610⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z891 86),(R (R Z5748 u62 62) u103 103),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1825 4),Z6965,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),(R (R Z7602 u31 31) u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨(R u86 Z1115 86),Z6142,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2052 u48 48),(R Z7117 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2927 57),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4612,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6506,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2321 u47 47),(R (R Z7254 u30 30) u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u78 Z690 78),(R Z5283 u62 62),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1498,Z6787,Z1498,Z1498⟩,⟨Z2667,Z7421,Z2667,Z2667⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z950,(R Z5855 u62 62),Z950,Z950⟩,⟨(R u53 Z1879 53),(R Z6991 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),(R (R Z7647 u30 30) u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z333 u103 103),Z4088,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R Z1153 u31 31),Z6238,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2100 57),(R (R Z7164 u47 47) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R (R Z7792 u31 31) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4700,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1331,(R Z6580 u31 31),Z1331,Z1331⟩,⟨Z2446,Z7276,Z2446,Z2446⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z5386,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u91 Z1598 91),(R (R Z6855 u31 31) u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2697,(R (R Z7450 u30 30) u47 47),Z2697,Z2697⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),Z5970,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1940,(R Z7019 u47 47),Z1940,Z1940⟩,⟨(R Z2884 u64 64),(R Z7687 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4248 u62 62),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1174,(R Z6334 u110 110),Z1174,Z1174⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z7193 u31 31),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7833 u108 108) u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4928,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1386 91),(R (R Z6676 u108 108) u110 110),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7299,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3292⟩,⟨⟨Z748,(R (R Z5540 u62 62) u103 103),Z748,Z748⟩,⟨Z1718,Z6899,Z1718,Z1718⟩,⟨Z2717,(R Z7473 u64 64),Z2717,Z2717⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),Z5698,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6934,Z1787,Z1787⟩,⟨(R u117 Z2744 117),(R Z7533 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3832,Z225,Z225⟩,⟨(R u117 Z1062 117),Z6078,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z7076,Z1984,Z1984⟩,⟨Z2908,(R (R (R Z7736 u30 30) u31 31) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R Z4536 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u86 Z1224 86),Z6442,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7235 u47 47),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z634 78),Z5053,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u91 Z1430 91),(R Z6745 u47 47),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2634,(R Z7387 u64 64),Z2634,Z2634⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3686,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z903 86),(R Z5794 u62 62),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),(R Z6972 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R Z7620 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z301,Z3880,Z301,Z301⟩,⟨(R u86 Z1119 86),Z6174,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u112 Z2067 112),(R Z7135 u30 30),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2931 121),(R (R Z7773 u31 31) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4636,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1288,(R Z6520 u110 110),Z1288,Z1288⟩,⟨(R Z2344 u110 110),(R (R Z7260 u31 31) u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5305 u62 62),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6804,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2673,(R Z7430 u110 110),Z2673,Z2673⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z958 91),Z5861,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1903 117),(R (R Z7000 u30 30) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2833 117),(R (R Z7656 u31 31) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4113 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1157,(R Z6274 u108 108),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7171 u47 47) u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2948 57),Z7806,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4713 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,Z6630,Z1339,Z1339⟩,⟨(R u112 Z2490 112),(R Z7280 u47 47),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3243⟩,⟨⟨Z734,(R Z5406 u62 62),Z734,Z734⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6868 u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2701,(R (R Z7456 u31 31) u108 108),Z2701,Z2701⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1004 68),Z5986,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,(R Z7026 u64 64),Z1948,Z1948⟩,⟨Z2892,(R (R Z7696 u30 30) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),Z4300,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1178,(R Z6346 u64 64),Z1178,Z1178⟩,⟨Z2198,(R Z7197 u108 108),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7838 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,(R Z4950 u62 62),Z599,Z599⟩,⟨(R u91 Z1390 91),(R Z6696 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2576,(R Z7306 u64 64),Z2576,Z2576⟩,(R u112 Z3298 112)⟩,⟨⟨Z752,Z5563,Z752,Z752⟩,⟨(R Z1738 u42 42),Z6906,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2724 53),Z7477,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5705 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z6940,Z1805,Z1805⟩,⟨(R u117 Z2749 117),Z7555,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3839,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u117 Z1069 117),(R Z6098 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),Z7093,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z436,(R Z4544 u103 103),Z436,Z436⟩,⟨(R u57 Z1244 57),Z6466,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7243 u108 108),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3087⟩,⟨⟨Z651,(R Z5197 u103 103),Z651,Z651⟩,⟨Z1464,Z6758,Z1464,Z1464⟩,⟨Z2649,(R (R Z7396 u47 47) u64 64),Z2649,Z2649⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z921,(R Z5814 u62 62),Z921,Z921⟩,⟨(R u68 Z1848 68),(R Z6978 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7625 u108 108),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R u86 Z1124 86),Z6206,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2072,Z7152,Z2072,Z2072⟩,⟨(R u121 Z2935 121),(R (R Z7782 u31 31) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z515,Z4676,Z515,Z515⟩,⟨(R Z1310 u30 30),(R Z6542 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R (R Z2374 u14 14) u42 42) u48 48) u62 62),(R (R Z7264 u31 31) u64 64),(R (R (R (R Z2374 u14 14) u42 42) u48 48) u62 62),(R (R (R (R Z2374 u14 14) u42 42) u48 48) u62 62)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5312 u62 62),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6827,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2678,Z7438,Z2678,Z2678⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z973 4),Z5867,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),(R (R Z7004 u31 31) u108 108),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z7666 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4212 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1162,Z6302,Z1162,Z1162⟩,⟨(R u121 Z2125 121),Z7181,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2974 121),(R Z7822 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4721 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1372 91),(R Z6652 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),(R Z7285 u108 108),(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,Z3256⟩,⟨⟨Z738,Z5411,Z738,Z738⟩,⟨Z1659,(R Z6876 u108 108),Z1659,Z1659⟩,⟨Z2706,Z7462,Z2706,Z2706⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1012 68),(R Z6018 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z7031 u47 47) u110 110),Z1954,Z1954⟩,⟨Z2896,Z7706,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z389 1),Z4388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6358,Z1182,Z1182⟩,⟨(R Z2215 u47 47),(R Z7201 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3027 121),(R (R Z7844 u108 108) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z614,(R Z5000 u62 62),Z614,Z614⟩,⟨Z1394,Z6713,Z1394,Z1394⟩,⟨Z2584,(R Z7339 u110 110),Z2584,Z2584⟩,(R u112 Z3307 112)⟩,⟨⟨Z756,(R Z5575 u62 62),Z756,Z756⟩,⟨(R u106 Z1749 106),Z6911,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2729 53),(R (R Z7482 u64 64) u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28999 ok28999)
