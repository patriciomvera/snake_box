import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34302 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1035945568885194780) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 1144031961552781398) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056429) (lf 7969876222341210996748) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 774706006386376734) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577765) (lf 1134993975838244894) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 124805308383252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362329948336) (lf 990900779605344276) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 963865984212058158) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 17181925536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065690684) (lf 936845490254381104) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 837756402512576650) (lf 1144052852743716988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341807) (lf 9298185936127558189114) (lf 4228341807) (lf 4228341807)) (node (lf 6107553823) (lf 1022431477373730878) (lf 6107553823) (lf 6107553823)) (node (lf 3227943) (lf 1153040263674527792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 1144052852273938460) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1135033558256894048) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 846764700405825550) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 918828890909671468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 9371783753541599313964) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656582) (lf 137999447932950) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056419) (lf 1153012774138593302) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 113258758144078) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 1135009369000722486) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1022421580158320678) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105597) (lf 972881983854805054) (lf 2105597) (lf 2105597))) (node (node (lf 2080595991) (lf 954857684640038940) (lf 2080595991) (lf 2080595991)) (node (lf 69823216607263) (lf 1035940071327137868) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 1044959921408114758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 1153040264479834172) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 954849988058726430) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022413881831981068) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 7969849201842958352398) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 927837189676056622) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 1135001672419590188) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 1022413882771505178) (lf 14027432137) (lf 14027432137)) (node (lf 2089207) (lf 882793498230161434) (lf 2089207) (lf 2089207))) (node (node (lf 7895918115861830975622) (lf 1026938371710943318) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178115550791936065562) (lf 6443188278) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438467608) (lf 1022424879364341808) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 1153025969217847332) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 117653515976732) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 1035941170838716494) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 135805324288199) (lf 17181925596) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227973) (lf 140752253911108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 1253511) (lf 1253511)) (node (lf 26941055131685) (lf 927828391100006430) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936145) (lf 936836693356052500) (lf 17248936145) (lf 17248936145))) (node (node (lf 5435957263) (lf 117656670355510) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 1135002771930923054) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369477) (lf 138001327063100) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753999036600) (lf 7969849208440028119066) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12416393365) (lf 125353251864672) (lf 12416393365) (lf 12416393365)) (node (lf 4094124061) (lf 954865381624414266) (lf 4094124061) (lf 4094124061)) (node (lf 138553297895628) (lf 1044959920468590648) (lf 138553297895628) (lf 138553297895628)) (node (lf 3227927) (lf 1153022671488221232) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 1144026463994478620) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1144030862041104468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257833) (lf 882793497290637324) (lf 15638257833) (lf 15638257833)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 96218610196643) (lf 125351037190172) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023109831) (lf 126450683084890) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056431) (lf 990906276626694156) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 954849991347306526) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 783720899202629676) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 1022413882368851988) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 720660612841160726) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 1135009369605242938) (lf 10403094675) (lf 10403094675)) (node (lf 12685090981) (lf 1035923578652672046) (lf 12685090981) (lf 12685090981)) (node (lf 990909030104334484) (lf 1022420480512458788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153060609606910140) (lf 140749300826160) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102264984453258) (lf 837756396002066460) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228309023) (lf 927853679867445324) (lf 4228309023) (lf 4228309023)) (node (lf 8523472927) (lf 1044959920871243838) (lf 8523472927) (lf 8523472927)) (node (lf 3375405) (lf 1153024871048380472) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 7895981169550786134046) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9372081021903331885156) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 120957017636878) (lf 1941733) (lf 1941733))) (node (node (lf 112711552868493) (lf 94566926204972) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 927836087681400876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 1022421579084578838) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1859763) (lf 1153022669743390742) (lf 1859763) (lf 1859763))) (node (node (lf 14295441557) (lf 1144027563976278094) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 113255738097718) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 1022431475763118118) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3416479) (lf 120959567921222) (lf 3416479) (lf 3416479))) (node (node (lf 34636696838159) (lf 1135001672419213340) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551768223) (lf 9372081008709192351820) (lf 140200551768223) (lf 140200551768223)) (node (lf 130307766132933) (lf 124809335406672) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 990899682912272446) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 1026907583170396190) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1022421578413490188) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 990906276760911886) (lf 1958119) (lf 1958119))) (node (node (lf 113810124972175) (lf 95666572050478) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 1135001672419639340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1022431474957811738) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 120957017735194) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 8926265434) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 139646433181750) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 124809335144496) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 990888686185218086) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187406) (lf 126450682740764) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1597507) (lf 1035941170838765646) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 990869992742436876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 8560262142076933308496) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 116557158711324) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 8412670147600688250910) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 1022413881966198798) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709713) (lf 990883187419037716) (lf 15906709713) (lf 15906709713))) (node (node (lf 9731956877) (lf 125353251864630) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 837765194645454894) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623812) (lf 138001863934020) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056315) (lf 990906277566218266) (lf 2056315) (lf 2056315))) (node (node (lf 14564139161) (lf 139646903238752) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 963872580879171642) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620443) (lf 1130507972691607612) (lf 8523620443) (lf 8523620443)) (node (lf 3162395) (lf 7674692308155511570480) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 113256140750876) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1144030862041153620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908905) (lf 140748226920460) (lf 1908905) (lf 1908905)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 125351037239324) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1135032458745249882) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859755) (lf 990873291411587086) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 1026907585519583262) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 963864884029079596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364581849158054887438) (lf 1022425976996937748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 846764700942696470) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 954875280114745420) (lf 12013723795) (lf 12013723795)) (node (lf 103366442500260) (lf 1135002771931267118) (lf 103366442500260) (lf 103366442500260)) (node (lf 5973401623) (lf 124809335046180) (lf 5973401623) (lf 5973401623)) (node (lf 1153061709118619886) (lf 1044936279357980728) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 33537051025421) (lf 86867861291036) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 9371900864724097204300) (lf 8523341855) (lf 8523341855)) (node (lf 827491) (lf 1022435875822960708) (lf 827491) (lf 827491)) (node (lf 3359023) (lf 1153025970560024632) (lf 3359023) (lf 3359023)))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 9371720695450234617886) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1022395190134030348) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 990883187016384526) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 1135001673023848492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 9298113870836938735660) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1022431474689376278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566549) (lf 7969849206241004863510) (lf 8389566549) (lf 8389566549))) (node (node (lf 84022336846697872777953286) (lf 116557158809684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515689) (lf 116554675683382) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 140751985180760) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615255) (lf 963865983540641820) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196232862) (lf 963883575995449422) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1062975421309026468) (lf 124809335472216) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 990906279982137406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 8412553054010376405022) (lf 12550774955) (lf 12550774955)) (node (lf 927853687049044106) (lf 1022431474018287628) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 720660612706942996) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198828687) (lf 1135002772535476270) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 9371981911925203976236) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 138003474497562) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577798361) (lf 990883187821690906) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825410069) (lf 126452763508826) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 139646433230902) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 140754334122032) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326223) (lf 990895283255083046) (lf 3326223) (lf 3326223))) (node (node (lf 88521290481808) (lf 954865381221548060) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 9371981930616901648462) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 720658413146783756) (lf 57731273498665) (lf 57731273498665)) (lf 3457357))) (node (node (node (lf 1384593) (lf 6442680327) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 9371909846634584522782) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1022424877082640398) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906513073) (lf 990893083023835156) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805715085) (lf 139647037456438) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 927837187193028654) (lf 3691405347) (lf 3691405347)) (node (lf 119311307530437) (lf 138002669240400) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 792723705108496420) (lf 1007675) (lf 1007675))) (node (node (lf 50029859676187) (lf 1135032459483644004) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570745373) (lf 1026922976333479994) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510272543) (lf 1022435875286089788) (lf 6510272543) (lf 6510272543)) (node (lf 3490077) (lf 1153024870511509552) (lf 3490077) (lf 3490077))) (node (node (lf 11342749859) (lf 1144027563506122780) (lf 11342749859) (lf 11342749859)) (node (lf 8412670172895966150788) (lf 117654187360342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 892971) (lf 1153018271025725452) (lf 892971) (lf 892971)) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 1135032458745249820) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1144052852273938522) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 720660612304289806) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 783720902088310828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 837764094731173932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 1044959918052671508) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056439) (lf 120957017702422) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1144026464464650316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366442385556) (lf 9372080992216517935150) (lf 103366442385556) (lf 103366442385556)) (node (lf 119311441748119) (lf 1022413883576811558) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148555360443678910) (lf 972880884343177276) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1279055281468375052) (lf 783720896249823260) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 69823216705583) (lf 112156629221452) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 140754334285892) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 1153025970828460092) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 783713203023888414) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 124805308317708) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 1153018271159943182) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863553039) (lf 95666437537838) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403519221903) (lf 9371909854331165917228) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 140754333909014) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 747685509408800794) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879251) (lf 1144030862645379156) (lf 118207768879251) (lf 118207768879251)) (node (lf 32439015923739) (lf 117654187327542) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691792317210438565960) (lf 1022420481317765168) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 102258474139676) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358193) (lf 9298122896727891165262) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798886) (lf 140754334449752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 990900782826569796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598057) (lf 3539327) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 918821191845249054) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 1044959917515800588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 828750302298963988) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842271574581174406) (lf 112159112134710) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288702993) (lf 963865983540707374) (lf 3288702993) (lf 3288702993)) (node (lf 14430134467) (lf 124805711134758) (lf 14430134467) (lf 14430134467)) (node (lf 17248886969) (lf 990893083426488346) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805780631) (lf 139646433181701) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 7896134307331279798330) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553297895628) (lf 1022424879901212728) (lf 138553297895628) (lf 138553297895628)) (node (lf 3277077) (lf 7969849215037097885734) (lf 3277077) (lf 3277077))) (node (node (lf 10805772432) (lf 1026922976333217820) (lf 10805772432) (lf 10805772432)) (node (lf 14161633475) (lf 116554675732564) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 747685508469276684) (lf 15638257893) (lf 15638257893)) (lf 3244369))) (node (node (node (lf 1646761) (lf 138547391594524) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 1134993975838195742) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 124809334865934) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248690353) (lf 7674701299961603538964) (lf 17248690353) (lf 17248690353))) (node (node (lf 14027071633) (lf 102263507599418) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 954858784957300782) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 16846127264) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 855775199403425830) (lf 2072701) (lf 2072701))) (node (node (lf 85231410240267290920763402) (lf 1135033558861054054) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16980091053) (lf 1026922976333529146) (lf 16980091053) (lf 16980091053)) (node (lf 6107619407) (lf 1130531062436134972) (lf 6107619407) (lf 6107619407)) (node (lf 3260709) (lf 1153025970023153712) (lf 3260709) (lf 3260709))) (node (node (lf 15369314469) (lf 1144030862041055260) (lf 15369314469) (lf 15369314469)) (node (lf 98530627489893313900199942) (lf 1144031961552732246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 614443) (lf 1153024868095590412) (lf 614443) (lf 614443)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 1135024762163740700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 9371972927815693402198) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 990899679556829196) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 783713205506916382) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 1144001175227203614) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 137999447916564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153052362061512880) (lf 990906277163565076) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1812111379) (lf 1026922978682372154) (lf 1812111379) (lf 1812111379)) (node (lf 12685041829) (lf 9298122879135705120814) (lf 12685041829) (lf 12685041829)) (node (lf 990910679573217476) (lf 1022408385884373028) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020088513050675347516) (lf 972874287273410608) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86871821664394) (lf 1144052852877934716) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341791) (lf 9371981919621785370682) (lf 4228341791) (lf 4228341791)) (node (lf 8523571231) (lf 1130517868430622782) (lf 8523571231) (lf 8523571231)) (node (lf 3260711) (lf 140752253747248) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 6862963501421172195358) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1144040757645852768) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 855771899660582926) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 927836090164428844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 7600977387255553949740) (lf 34637904994319) (lf 34637904994319)) (node (lf 936862535504150670) (lf 1022408384944848918) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056403) (lf 6936768487716607623190) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046451145187332) (lf 1026933973664432206) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638307581975) (lf 1144016568389681206) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1130507971215212582) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 120959031050302) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 963864884028997660) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911243935) (lf 1135019264605683788) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 140752723689542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 140752253845564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 963857187447685150) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 792710508485935116) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 990896381156114446) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723245044590043142) (lf 954858787440328750) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 1144008871808548908) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 1130507970409906202) (lf 14027432081) (lf 14027432081)) (node (lf 2023655) (lf 891800697484918810) (lf 2023655) (lf 2023655))) (node (node (lf 963853893275631750) (lf 1135024762768031830) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 125351037190198) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691792317210304249880) (lf 1022425978875985968) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 990899681167441956) (lf 3260685) (lf 3260685))) (node (node (lf 105014031999119) (lf 6040240156) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926021685304) (lf 1135020364117262414) (lf 175926021685304) (lf 175926021685304)) (node (lf 135805324288167) (lf 140753059471464) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260741) (lf 990906280519008326) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 8925921308) (lf 1384583) (lf 1384583)) (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 1022401787338113038) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936113) (lf 972865490375082004) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473613) (lf 8926216246) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 1144009971319881774) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 124807321747518) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753998905528) (lf 990896381961420826) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14563877013) (lf 125353386082400) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 954865382027067450) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895628) (lf 140752723574840) (lf 138553297895628) (lf 138553297895628)) (node (lf 3277079) (lf 7010609521500759752752) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 954876376337989660) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 1026937269984690260) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908965) (lf 936836692819181580) (lf 1908965) (lf 1908965)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 127004935774371) (lf 126450683035676) (lf 127004935774371) (lf 127004935774371)) (node (lf 7896134315035445444742) (lf 138546787385434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958091) (lf 990910674673270796) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 86870344810526) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 783720899605282860) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7010456384819777716246) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1135009369739460666) (lf 12013707411) (lf 12013707411)) (node (lf 12685090965) (lf 1135002771931217966) (lf 12685090965) (lf 12685090965)) (node (lf 990910679573102740) (lf 1022421580024102948) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2089087) (lf 936849888300892216) (lf 2089087) (lf 2089087))) (node (node (lf 837756402512576650) (lf 927828389891653660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341879) (lf 9371873843126332932172) (lf 8523341879) (lf 8523341879)) (node (lf 12913288357932064948254) (lf 140752723623998) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3391789) (lf 7674701319752812838968) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 774706003366477854) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9372081023002843512934) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 1044923084010487822) (lf 2072813) (lf 2072813))) (node (node (lf 774698310208405636) (lf 94566926254124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 9371873825534146887724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 1130507970141470742) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1728691) (lf 990895282181341206) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 1144027564110495822) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825655849) (lf 113256140750902) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1130517866820010022) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 120960239009872) (lf 3514795) (lf 3514795))) (node (node (lf 2080563215) (lf 1144008871808172060) (lf 2080563215) (lf 2080563215)) (node (lf 105015844126878) (lf 954876376740692046) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 1044959922079203408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 1153029269497610302) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 1144001175226859550) (lf 3959775267) (lf 3959775267)) (node (lf 13758980235) (lf 1130507969470382092) (lf 13758980235) (lf 13758980235)) (node (lf 2089199) (lf 140752253468686) (lf 2089199) (lf 2089199))) (node (node (lf 113811198713999) (lf 95666437881902) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 1144008871808598060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 1130517866014703642) (lf 6107603027) (lf 6107603027)) (node (lf 17249001705) (lf 1044923084815794202) (lf 17249001705) (lf 17249001705))) (node (node (lf 1677910037) (lf 9060483162) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 125351037239350) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384921) (lf 138003474677808) (lf 14564384921) (lf 14564384921)) (node (lf 3244303) (lf 1153018272770555942) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802154638) (lf 138546787041308) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 1135020364117311566) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 720657313635139596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 140752254009424) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384581) (lf 8926216220) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 9371900839435329765406) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 1022418280012775438) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709681) (lf 6936768486617095995412) (lf 15906709681) (lf 15906709681))) (node (node (lf 10805715087) (lf 126452763508790) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 9371783754641110941742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 124807858618438) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1024123) (lf 990910675612794906) (lf 1024123) (lf 1024123))) (node (node (lf 7969822190145161576596) (lf 139647037456480) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 963872581281824826) (lf 4094009373) (lf 4094009373)) (node (lf 6510305311) (lf 1022424880169648188) (lf 6510305311) (lf 6510305311)) (node (lf 3244315) (lf 7969840213335401267248) (lf 3244315) (lf 3244315))) (node (node (lf 10773096719422698307588) (lf 1026933971449659420) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7822338331541218279556) (lf 9371972926716181774420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 990883186882166796) (lf 909421) (lf 909421)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 126450683084828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489704943750) (lf 1144039658134208602) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 720658413281001486) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 1035914784774340638) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 94564040228908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 1022431474555158548) (lf 114912858300615) (lf 114912858300615)) (node (lf 811059) (lf 855771900197453846) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1026932874152804428) (lf 14161207443) (lf 14161207443)) (node (lf 103366442500244) (lf 1144009971320225838) (lf 103366442500244) (lf 103366442500244)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 140749837697080) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537050976269) (lf 1026907583170199580) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148527) (lf 963882476483821644) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 124809335308356) (lf 843875) (lf 843875)) (node (lf 3408175) (lf 990899682509619256) (lf 3408175) (lf 3408175)))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 783713200205316126) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1022398488668962828) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 1153012773601722382) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 1135001673158066220) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 9371900847131911159852) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 1130517865746268182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564565) (lf 990896381692985366) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517438318590189256710) (lf 116557293027412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515673) (lf 1135023662652096566) (lf 1515673) (lf 1515673)) (node (lf 53332287348821) (lf 140752723427366) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 127558114082920) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615247) (lf 95663551791132) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650795946142) (lf 963883576398102606) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892455) (lf 138003475005528) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 990910678028714046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 9297996769550045495326) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 990876590349172756) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365801) (lf 9372080991117006307372) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 1044959918455324698) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 6936768489915630878746) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972893717) (lf 126452897726554) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 1144039658134208566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 1022420481854636088) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 1153024869840420902) (lf 3178773) (lf 3178773))) (node (node (lf 10805821592) (lf 963872580610506780) (lf 10805821592) (lf 10805821592)) (node (lf 14161584323) (lf 9372081009808703979598) (lf 14161584323) (lf 14161584323)) (node (lf 1621353597059530792) (lf 990874390789013516) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490125))) (node (node (node (lf 1646737) (lf 9060483100) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 86867861782558) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629957) (lf 1022425976594284558) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248886993) (lf 7010609506107596963860) (lf 17248886993) (lf 17248886993))) (node (node (lf 11879456909) (lf 918836587491065914) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 8486430111093989425198) (lf 1532083) (lf 1532083)) (node (lf 119311307530389) (lf 124809066578008) (lf 119311307530389) (lf 119311307530389)) (node (lf 2072827) (lf 120957286219812) (lf 2072827) (lf 2072827))) (node (node (lf 32437539397651) (lf 1144039658604183652) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685107373) (lf 1035930175722438714) (lf 12685107373) (lf 12685107373)) (node (lf 8523620431) (lf 124809335242812) (lf 8523620431) (lf 8523620431)) (node (lf 3178789) (lf 7674701315354766327856) (lf 3178789) (lf 3178789))) (node (node (lf 11611185315) (lf 963886874261880860) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167501956) (lf 1026938369496268886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909411) (lf 990893082486964236) (lf 909411) (lf 909411)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1144039658134208540) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1035953265466703968) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 7010456380421731205134) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 94566925910060) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 837764095133827116) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 140752723279892) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 1044923084547358742) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1144026464598868044) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 963872580610506806) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 1022418281623388198) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249067261) (lf 120958896832572) (lf 17249067261) (lf 17249067261))) (node (node (lf 1302559) (lf 94561624227868) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 1035940071327088716) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859779) (lf 1022431477910601798) (lf 1859779) (lf 1859779)) (node (lf 3244337) (lf 1153029269363392572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 9371729702649489375262) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1022407284762116108) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 990895281644470286) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 95666571755566) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 94564443177004) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858316945) (lf 124805308432410) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 792721505682587674) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 117656670388310) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 1035945568885194806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103971162662587912732344344) (lf 1130506872374657072) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326217) (lf 1153018272636338212) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 112155286749212) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 9371909873022863589454) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 127558584336488) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 7969930296323065118788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 86870344319004) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9371864810638310735902) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 140752723214348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936169) (lf 846764700808478740) (lf 17248936169) (lf 17248936169))) (node (node (lf 1187857) (lf 113258623778870) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 95663551856686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 124806382223408) (lf 14430134419) (lf 14430134419)) (node (lf 17248755897) (lf 7010609509406131847194) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416393367) (lf 139646903238746) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 927843783860142138) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832795852) (lf 1022431476971077688) (lf 14832795852) (lf 14832795852)) (node (lf 3326229) (lf 990896382766727206) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 1135009369000722460) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 1026937269984641108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908967) (lf 792721504743063564) (lf 1908967) (lf 1908967)) (lf 3342673))) (node (node (node (lf 7379454317793767374980) (lf 139646903238684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 1144001175227154462) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 138003474399246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362330144976) (lf 7969849205141493235732) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14027202705) (lf 102263641817146) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 9298113871936450363438) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 127558583844968) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711436586065756268) (lf 120957420437542) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 85232590831888008332066826) (lf 1135033558995271782) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198956) (lf 1035930175722487866) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523571287) (lf 140752723607612) (lf 8523571287) (lf 8523571287)) (node (lf 3326245) (lf 1153029268558086192) (lf 3326245) (lf 3326245))) (node (node (lf 15369347237) (lf 117653784674332) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 1026938369496318038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133264657432618) (lf 990896381021896716) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1144031961552699420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 9372081014206750490710) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 1153029266142167052) (lf 1941675) (lf 1941675))) (node (node (lf 2885902347) (lf 86870344515614) (lf 2885902347) (lf 2885902347)) (node (lf 130304007577741) (lf 9371972897029367824414) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153051262549885104) (lf 990910675210141716) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1812127763) (lf 1035930177802911802) (lf 1812127763) (lf 1812127763)) (node (lf 12685041813) (lf 9371909855430677545006) (lf 12685041813) (lf 12685041813)) (node (lf 990910679573217428) (lf 1022413883442593828) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141304224522429) (lf 120958091526192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 102265185853586) (lf 774706000279355420) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 8523538511) (lf 124809335259198) (lf 8523538511) (lf 8523538511)) (node (lf 3309863) (lf 1153049059767681072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 7600833264370896437278) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1144052852273938528) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 891800696679612430) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 954857687928700972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 918828888023990316) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781587041621250719886) (lf 1022413882503069718) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056371) (lf 1153018271696814102) (lf 2056371) (lf 2056371))) (node (node (lf 10268876947) (lf 1026933973798649934) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 112156629106742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068102) (lf 1022424878693253158) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195139) (lf 140750240350270) (lf 3195139) (lf 3195139))) (node (node (lf 2080595983) (lf 94564040146972) (lf 2080595983) (lf 2080595983)) (node (lf 140200551866543) (lf 1144026463994642508) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 140754334302278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 1153049060572987452) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3441021) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 86867458834462) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 963865986829303854) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 1026915279752134700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 1022424877887946778) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023639) (lf 936836693758705690) (lf 2023639) (lf 2023639))) (node (node (lf 963857191877664902) (lf 1144031962022789206) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559979) (lf 126450683035702) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441764553) (lf 1022431476434206768) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326221) (lf 140752253648932) (lf 3326221) (lf 3326221))) (node (node (lf 720663361889681550) (lf 6442893340) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926021685296) (lf 1144027563506221134) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108608413863) (lf 140754334580840) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 102263507337244) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 954849988461625374) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 124805308334094) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 120957017686036) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 9060433974) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 7600896323561772761134) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610181) (lf 138001461280830) (lf 64327403610181) (lf 64327403610181)) (node (lf 135255501242552) (lf 990899680496353306) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12416458905) (lf 138547391594592) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 9298113878533520130106) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305367) (lf 140754334187576) (lf 6510305367) (lf 6510305367)) (node (lf 3293463) (lf 7231970450385677025328) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 963883575726948380) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1035944469373648980) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241481) (lf 972865489838211084) (lf 15638241481) (lf 15638241481)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 138546787336220) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 139646433230938) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 140752253452300) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 86870479028254) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 9371729710346070769708) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 1130507970007253012) (lf 5436465167) (lf 5436465167)) (node (lf 974947) (lf 990876590483390486) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1144016568860000314) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 1144009971320176686) (lf 12416491669) (lf 12416491669)) (node (lf 1761367) (lf 1022424878559035428) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 972878685319921720) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 963857187447488540) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 954875277229064268) (lf 4228243487) (lf 4228243487)) (node (lf 6510288977) (lf 1022425980218163268) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 7969849224932702535736) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 774706003769131038) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 124805710831654) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 140748226936846) (lf 1941709) (lf 1941709))) (node (node (lf 918813498284261508) (lf 1026915281966759980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 954857685043019820) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1022424877619511318) (lf 1712209) (lf 1712209)) (node (lf 1126035161941164210) (lf 1153024868766679062) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1237015) (lf 116557158760532) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 1144027563506122806) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270018969750) (lf 1022435873809694758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3547567) (lf 140751448309840) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 837765192095219740) (lf 4228112407) (lf 4228112407)) (node (lf 139650796044462) (lf 954876377143345230) (lf 139650796044462) (lf 139650796044462)) (node (lf 1062977070778040516) (lf 140752723771472) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473723) (lf 990900782423916606) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139271) (lf 3359103) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 837756398149779486) (lf 11745468587) (lf 11745468587)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 720658413683654676) (lf 1958095) (lf 1958095))) (node (node (lf 96217938911371) (lf 1026916381478387758) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 9298185928430976794668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1022435873004388378) (lf 6107619411) (lf 6107619411)) (node (lf 17249001689) (lf 140748227035162) (lf 17249001689) (lf 17249001689))) (node (node (lf 3825410071) (lf 125353251864666) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276715) (lf 126450683084854) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 1044959919931719728) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 990893084231794726) (lf 3260687) (lf 3260687))) (node (node (lf 855771350710796430) (lf 139646432886812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5570617411) (lf 1144027563506270286) (lf 5570617411) (lf 5570617411)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 140752254074968) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 9060433948) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 963857187716382750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1022421578547707918) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 990888684977258516) (lf 17248919761) (lf 17248919761))) (node (node (lf 11879456911) (lf 138547391594550) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 9371864819434403758126) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 138001998151750) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 1044956070164627482) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 1035953267547095140) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 9371909862027747311674) (lf 8389107757) (lf 8389107757)) (node (lf 6510272591) (lf 1022425979681292348) (lf 6510272591) (lf 6510272591)) (node (lf 3277083) (lf 990895283926171696) (lf 3277083) (lf 3277083))) (node (node (lf 10773348921001831055364) (lf 1035941170838618140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 9371981933915436531796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 6936768482219049484300) (lf 893027) (lf 893027)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487942) (lf 138546787385372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1135033558256894042) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 7010438366023221690382) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 1144001175697211422) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 94564442882092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300559) (lf 124809334915092) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 891800697216483350) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1035940073407561804) (lf 12013756563) (lf 12013756563)) (node (lf 101167016476820) (lf 9371972905825460846638) (lf 101167016476820) (lf 101167016476820)) (node (lf 5839052823) (lf 140752723410980) (lf 5839052823) (lf 5839052823)) (node (lf 1153061709118619838) (lf 855787294031331388) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1279055281468424212) (lf 1035914782559158300) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 34638576148511) (lf 963882476886474828) (lf 34638576148511) (lf 34638576148511)) (node (lf 811043) (lf 1044959921273897028) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 140752253812792) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 6862972508620426952734) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1022399588180606988) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 6936768483318561112078) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1144008872278605868) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 963864884297777196) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396644407632502259728) (lf 1022435872735952918) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 1153025968278323222) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1026937272199315540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1144030862041055286) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 140754334040102) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 17181671584) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282395) (lf 95663954444316) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019321196232862) (lf 8412679181188222074958) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 1044959922616074328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 140752253861950) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335897) (lf 3473791) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 9371783745845017919518) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 124809334849548) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 747685509006147604) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600770206283894702214) (lf 1144009971924451374) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 837765192095285294) (lf 3288719405) (lf 3288719405)) (node (lf 14295916739) (lf 124805576917028) (lf 14295916739) (lf 14295916739)) (node (lf 16577667257) (lf 990888685379911706) (lf 16577667257) (lf 16577667257))) (node (node (lf 5973155865) (lf 138547391594586) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 1144052852273938486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 1022421581366280248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195157) (lf 7231979452087373643814) (lf 3195157) (lf 3195157))) (node (node (lf 10805821584) (lf 102260621656092) (lf 10805821584) (lf 10805821584)) (node (lf 13624729795) (lf 963886874530332756) (lf 13624729795) (lf 13624729795)) (node (lf 1621353596925313064) (lf 720660612170072076) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3457359))) (node (node (node (lf 1384601) (lf 125353251864604) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 1026907583170691102) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248886961) (lf 990895282047123476) (lf 17248886961) (lf 17248886961))) (node (node (lf 14026940557) (lf 927843786745823290) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9371873826633658515502) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 138003206111320) (lf 121510330785989) (lf 121510330785989)) (node (lf 2089211) (lf 140748495519780) (lf 2089211) (lf 2089211))) (node (node (lf 50031738724379) (lf 1144039658134208519) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 1135009369000984634) (lf 16980091067) (lf 16980091067)) (node (lf 6510207007) (lf 138003474776124) (lf 6510207007) (lf 6510207007)) (node (lf 3195173) (lf 7969849220534656024624) (lf 3195173) (lf 3195173))) (node (node (lf 15369281699) (lf 116554273030172) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1035945568885227606) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 7010609501709550452748) (lf 909355) (lf 909355)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1135033558256893980) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1135032458745249888) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 990876589946519566) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143965709) (lf 837764097616855084) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 8412553061706957799468) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 1022401787874983958) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023635) (lf 140748227002390) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 963883579015348302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638441930791) (lf 102260621656118) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 1022420480646676518) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067261) (lf 140750106132540) (lf 17249067261) (lf 17249067261))) (node (node (lf 17044242358287) (lf 837764092583575580) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672815) (lf 1135019264605634636) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 1022435875957178438) (lf 1859747) (lf 1859747)) (node (lf 3309873) (lf 1153030368875036732) (lf 3309873) (lf 3309873)))) (node (node (node (lf 122887) (lf 3219847) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 837756396002263070) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1022408384273760268) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 1153024868229808142) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 837765197128482862) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 1026915279752085548) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 137999447965722) (lf 14027448521) (lf 14027448521)) (node (lf 7986798647) (lf 846764701211131930) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 117656670437462) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 1135024762163740726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438565912) (lf 1022421580829409328) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178765) (lf 1153024869706203172) (lf 3178765) (lf 3178765))) (node (node (lf 87421577519247) (lf 113254932594716) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107697) (lf 113256140849230) (lf 4094107697) (lf 4094107697)) (node (lf 131407277777095) (lf 138004280344680) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 8560226106682844512324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1106053) (lf 94566925828124) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 7896134291938117009438) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 140754333827084) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927441) (lf 855771900063236116) (lf 16040927441) (lf 16040927441))) (node (node (lf 1140973581) (lf 113258757996598) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 95663954509870) (lf 97318524526761) (lf 97318524526761)) (node (lf 963886882651390098) (lf 124806919094328) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 15638143161) (lf 990895282449776666) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563877015) (lf 139646433181703) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 927843784262795322) (lf 1548349) (lf 1548349)) (node (lf 16913244372) (lf 1130517868027969592) (lf 16913244372) (lf 16913244372)) (node (lf 3162391) (lf 1153025969352065062) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 1144016568389681180) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1035944469373599828) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 846764700271607820) (lf 15638257865) (lf 15638257865)) (lf 3342675))) (node (node (node (lf 1138699) (lf 139647037456412) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 1026907583170740254) (lf 103915728511141) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 140752723230734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362330144944) (lf 990896381558767636) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7674638256168252850316) (lf 102263507648570) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685090995) (lf 9371900848231422787630) (lf 12685090995) (lf 12685090995)) (node (lf 121510599237781) (lf 138004279853160) (lf 121510599237781) (lf 121510599237781)) (node (lf 14020088513050675347516) (lf 828759099197292592) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102815008776339) (lf 1144040758115811430) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 1135009369001033786) (lf 1564735) (lf 1564735)) (node (lf 6107619359) (lf 140754334220348) (lf 6107619359) (lf 6107619359)) (node (lf 3162407) (lf 1153030368069730352) (lf 3162407) (lf 3162407))) (node (node (lf 8412490009117514285188) (lf 117654187327516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1035945568885276758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 1153025967607234572) (lf 1958125) (lf 1958125)) (lf 3539291))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 6443188252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 125351037239386) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958115) (lf 990900779068473356) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 837756401169678366) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9372080983420424912926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1022408384810631188) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 140752253517844) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 1035930177937129530) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 95663954804782) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 1022418281489170468) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153060609606910172) (lf 1044931881311469616) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 102265185853578) (lf 783713199668314140) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228309039) (lf 927853679464792140) (lf 4228309039) (lf 4228309039)) (node (lf 8523538463) (lf 138003474792510) (lf 8523538463) (lf 8523538463)) (node (lf 3326247) (lf 990895284463042616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 7822194193255813709854) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 9371981942711529554020) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 936836692953399310) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 963864887183458348) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 918828888426643500) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656526) (lf 1022420479572934678) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1859795) (lf 990893083158052886) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1135020364721520718) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1144026463994478646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972895731106496662) (lf 1022425978204897318) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326211) (lf 120959433703492) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 94564442800156) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 9371981929517390020684) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 7969876249829001691198) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 86867861487646) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 1022420478901846028) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 990900779202691086) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938927759) (lf 95666437832750) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651750) (lf 1035922479141093420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 972865490777735194) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 1144031962157006934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559963) (lf 138546787336246) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384981) (lf 1022435874480783408) (lf 14564384981) (lf 14564384981)) (node (lf 3162383) (lf 6936768496512700645414) (lf 3162383) (lf 3162383))) (node (node (lf 855771900802187414) (lf 125351036895260) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175925887434800) (lf 1026933971449806926) (lf 175925887434800) (lf 175925887434800)) (node (lf 131407143297191) (lf 720654015100207116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 140752253927494) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 113258757996572) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 954849988864278558) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1022408384407977998) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248919785) (lf 140748226986004) (lf 17248919785) (lf 17248919785))) (node (node (lf 5436219409) (lf 8926265398) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 837765194242801710) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 124807724400708) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753059381432) (lf 990900780007997466) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 14563942553) (lf 138547525812320) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 9371900854828492554298) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305359) (lf 1022421581634715708) (lf 6510305359) (lf 6510305359)) (node (lf 3326231) (lf 7305757426680649449520) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 113255738097692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1135023662652194900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908937) (lf 120957017620492) (lf 1908937) (lf 1908937)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 783718705347707014) (lf 139646433181724) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466154191170060422) (lf 1035953265466703962) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 720657313769357326) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 86870479077406) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 927836086473244716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302181903) (lf 1022424877485293588) (lf 5302181903) (lf 5302181903)) (node (lf 974931) (lf 747685509140365334) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1144016568994218042) (lf 10403111059) (lf 10403111059)) (node (lf 12684927125) (lf 1035923578652721198) (lf 12684927125) (lf 12684927125)) (node (lf 5973401671) (lf 1022435873675477028) (lf 5973401671) (lf 5973401671)) (node (lf 141304358953151) (lf 120958628397112) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 33537051025429) (lf 86867458637852) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 954875277631717452) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 1022431477776384068) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522861) (lf 990896383974686776) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 9297933719155262193694) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 124807187226684) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 6936723447322287325198) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 1035922481221517356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 954857685445673004) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 1022425977131155478) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566565) (lf 7674701301061115166742) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 116557292978260) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423445192728) (lf 116554273030198) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1108003719927611542) (lf 124809335062566) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3383707) (lf 120960775880792) (lf 3383707) (lf 3383707))) (node (node (lf 4228112399) (lf 927837185984806940) (lf 4228112399) (lf 4228112399)) (node (lf 139650796044446) (lf 9371900865823608832078) (lf 139650796044446) (lf 139650796044446)) (node (lf 1062977070778040484) (lf 140754334384208) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3506491) (lf 7969930293024530235454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 837756398552432670) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1022425976460066828) (lf 13893197963) (lf 13893197963)) (node (lf 1958063) (lf 990874391325884436) (lf 1958063) (lf 1958063))) (node (node (lf 113810124955787) (lf 1035923580733145134) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959233624260750) (lf 9371972904725949218860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 124809334964250) (lf 5839151171) (lf 5839151171)) (node (lf 17249001657) (lf 990882088310046746) (lf 17249001657) (lf 17249001657))) (node (node (lf 5972893719) (lf 125353386082394) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 138546787385398) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 140752723509296) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 1153022670817132582) (lf 3293455) (lf 3293455))) (node (node (lf 88521290481808) (lf 927843783054671900) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 9371972923417646891086) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (lf 3342663))) (node (node (node (lf 1253521) (lf 8926265372) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 963857188119035934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 1130507969604599822) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248919729) (lf 1153018271562596372) (lf 17248919729) (lf 17248919729))) (node (node (lf 14026940559) (lf 139646903238710) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 927837186790375470) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237843) (lf 124808529707088) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007707) (lf 140752253567002) (lf 1007707) (lf 1007707))) (node (node (lf 32437673631771) (lf 1135032459349426276) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 102261024571450) (lf 8389107741) (lf 8389107741)) (node (lf 8523620439) (lf 1130512370738184252) (lf 8523620439) (lf 8523620439)) (node (lf 3375389) (lf 8560136023695180660784) (lf 3375389) (lf 3375389))) (node (node (lf 10773348923201055662084) (lf 1135020364117164060) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8412670170696942895236) (lf 9372081013107238862932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893003) (lf 990888684440387596) (lf 893003) (lf 893003)) (lf 3293529)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 139646433230876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1144040757645852762) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 990874390923231246) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 1144001175831429150) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 1144008871808253996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 138003474448404) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395718072385586) (lf 972865490509299734) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1135019265209892940) (lf 14161240211) (lf 14161240211)) (node (lf 103366039732372) (lf 9298194936729743179822) (lf 103366039732372) (lf 103366039732372)) (node (lf 119311441748167) (lf 140754334023716) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118554302) (lf 936852087324147772) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1279055281468424204) (lf 1144001175226662940) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 69823216705591) (lf 9371909871923351961676) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 140752723673156) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 990896384243122236) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 783713202621235230) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022401787203895308) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 990888684574605326) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789811215) (lf 1144008872412823596) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 963864884700430380) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 124809334931478) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800663) (lf 140752253534230) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 1144030862511161428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399003) (lf 117653784674358) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 1022418282294476848) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 7010510435711887654948) (lf 3260681) (lf 3260681))) (node (node (lf 88521357582479) (lf 1144009971319816220) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358201) (lf 8486466157483194499150) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798918) (lf 140752723837016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 1153049060707205182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598041) (lf 3506559) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 918821191442595870) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386436) (lf 138003474382860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 792721505279934484) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600842263877932630150) (lf 102263507337270) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719401) (lf 927837185984872494) (lf 3288719401) (lf 3288719401)) (node (lf 14295916691) (lf 137999716450340) (lf 14295916691) (lf 14295916691)) (node (lf 17248887001) (lf 1153018271965249562) (lf 17248887001) (lf 17248887001))) (node (node (lf 10268893333) (lf 138547525812314) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 918836585008037946) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053717709) (lf 1130507972423172152) (lf 139103053717709) (lf 139103053717709)) (node (lf 3227925) (lf 7674701309857208188966) (lf 3227925) (lf 3227925))) (node (node (lf 88521290481808) (lf 102261024309276) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 963886874932985940) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 990876589812301836) (lf 15638257893) (lf 15638257893)) (lf 3178833))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 103915460059301) (lf 1035914782559649822) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 1130517865209397262) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638077617) (lf 1153024868632461332) (lf 15638077617) (lf 15638077617))) (node (node (lf 11879587985) (lf 954865384510095418) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 954858784554647598) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 15235514528) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056379) (lf 792724804620124198) (lf 2056379) (lf 2056379))) (node (node (lf 50031738740763) (lf 1144039658738401380) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021037) (lf 1144016568389943354) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523620383) (lf 1044959920737026108) (lf 8523620383) (lf 8523620383)) (node (lf 3227941) (lf 990896383437815856) (lf 3227941) (lf 3227941))) (node (node (lf 11611218085) (lf 116554675683356) (lf 11611218085) (lf 11611218085)) (node (lf 56630687948871) (lf 1135024762163773526) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 990895281510252556) (lf 811051) (lf 811051)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1144040757645852700) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1144039658134208608) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 747685508603494414) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 837764097751072812) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 9297996777246626889772) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 124805308399638) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 990883187553255446) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 113258623877198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638441930775) (lf 102261024309302) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1130506871703568422) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105599) (lf 936853186835775550) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 927836086473162780) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216672799) (lf 1144026463994593356) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 124809335324742) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1153035866433257532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 918821190502891550) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 792710506875322380) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 7674701296663068655630) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370651179753903570950) (lf 918829990421299246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 1035922479141044268) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 1022408385213284378) (lf 14027448465) (lf 14027448465)) (node (lf 7986667575) (lf 855771900465889306) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 117656804655190) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 1144031961552699446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691760790363645214744) (lf 1130507971886301232) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 990896382632509476) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031895) (lf 116553870131228) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969646010416) (lf 1026933971449757774) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407277777063) (lf 17181728988) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 8560262135479863541828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 927828390697353246) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1022398488803180558) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040927409) (lf 882793497827508244) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288473615) (lf 116557158711350) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 1026916379263418414) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 124807187529788) (lf 1744981) (lf 1744981)) (node (lf 140753999036632) (lf 1153024869035114522) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10805780629) (lf 139647037456474) (lf 10805780629) (lf 10805780629)) (node (lf 4094124077) (lf 9371873833230728282170) (lf 4094124077) (lf 4094124077)) (node (lf 16913244364) (lf 124809335210040) (lf 16913244364) (lf 16913244364)) (node (lf 3211543) (lf 6936804530807277813808) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 112156629106716) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1135023662652145748) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257865) (lf 855771899526365196) (lf 15638257865) (lf 15638257865)) (lf 3375445))) (node (node (node (lf 1006739467) (lf 774706006252159006) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 1035914782559698974) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 140754333843470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469257216176) (lf 990899680093700116) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1204243) (lf 102263641866298) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 963865983809404974) (lf 12416606373) (lf 12416606373)) (node (lf 119311307415701) (lf 17181728928) (lf 119311307415701) (lf 119311307415701)) (node (lf 1711436586065756220) (lf 846773497706807344) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 102815008776331) (lf 1144040758250029158) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341815) (lf 1144016568389992506) (lf 4228341815) (lf 4228341815)) (node (lf 8523571279) (lf 1022424880303865918) (lf 8523571279) (lf 8523571279)) (node (lf 3211559) (lf 1153035865627951152) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 1026938369496236060) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1135024762163822678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941731) (lf 7305793435686459179020) (lf 1941731) (lf 1941731)) (lf 3162463))))))
set_option maxRecDepth 524288 in
private def p34302 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f342bc8c009a3f15ec2bf8bb297e71bd45f98c0d17ff2ef42c28bf097e71bd45c08bb197f215b45e24b818ade15cc5d84b218dea401a566c15d027d241e6128907181525ee20784aa929b20e43cf4831907220c434b47eb906e1faa3a3c83b0e8d24961c2838b1641242e84587ac8e7f20f439f49078af62ffa481c167116703dc03d46e9913e2a7435086990c1219f433d86e117e608f407d86e9120601ec807804b0b9622cc4bd46e98dd2240e01c803b1b8a345c2d08d988dd303ec34c86e1047a0b445f9807b201e182435086990b96012c357861d0dc20ca437a86e90dee22cc483897f06c60e141e088050df922ce6e28d350b6a369244fca9d0d421a64304894d214e240c2f1867d0cf616b437085af047a03ec01d807b201e22cc37b8d7d06da0d8c0fd889e9167182435086990b96012c37b897b121624941af81fb116524966bc8d1f0b6a35ba481ca9d0c122494481823d0bd219f254ec6990c12179c33d897188721b7a481d0a7129a185430486f7153a1a044818b8112de25c403d80f5052a2b32481c6f71afa0d8c48189011a0242ce07c807a953b429c4a686f7216635f41b68363153a240c48090b4a167429c4a686f7170225bc4b8807b05d22b36566835f1af92496853894d0d321b842f485e71afa35941de8d011aa219dc49250a78d320ccc4a786e297e71a6436f81690dc1253634c90bf0dc625344a7c1671a01253634c90bf0dc2179c2f490a70dea340449280f9215e25342b4894e924b184c30486811b5e42cc07b807b201201146d284a518fe122c49249638e7e20f43af49618ad22fca4a7d0c912c125364a7894d00f525864b0896300f5432e3ba8732a1931bd425f8bc7183e15fc60350bf8c1242fc3408d01218f0594862c0f903b1430e80d8504a183150c39bc05b0e6e1fb285bd0b70e6942fe68090bd81ee42ee0b281d8a1731fac85bc8370fb142d6174807aa16736bc309803b006a11fc6cc8c5d08aa244a858c045059d1dde41b8776a15f25cc4bb807aa15b03bc03d50ab82d201ea0c3c5470ab906160c3801f030942a6141837aa14f1a8434c85e30dc20c242d750a585c2428e32782caa143088c0f5509f87ae0f3c281509d86de3c6a84dc62506da1c0284cc2fb05f2410a823c6f50cae411a84bc7b10f761ff284ac0f703ad424e2998fcca12305a411e908f81f601ea1a0c6f102ea0d02846c7bb0f61422e4158816a0571bc41cb902a872b1bc417783950675422620485c8a10f21343d390858dda1c34348833aa1073fa441f4ff78de20dfc8154fd38de20e0c0bb8fd3067a17e47fb4fd387063f4a401c843100516ee2c985baa1030b441e2507f87ee16da83ec09f07be116a83dc84f0f6941e625c84a4a0ef0db416a83c48ed320ec3b450758e6e016a3d2c8010f4941ce316867aa0e3193c3404823904617ea837c64b0e2141b636387108e531ca4420506b8d5e3fe2834c2570c31419e06884a6a0cb213c3f9506380e601dc0e847178c961c5a830c6eb0c4a0db416a870120bf0f14402c84110861eda395c72b100941760878182a0b7043c0a3505989aa135c01550578dee0e9c38c452d847e0baa293c52d0d3a149a82ac6450dda1ae41ce870ca0a7193430c5051889e1134015504f8dda1bec826c79720971bb435a863d0e1941262cc865108121b242e65047874a1c4a40fc5990b3a0842397c72f103e17ea410c5fb055220844218792a08b17ec41f884f103d1fee39587fa8feb210c3fa5043889611240155041804e060a81fc09707b2045c0154815902a214a81ec59b0b3a00aa81dc8470fa320ac3e8503982fa05fc01550378c76404281ac6ed0e1940ce068825707460b2a818c25705951e5e813884c8e5b1cb43cb502f877a0c9240ac839102940b612482a88b770fdc2dd502b85de0cea814c7f3204f213c41f479590561e52812c20f0ca6084a811c049041e194c7fe473790521cda2dfc3cf08190ad602485bf056a0842810c0f703b102ae01a82830155407e086810b0d59407617983529e23193c05980ab0c5a023412c86189e0f00e412681e10bc607f277ecf111dfa08b47834f11845208ac788501b806e058403d500b8b8a10c480550198b32171c30c501783be07f280ac04b07aa111c20550138b2e166c1f650118dee094430c500b8092402a778c22b044e3bc2807c049046601ea806c3ab0cae0eba805c2130052103a804c04b086201ea803c6f7075d40161439000a00703c40e75001806a02aa3bac83d0ee93fee0248ffa9ffb08bc7fe4fff82ca075a7fec04903be084a7fdc213002e01ea000c00b0006000402d83f90e621f1e41d87c69ff31cbc41f870286830d047fbc6950aa93fd637986310e113fce21d807a9fe33fc4381883f0e5e1e9c416833b0bee1a5a7f8c5ed0be21a5c19d8fef906220e43d5426f84de17e422d4fed80de15427f5c65909553fa642787a688b312bc22084589fcf1014015426f8c4e09ba7f2c2f3062d1f7e3f984cb07be1cbc3ef84e89fc7071c15b81c49fc3165c2d64fdf8ec220dc3a547b98e5a1ee27eec4350dbd3f6e0fd859707d216c27ebc33d0d163f5a7ecc8510f53210c3d4426f813e09ba7ebc33f0be21bf27eac74710761f5a7e9c6ef02ee0cfa7e8c2d50c8a0e3c1e0870d1f9f1ed40eac84f1099065e1b5809f032d074e0e9806f03a9) (ReplayFast.packedGroup 6 0x1e4677a83c504ce37a2381c36d06c62272193c7ab10721e7c193443f8dd600ec455890d12e622d447783630c3a1abc7fc90d280bb0efc868864f11ba1bac01d88ab006e00e437482571fe2242c02e82f3062a0ca4381835b02da205c30e86af0f221f5437e838b0d3a1a6c36286d5107e18644708507109e10fc46f87f311c613242aa48178dd600d401c88e9115a0e2c7a08dfd04ce0f04402909a8fab434432786eb0c3a1abc37e883f109e1fcc3c8838b0faa0e4444247d584ae0d6c0b686eb00d2019c035806d11c615fc82388db0b3203447fd82ce8f231bac357861d0dfa210442187b7006a00e401d8f411bfa41341e08ec104ce1e42381c03905e600dc18a83291dee00ec455837d21ae0d1c24890df10e91246375861d0d5e1bf442088430f6e0f0a02ec2571fe2193c375803b115601a40338037007201ac036897305e60c5430e86af1eaa017434d86c30d8a1b4c30c8ffb12fa251433d843f059e12b405a849512521c0c31f83f7108e1f54248405d84ae0bcc1ad80150026060c12b82f306b605b447786af0c3a00e401b83150dd601a4033805d003201ac036895b0e06211c41f882b109e205c3f990470b323fec4be82cf0d7a0344494840d1a2a16644be863f0076365c35385912192168436e907f0a4a2512823c6190d5a10fc26385549eab3bdc43d90d7068e437a485c6c1208d218e1c8904c8f1b20ac3c6484d87164372158c64f0bb6172c1588fb68f23176c45743bf91ba00ec45586e90f220efc34d8599109a42d44858e5f1b15213634d906f07590efe3c8869b0b32237401d88ab006e00d43748f55077e42d41d3884d10c63bdc1a3885f21c7320461c906b831a32ea7f8c35d1ded218e02e806b103e166403388631dee34cc100837305d622bc16a8cda909b01a403381d68f23237401d88ab0dd21e447f8870b00ba005c0358e5f041e0eb44b28f5d109a233445e88cf0c3a1abc1b1904c909b21341b189050402235a426c6450dd6255435c82010e1a25b4426861d20d541ee326867c9fe31e4401d88ab00ba005c035820f12ca3d567aa838b071e22e27aacf55119a233c30e86af1dee0d748264f558dd600dc01c8f5511d60bcc77b86b9062a0d741b983291fa222ba7aac0370072412c426884f0f6a0bcc77b831506ba3cde19483c29def00dc01c8fe492ab23a435790e28f231e4402e806b002e083c4b2803b115625544854ebb8d7e3fc2485c05d00d6005c1078039007623bc469897312fa0eb448683870b22190435e82011eaa3cdc1b182490b423fdc48585b88f2301740358017041e259403480671d760efc36090b5074e075a1dfc037007223bc469897d070e0bcc3208201062e0c541ae8373065222d412282d505520efc83d87909d7701740358017041e25944aa8ef690c7019c01b8035007201ac179831706e60d1c175889b10c60b5472bcebb1cae06346ed4ef780ba01ac00b820f00ce00dc01c88ef11a625f41798201062e0dcc17588b505aa3bda7e7cfcf0785438e47488eb0c3a4132870c2491fed1bfe37586fea1bf00dc01a902692cb176c3618964a1bb189482650879f6e07fc16882a8a04f399c6f4818d1d993ede2ed86490cf93eae37e9027210d3b067db85a11f551f5641587d49cbf0e3c1c288bc9bbb37740c68ebc9bc300dc01a803b1cbe37840c68ec09ff33fe43d350db90961ee41e0504d8dd6413437e50d98a2e1ab286bc06900ce0e8c0e750d590b2412a869c24706be3fda868c03500720b841268292922b0b5448a50cf8c1a1a02866c7950f593fbe7f78696a197213c3c850c99b2e16846e150bf843634c26bccd7900b542de15782b706b542d6325871292cb19242e548dd8dd223744c089558d8241ba48ac245055123764b2856912a922ae2cb85e30b59227e1ae83c48dd3185437488dd007200d444f88ab006a00ec309847f216a245a44fc8dd006a00ec37485db113e184c30e86af216e11fc01a803b0dea245485a8918922b00d401d86f7216a24544798385209d42de46e803500721ba430a88ab8cee0a4c4554d17914615fc45448ab8cee22aa62ec5470a4922ae37a8c5d116a22a42b488aa98bb00d401c8c5c901b20ac4064c5d9aa2345c1338c5ca16b36bc6cc845518b9429e31e85b68e6b20dc39a805aa01f12d46b2d0b700b52a7602d90cb03d5253e357861d0b220c5418981e906ba169437e880b901620e442248dd8d322a7437485e90c12253c34088dd18fe340269ac15b00f532e6158821098ff240c45986e291cb1f9c3aec83b0eb922ce0b288b291bb182430980450096129446e86dd11ca31fc65c482f908620bc34b4c7f9b5e36942458c7e99731a8c023804b0d3214ac48e8db90a263692472c0471971237630980450c12012c25280470dea237465c88e506423592472c0491a69237647288dd0afe23c26e2c5131239253e3748a9d1b8a1a644a786e30cee17a4807807b02ca3402807cdb91aa21a8c34c86150c12011c0228049009632e463f8d350592369429582a10a2623123aac83d0ea937162618dc4a00f10842a14dc58abe37026bcc73f0e65253e4a780f91a0135be3ce88010e9d253e36e86770bd235bc4a7807a9adf1824022861500920b240238d651aa232e463f8d3506420a8445d4d1f820204ca5f9c6f517e62eee68f85650ace15a45dd4d1f9a3e)) (q (ReplayFast.packedGroup 6 0x442604780d2a20f1b8421e86e2a20b043c881c15b027d440616582cd04aa084a87fc25706a5237e30f88dea1fb07ec18850fba0520ac287cc625056143de1ef853309921acc27450f58eba1c9a879c08f01a943c632b87118d821c42876c5a309d21f9440750b78ab61c1a853c6230df5428631983e91fc1426e841833e9faf03bc06c4fd18c6e1c22788c65520d93c1e31b85570e0d347e07c81d09973155c1f747f78f661fda4bdc10f027d253e30e904e91bf0f7c2d148b38d821954388484f848a1f82251c60b0945210e1e7840e907b1bac4a7483b808a43b241cc01b12f50d062218340906f00d47884835846e3c1a419c6eb1fad20b63768fd08b5b165c2d645b98b2616e2415c6f7216d20a601f8d1e904f164c8534825809232e2411c23d1165207636288de902300c485048078dd6426a19fc6f1067d168e2c885a2823b00bc08e45b78b2616da0f6c03103d907ae01881ea87c300cc1f040a5805a0292050c02d0141028e01680a2826b00fc09a4133807e04ca09bc03f026d04c601f8130824300bc09040bd807a02f2060c03d018102fe01e80be818700f4061420580820812103c041040d080e0208202824700bc09141ef806207ba08fc02f023d0fee02183fa87fb010c1fe43f980860fe21ffc04307fd1e2e421878a8e77213c39d47cd909e20423e1c8290f851e0e41487828ef320a43bc474390521d0a3a6c8290e991f2e41487cc8f8320dc3e04781906e1e023b0c8370ec11d5e41b87568f7720dc3e547a38f761e8a3c7c7bb0f1d1f9640387e48fa7201c3e94771900e1dc23f0c82b10451ece41c87e089a31ecc26847c58f661f123f8c7b30fe11f6e3d987da8f9f1ecc3e74801900220723cec8010f391e1640087848e4b20f439247bf907a1efa391c83b0e451ffe41d87fe8efb20ec3be4697906a1a5a3eec8330d2d1cee41686968bf7209c2fd4739904a17ea268c7dd09a1016e39d805a8e671ce402d47318e66016a393c73100b5004639380108e4b1c94008433b8de20cea19ec6f106791bee37586fa8e031bac38045558dde15522d2c5910b49169e2c885a6a193012c86444938096124a566c0471599237625c88dc8fe718b43f946e98de61ba2852c24d21491c5e37a8716a0df1bd4837506d8dea41b215ac2310569408e1179022a04b012481240ab81e602aa2dfc04b0b7d40ce32c9032a0b7011c82d501d8dee407280bc22f202d402e11a900a841f0124107421180920842109c0490425085e0248216881f012c20744138096104a206c04b0819102e025840a8823012c20847158dea1c52389c6f50e251c4637a87108e331bd438c4215809208520fec03903f90d6e37b835a816300d405840ad806a02b20f3c59d03cd0f6e2cd83da825700dc09540d7808a035a2e6c5990b99050602381408287011c0a14147808e051a0a2c0470289036602280d881a7011406940d5808a0352057c035015d02ce01a80b2827f011c09f45af8b2e16ba2e4c5990b910fb601d83ec87d700ec1f543f180760fc21f7c03b07dd0fce01d83f286a71bdc1a943558dee0d521abc6f706ad0d6637b83588b63165c2d847098de61c22383c6f30e0d422602290889ff31bac7fc48ab8c5222aa868c62f21a1207e024881ea02700ec80950ef8c3a1abc82747238e460042876c0d3012243ae0498618a1d3016c08e87550e65439e207859b07ae1ab26e8cdd11c9a063474450e58d5a046486b50df8c22097412d86ad21bb136426d802aa1af18443078099207943567a38f5f06423a8a2dcc63d0b71422607784952111124e24990c987aa103285ac69b0dbd422604980d4a0ff011402482c8a08f178c36f4ffb9ff615dc2b48a789ff7302c2c18a809ff31bbc3768c189fe31b1432685990bb64222772cee51fbb012c2934fab8a9e1b8a722ce4505423d722d6cfdd0b5937f673f8dfc9eab1b143714f418d8a151c3714b178c8a18f458b4ef59e4e1684779497b8046113c4bd4ee58d8a149c29483d708193b0626985069cff15cc2b48bc29bfb2f2c2bf8c0a92cb059c0ec495582ba056c37148df8a9614aa46ec64d088e129a442c54b0a4d210670c8dc7031a383a40bcec91d32067471448039cfe3b940c68e028fe7193425c86808fab193425f86808f6319342f384bd0cf51e9e123839720561ec43dd90d48f231bac7fc46fd8b26190435e86fc8e1b09242e5c3990b951c0e2c7880310811bf610085b88b97191421fc6eb1f550efe357861d05631bac37e42ad8b32259202ec3bf21a2193c46e86eb007622ac374805d0e0610fc1588901115a091c1c288e90d7240ac3d887bb10b2412c386896d0c8616642ed86c30b963edc491867b0b920ab424990188563237421f83bf21a2017401d88ab0c3a1abc15887910f3f0e2c1c288d68f231c0c375861d0d5e1bf441f884f0f4e00e401d904d1e821e442ed8ec08563434438186eb0dfa20fc42787a7007622ac1be904d0f22166436182b08f231c0c4aa88af21a6241221fc8dd077e434402e8703007622ac0348067006a00e4374843f0d8242d41be83a90f3e240447488ad21a61e9c42787b503ae1e423cfc3bf11ba434402e86e9087e1b0485a83a906fa1c0c375806900ce00d401c861d0d5e075c37e883f1082213c42187a70f6e1e7c3c8889d10fe0bbc19e816f10b91e7e01a80391136) (ReplayFast.packedGroup 6 0x218403d52bd88d24aee21983eca5730b9c120867ca56f18e495052b58642327a94fc037253d4a9e1c292a6a56703d426252b18bce19ea2f2c69b0bc94abe2c48bb2a55b1a6c303860f0d4e011c022804b0a5e12ac49f85858b0a24825ffc70b17762ffa955c96519fd4aa617083aca54f0e2c58f52a585c219f2951c17116dd4a863908706a53f0424044903ca53b01c40ec529b8af615a45b5529996d215bc5b747378e6e14ea94bc5fd0c0a0b2a94ac53f0f961fb28f8c15d23e1148e1e783ee8a43148429186aca52708cc1095291820e055c0a1528f81e64002946c2a71e8d4a2e17c825b06a54a262e6910f0b914a1e2d8823b1fc14a1631d8296a50703cc07d847ea5031b3c356514d81f2453293fc62d24fb130c0788480a4ab03ac8844987930e26dc92a89b4a4f703dc4b24987a4f6192c4c386c120ad261e4da89b10ae2261a93dc9b524f649544db527b8e3e41b2932c2ad1f6e49e41189264a4f319242ed867aa4ef1664364926ea4eb141c23a85048edb1d343b652738c5649c61ba8708a4df134c3564717874e1a1638f87168d071a142fe86829e17195482b4f019e023c7c1dd8f0aa4db056c0a2526ba11a216481a52698e3a1c22933c23705d5499607d82eaa4c740d42fa833aa4c3115c256867a8baf175c324867aa0db192c836525f8e5e1e22407c5a308ae1f4c407525d886e0fca92dc9b524aa26dc38f9255136e4966360906ea4af157c79a4999848e26621f4c3e9115549562b489b2a2531aac914912906b13f6e31d8fdaa4a70f8c1ed52518d3e0c42927c2f31fca0c440b0812aa49b07ec31a8290a497075481a524985320a540f982530055491e34e86e4a39715bc8e5524586c61c028b0c63522c145de37b9176a48717a402e807aa3df044408991ee8273009400f81392369490680f9226a47f050c91ec11302221ab291dc08701d24004056908501a648e6223865922f948de1fc92358f9e1d42329c255041a194c163523381d606cc0e7523189fa489a917c77d0e4d48b6273922b82020482242c5fd0c1611fa23cc4850c0611f2233c47908ce1862914c2f904b60d623e2c4170796047c3e283e0a44f057c09552258b6a08123c3c5b5040a0ffc3e787868efb1d743be81310406066c14d80d2a44700b407287268b5316a423583ec8b83170428d840ea44300940108188a43f19a432e86188953139c1e583e08947128c254521d8e661e7416d521b871e0e041c38b2292e310ec4b852198262003410151df8106477c8e152178d3a141290ac07303b1484e2fe860b090148462c68f7ea2fb18ec8be47c58f8a1d6a3dac7b50785483e0788964a41b13f4905d01f0255482620e873488e311842388618a40f013c028832ea40b1b0c35652038932035a900c11501120d240c451ff8eae1d2a8fec5ab07dd47ee08a86aca3f3040408f51f7845e083a8fac4ff025547ce08e8007014147c628e8142a3df1b4435651ed821204aa8f2d1e507d947ae081818d023d477e8ef80a4a3d32c4c2bf8b06a3cf022405651e58bae10328f1c32103b6081a2ecc3cf108617641f751e180fe02fc05191df8e7e1d228eec11d234204ca8edc06f0989476603f80c0a3af13f40955085810e03a406a469383aa3fa4842468d8d1a1a4c8ead03523a73f6419d4fe7a1ba46d4292813d1fcd474611c81fca39f0eb406883aea39b201c84190d2a39715a457f51c9a0b2141a8e3c56f0af6301a8e2c5eb2069470e04180bea3831914124843ea37f10946d551bd9b3a34b42da8db4a3771ccc8dcc8010ba946de26684c917c146d686e8528a367046401548438856210a601c1db03d52fee13f81fc92c3300c4b08bfaa3630adc07682ea9acb0d646b28354a35f0dc48d6c6250e010d5e1288356a3571e5c38051a98f2e1bfa8d3c0f1016546960ac8144a34704748d0c7550ebd467e0448182a33b023c0c1519b81d202ca8ccc19d1c45465e1139074a32b0dc487cc6b121f145ee30f917a87af0f5c26e51938886116a8c8d07523211dbe832876ea3231fb429f518f8c720ddc384518d8c461c028c5c10f028146261c69060a30f18e438451858ca21b2420485c8a3071ac437f5181849a0a528bfc24d059545f61268618a2f70f7c2d3517983f60c5a8bbc2f321be40728bac3490d5945ce1b78f1ca2e3414430c516f8e5a17ea8b6d0df06b145ae3198fe0a2d3021c01551678c4a0dc4135516582ae04fa8b1c2f306b145860fd85aea2bf0804154515d902a1bf28adc5930d7a20c28acc2f306a9213e323884ea2af09741ab4395848e0d9c1ca40bb8176191c155515584e20c628a9c7350e954546177833ca29f05740a2514d81e211fa8a5c23304294526038807503a1451e0af8506a28b01cc1f6514389a614128a0c3e30a0544fe1b78700a27b0bcc189513b868e0612144c2890c3144e60ac813ea26f07ec31a85b0a26b17bc37d51338cb21862898c2f30d59359612b83b289673594259512f8c3a1abc37d512d84a24072895c25b2253097482c512781164002892c1f30521448e1e983eaa24305b41ad511f8c4a0db4158511d83a63c9288dc797056144661e7840aa22f0ac488ad0830679444e27484570fa21f8a888c4d30a05031612c80c50595443e11a820ea21b1ac4853405b87c21f1402d510b8c621c1a2f2c42f08621b7a2d6c5e50b59))) (q (q (ReplayFast.packedGroup 6 0x4e3c9838f6501b601ec804843b1ece3da43e280e508a64dd28f7cd391a76054c8f74f47804a3d1a9c7cd391a764e3a7a3c04300823d9c9c88f46a6ef139c8f7d1ef1ed54d362e18ea30222044c0138d391a7610549a68f67271e3d942108f6b240b1474902840e8b8734e469d93771ece10c49c78f650b86108420f8f6b1ed23bfc916c16701f24d222e1c5c31ed634ec69c93771ece4e3c7b28e6b029600fc017805505ee48b43ac90750626005406d83332011472600f801d002a00948e4538f803e007400a8025004e47f482c82f706264e1e36986aca6ef39ac0a5803f005e015407f801f003a00540128027269a170c7b593771eca10dc8fe933d09be4164090850524ea1d642348ded20ea4de60728f68a6ef052c05bc02f079648b4289803f00aa03fc00f87530eb21f1c3ae907507f24ca406d8487016e066c9bc534d8836170c7b54f3988de3db22e1c2f70dba0c4a2a1c4df024104560a5922c80ab01547af822d1ede087c7a38219004a34e469d81150b86407a17fc1670f79045602a82f70625015610c802500aa3dbc1108f470426007400a801f0a86416469c8d3b05ee481202ac01d002a009400f854320b2086469c8d3b271e39ac02a8f6727223d1c10d8f390da60bfa02ac01d002a009400f854320b24ddc751811b0dba3dac28985070dba3dac08d801d002a009400f854320b2137c02c805501fe34e469d86d30a7e141435687e9022a1d54769811f270a3bfa2a1d3771d46009c2a18f6705ee4e1c9a68e6b062e47f47b293970dba3daa9a6d38705ee08640128d391a7604349a686ad1e8e170e2e18212a72f144c02c8055245a139c3ad87f10a7d4e1e2a18219004a3dbc9c382211e8e1b0c1095395836648ea9c7c6d3203d4e1e10c8f6f04423d1c10990250b91150e10c8025271e3dbc1108f4704261b0c69c8d3b203e39ac10c8025271e3dbc1108f4704261b0c10782271e720ccc69c8d3b05fe136c08b8ed30a864e1c7b54543a6ee3a8c02c8055272a10ac2168f651ed2139c916875b0fe216342a15395a6ee3a8c02a8051043203fc01393490816121c0658e35266a1d2c3ab922d024204747b29371031a3db423a8deca71f4ddc751805900aa086401280271a7234ec36986dd2722407c7b58f471cd6086c79c91fd1eca139c916875b0fe24e3c29f53938db23dc29c8c5c504254e3e9bb85111d454e361078f46a6cf06349b3538b886e0fba9c4c431081d4e1e36d8f70a70b06346f680f1270311d4056537da70237b29bbd37d26ee3d7a9c1c01d002a10cc859538188a603c4056537d845a3dbc69c8d3b0432009410f8f472702084a9bdc6d524794dde9bb81131a7234ec9be8f4704364dec79c537da6fa3dbc9bb8d391a764e062e1923ca6ff03c4800537da6ee044c69c8d3b044e08b479c8f5f26f71b0c17f5377843200949bb8f6f04424dca9bbcd391a764ddc91e537981aa38d29bbc10702221b4c1895375815a37b29b9c2131e8d4dc626f84e707d63d929b7c3cf08560faa9b6c46d09894dae21a8550a6d3039422a80a2a6cf020405153658d8e12729b1c41907f14d86120807aa6bf059c9aec0eb03ad4c6e3d28764a5db052c98d92eca6b7037422a848d23c1462e0d8918aa6b301fc06e80bea6af178c314867ca6ab108c3985353821e050a9a8c08701d202b2995c1bd26554d3e28a83f8912b225c44a807aa69b087c10d8f5f061a3ce29a5c10923ad48260219208a693005400e807aa68f004c00d807a85ff0bfc35651f38e7e47ca9a2c3d107d94d0e36286c3081d016e02183cb00b54d0608b8188a67f022c0468618a67b16ac1f651fd886e47f299dc2a701794ce624580bea66f067415080bca66b06748e15307805e4c1a999c1b724754cc61e585b507f54cbe0e09108a3eb04248fa532d80fe1154052532b82ba462a3dfc0e920011ef601a80f100f5125624a849b0c31127e20b83cb07f20f843df87c8893b195438c42b9893a127c30c42af855e0ae430c44a9882a01cc3de84a908a602b2994c51302654c9e081811ca64b099c05251978062053c01f8429232d4c8e01180d6a3af058c8eb4fed80e63fb2990c02101a54c7e10d81db03d94c7626985470a0d4c6e8d0811ea6331314241c62d09054c5e04882af01ad3fce07d8ff2a62b020c05e531385220a5c07980aca623058c372530f811e40f2986c63906f24c2e3908708a613052c976c10102614ba69748d95083e36aa85fd2ed217e344a983d0750eb2047a982c08701a54c0e01c8035052d4c0603b9214a5ff039c06f8c74a5fb076466e4cb999720fb297dc157020e04aa97cc0f725ef057c0ec52f582be4bce07881d8a5e3337466f83bd19b54bbe23780aca5db089c1108d02a5d700cc0188d0ca5d3109c2118d8e953b076c54e4d6d8b6a35b2091c1230e614b9e39a87310e8247ce3aa91f282471d5409152e58a0211d41f852e3805e00cc64752e18036017c05652df808200f463352dd810e035a96dccf30b1a33ba96cc76302654b5e0ac92d58372073a969c13311ca14ea968c69b0dc14b3e06e9074a59b007c05652cb8b42339a964c043007e32ba963c69b0d4e14a2962c0c9094d4b0e2cc859d042543b630f83df21d94b066cb84e71b6d4afe67384e719e5404e2cb859b07de3c1c80948618b2e166c27d83ee90032004399485f90be) (ReplayFast.packedGroup 6 0x20342d34f638b36165c1f74f4781d643ca79cc0f11dff02248004ed3814e094c04c4ea38c76400423c4e6b82024bb26f6c41f079612249a74d3b829647e269cc3eb26de0f4425047c58c5216ba3e1c32f263604c23adc11723f5170603f85c080033bfc00085c380ea4a722e0c0dd014512a631985ae857709e430c410b87964d8a05bc471015900060008efe80b7007400a8163087201ea02ac42f00f5000e041933880030004086810b003a009c69c8d3b02be000c7b4805b26921ef46f68055084e109420c8f6f1ed63d9c2e086ac80ab042476981071d4603ac71a819d010200b406d803f021a042c02a8d391a7602dc7b393390e963db439a814f1ed613f435686c51fd902de086810b004e34e469d93430d59016e03992f70001001636a901e800700040af81071d4603fc00e8015004a48b407c93831ed601ec7b2814f082a10ec2168f6f1ece144c1e581d103364ca43b187cb0575000602a80ff003e007400a8e6b005e170c7b7934d00023dac21480b7021e3b4c2548eff02b2000c7b480f9270601ec7b2842d09ce3d9c021805b260e114c0c69374800702dc77f815900023dac735800309ce3d940028043007a3d9c71a842b0e8703ac9a440059cd603fc00f80b7021e3b4c77f80011ed6000c2738f651eda4e149a685c31ede10a402a84a9005e43a2001ceff095202dc0878ed30b863dbc0008f6b08524d34735802f00aa03fc69c8d3b000606346f693331c6a00f414c4003816e3bfc0ac84a90b863dbc0008f6b08524d34735805501fe007c00e8015260e047c021803d000600143ac8f671c6a1d0c3e180eb00f610ac7b2936926fa0f82254c0b700023dac73584a909ce3d947b68eff01b6007c0ac938327021f12254c0db016e007400a8f39016e3d1c3ad8f67016e043c76985c31ede00047b58429269a39ac00f802508663d941e58f631bda12a43e3900705770aec1fe500780023dac3ad850f1ecd3d8e06d80dd23d63bfc71a8753036e03543e384870a1e0fe27a3cd391a763da407280e11dfe37b49998e348eb700047b58e6b004e1d6c26f84e71eca3db4215936f1e8e11a43e2d3791bd91d6e05b810f1da64d3473580ff1a7234ec3ad811f23d61f1477f8ded266610b49bd475b81b602dc00e80150eb63d942158f3980f6056477f475b9dfe1d6c3f880b701b600047b5934d02b24d242168f690b1a401a3f6d0750fda15023f7c6c30b910aee2d985b526e502de751803f0b863dbc0008f6b08524d34735802f00aa009479c8f670a263bfc05b8f650576036c07880eb01f248243938ded1c6a3da43a587c7091647641ff829b0b6a4e3205bc0011ed6170c7b78429269a02dc73542bb8b863dbc0008f6b08524d347358055004e0aec7b484331eda11a49b883ed0a7e167c8dc87ee9ebf11b405642bb8b863dbc0008f6b269a39ac00f9207057637b49c08f6c8577170c7b780011ed605947af8077007e10a49a68e6b005e015407f8025004e34e469d80e5244641d47b6875d0fda04d429f90d5063e4dc4812820f1ec6118c23982bb0c31481e01f842900aa007c7b693811bda481c9114f399d46170c7b780011ed610a49a68e6b00aa3ce4216842b1ed23d942738511007e00bc69c8d3b0b1a14ec39b87e701ca03843ae9376a40f1d74414819b03a13ce6751803f0b863dbc0008f6b08524d34735802f00aa007c00e8015004a3ce42868eff236a1b24109938f0eca1d8c3d2907501b601ec0b290d5240e3d7a9c7d34d1cd64e3c41452ef8336074a79ccea31e724bbc0cd81d31dfd4e3e0cd80011ed64d3407f801d002a14440d081ab035a04d477f8ed31c6a3d8c0759109057e435403d4f39804e102c01f85c31ede00047b58429269a39ac0178055003e1d8c3b390750fe2036c288938f1ed2126471a80dd1bda3ce4056538f885216342a0537b9ed2038471a52ef9d4600047b5934d01fe1444099400180023bfa902c0f525dd044e366923c800348147b381131d4600fc2e18f6f245a3da42138167269a39ac01780551a7234ec28a8489000210d47b283cb07f21f1c3e7872724461d9c07093779bda20a471a819b247500062448515007e015400e80150f7a01ec6f680db01d6488c0008e350e8e06ac99c520582263a8c01f85c31ede48b47b4842702ce4d3402a801d002a10bc3de807b1bda036c07592231c6a1d1c03f81ab1af3123405f4113804e34e469d8113022235e47b3842f240935e60878ed30b863dbc9168f69084e059c9a68e6b005e015407f801d002a009c0218d791eca10d43e287bd00f637b406d808124124c1c3a084df0146114c1f54d798086043c7698427005e01549bb8ded031a02040728d7926d14dde0878ed302ce00bc02a8d391a7603c424481d12666066c71a80e124121d2c8e1534d9cd6052c0a981511d463dac9a68f5ea45b10e4916534d9a7234ec9bd50d582b2059486a45c38b864e4c18c51ef88d20faa7a3c4e726e211d47b24299a0ea1d64090428f851e181414c47c5803a043c769818d1dfe37b40ac87bc8b8739ac0178055003e007469c8d3b0b863a8c0878ed3269a3bfc0ac91ef1e8e1f140c68ded1eda1ef40789333015a11bc9c284311c6a114c7b48f651ece038402d4f47804e34e469d84df23fa4ddc7b247c59cd6170c75191ef1e8e3bfc0ac934d00aa03fc00f801d002a)) (q (ReplayFast.packedGroup 6 0x4b9aa1ec2d10cfd3aee1b186eb06fe0bbc75d543b88521fb2a1cc17702de283aa1bc2f306b550d65a48387161950ce2138734a85f50bc7915431831a379aa17c3471e3550b61b789aaa8570bcc9d954298d3e1b92841d083223d509e32387e0a84b05d49fc54239fd24194265817528195086024804b0b99507e30b82928f07080c3c18762842301e4108541d87120dbc1e151a383be08423ffc3bb1e451f5e8d181308b17162c3ff87d6a837096412a802aa8331bc417790d30d7e3fba19fc38104920cfaa0bd1b1038950562738f2ea82718842d147e586fe45423eec4e90fca1f72a04c1752812504684b833ea81f1fd43d4940d8aaa17e419f540b8112062223cc3ef08f150260ba93daa80f007c0955405836a073aa01c75b031150063c6826ca7ff05d453d53fd831a13b28b7c2f522dd4fee21a83eaa7f3132c2228554a2df093c8b753f78c06185c14b447d88f210ac23e53f5807200d414753f18b624fc42d753f386c20d7c4d453ed80464fb29f8c43707d54fbe2238480a7db009c0c553eb8c0619fa9f4c09f0c4e09b29f3c07500de0baa057c0f3015d4f9611e82ea9d2338840d58e90a7c7064c78d43d187a211429f0ce2903563a629efc16123d94f7612882f306e60d62896c373225911de7368ed5031a37ba232c46508ee18629edc4cb27ad4f663628528a7af110c2aa53d5a67e02b2989d31301120a5a9e9c4df0ac14f4607980b2a79f17f4305847aa79b10d41f753cb83ea00aa820c02320814f261e883eaa78f0e8c9d553c59ce23b640c68df2a7872c641c38b54880f012c203802a828305740a04f039e1a0eec78153c1812e022424053bf899615529dec047008a072a1ecc3d909b94eee23c84810076410a9dcc6ef099620ba9dbc075046604ac18a53b58c5a193422388dd09421efc291847ea0cf196483353b384ae0e8c1ad47f9888e18b446e87bf09010d0622185fb0fc242343fc8340a763022405853af85e64ebc0848fe523a20c4a9d7c2f3249e07f403a823902560c4a9d6c62f0d011e8612482ef04020c9415487950f4144961279124a757095c80e53a9820e05029d3c64f05c218bc33e82910b9e07a42d253a58d7207547f490350bea3fda348c3bf107e3fa40ea86af0c3a445c19f86910bea40d22d2c61d0d5e16928b7c1f303cd02ee222916f01754e8e31793a184a20a429cfd36924514e761b18249077e420c7fb539b86c60ac441f8fe9070a1ae47fb85f522351c7641f85f50e39421e84382aca73309343178618a6d300840128182a237446c81a510b86c2442a921c5e7248545b637b916c8f8705343e14787883a1e1a86fc6f721bd439e02590e6a4d71ae49355363884a4da299bc42926c54a6e0419336a5334a6c94c51df81ba477a09cc0690271459608391648d1b17cc346538385de4e0a859c04721654c9e0a8932680070384001532581c64c92998c42326614ca60a79328a65b038499652b98c5e4ae28f0c0dd23c1489611092248bb310dc2ec453d82ba14f29bcc43126f116a621d85a8892f10c424b4ed388963b4a8e4c127239147d60b191f4a67b10dc99e5391846a4e42601c21b1805175e31485d697f708dc5fd45b98d6a16e2414c14b1051209e35a8826904b08c441249ad930e26b23dfc0870f7d4e5e0af91ec8a4710ac29152dd81d24b72430c43510c144662159118892710b424946e98c021ba2811c1df204516fe21585bea02f00e480b53938cb20344167526b872e49ac8155383848e0e5c19d51f985ee47e28c0c2e123014356846884b0dfd2e3e36090d48e3b3fa419d42ab971e2fa4155861b27062f9c38e938d86f21c229c1c2ab0c3a2f8c9bec5e322c12e3e4fb82ab171e0d841b7939316c52e3e5c78b6326fa0e149c14b8f85564e345c786232727463c5f3538d8556094437b938d17ce18745f1859722622eb49c7c57f17b14e36155918f8e42463a155caaf0c4a2f9c39082aaa2170e140ba926b067d0aae557862117c618945f38627171e442c155846911550aae557862117c6186c1558be90c964e162f1867a85572abc3138b8f0c422f8c3128be713ee2f647fa835d05562d8c3128be70c422f8c1ba8ff4855717ac2f8838502ea0cfc3d687950afe160c5d68a6711ba1fcc05a80d105a20aac57c5383a3aa1ae4598537d85de2cc28eac5eb0be24752855c23d215514f628f81428a73058490544a987d612a41f740578a72015c29e537b81ea02ca27cc4f90d594c5e01f814f0e693f867f081fca1d703b406b931721d54de62e2840ca6ef12340d580c2a6eb193433f93738c06129a9b8c65909494da62c6848d09614d8e116934f82aa1cd29a6c62f0cfd4d0e095801f269207dc800533981e63bfa884c0ed22114c6e7ea84b0a5db03d423791e6a53b0af430c405b82c6016c095522d8bfa1834148520981f22592903c0ef01ad3fce11f8ff2a3f7025c04a86188b7b025c22844978b7a125c2064f5f81ea3d7a8fcc2f5005547de01481fca3b3077c8fb51b981de1312898c64d088e43a6316861888af188c2218456a167056485950d58e3e41ba80fc6f722611c4e32b83a90e25401e316844711ba0abe15780ed10753dbe22084569ed71a743714f698b361664353869b0a4a3d9e216840c859b057c0e742c5859a18341624ea39d4611ea23ec47d090218cc2914f65908e) (q (ReplayFast.packedGroup 6 0x54be99f80aa9bab027c6ea4821848a0b54410476f8ede065a8bcc267187116ee31f85baa1fb0dcc9ee82f322f243f47ed93de98370224015471d8d2a1a3c3448363070a475460d871d056154b60e3808f039554aea6f89dd06de2e12a94c039006e0c52a93c4bb25892ec65dd8bb0aa4b0c4429c8316a76f08bc9db542386d2508aa73c44729cd548e0208a9caa432bdc9ce8b2ea0ef0dbc2484805a23e201483b551fa29a42ea8c0c4310819213e2c8884e84c318bc8c041dd844609840ee81eaaa3b09d4947551b8ada27c2a33c0ed0566519a7a3c1b31e8d54662ba8bc4aa2b0d8c1c2911a8ac31584a8a5517813e3832427c621109d1fde1c58a4484c717e413144ed87be18748c993fd056206440c993db0fee13b2a8ac09f1c05115e89788450f66211c3e884cb07be115c2c684e8a057132481544ed89960f7c27655138c5e48b4340502b8a6613a27f7c6ed05de3fbc8154691870a1a42a88c8df10160ac2a87c6b90fb950f69ed902922195076256943ca0d351fc402941c9fb318b48344797a06a1e5c8c1433fa9263f6419f550d8bc61a0a131c26308b5200632586c10b59174e40085d2aa171c6c788550989424d86217840ea1231b1437245ad8c52178c9ab90470b5a19ec84886e0a54310ec9b04b8386121b9a5bdc62b25412dce5b98b7b0ad22e0aa83c439094554163948700aa07134c2a3852897072e3c5c155018d821c6254ec21b153948663b08781243153fe03f80bca9fb0a0c99c54fb828a04fc362923ca9f310d401d804501da42aa14cc15302060a62a7bc447097211eaa7ac663267d426631693b30d524264834507389721934839513384ae44caa79c5a5101644baa78c36106be26aaa77c101260d420e84190d28fc3110c3f052b985ce4ae2834c6f720d1528e35894a2a8830daca2053f386c64fca9b1c0e126c54dde0709376a537037c94d413980c204e28bdc6b322f5516e316945a91bf1acc46f522f808248baa76c62d0cf93fae30f8feaa96f0bbca5b90e0a9d710e4262499984922662a74c7bf1086516aa73c4b909414fc611d8318872b18941ca46318c624fc2a72c0e509653fae1ef84ae9edf03447f544af895e3dba8eec10123b9538e124833aa9c3149c2169468a22b0d8c88a86fea9bf0d841b18a20a9871b24a6154dd85c20b22a6dc94d0d19536640586faa9af0b849a654c786c2531aa6ac24f041d534e1e783eca54b18bc32792a4a9a3193c33e51718c9a45c2969c14f25a55336281850507ce5332a67c7751035466e1d681c8815f466c057844f094d5336094807aa71b0f7428446398c724e32a62c6592989532e126864f05c20b1aa64c64f0591531e0ba9150a98b034416454c3881214baa42c2470c8649aa3eec2ef072e521239dc24d05911776301860b0cf90a0613882810c31100e2ee86c90c92100c2e445958b220f7c3ee42f18b2a0bc439d54c18c2a0b2aa5fc25105d54f2e31493ca9837475488d45ed899617b25d0cc1b07be2e82417c17514e51e4632694648be718bc33e439586ce1e441ca45ed905e17b42f9924b0df552f630582c8a9770bcc18b8109249d101620283daa973091c93552b9847248b495c54b784021eac4a68324a96b132c2648bf0a96701c4a58c0c72201471691e8146905f1bac417883110a221148e254afa3f606229dac4b9276952b632384410e5d509e2229426a957183414a54a98c5e0a4a275c8450f6613aa8e2d1c50df5498e0ea8fe924c5529e31782948b970d9c12386250b9544d62bd8a6e8feb1fd43949135277d426e84d86fea9470da437f548fa91e528c4eb53a7849a4e9aa52c3df1e4d528e1b18a14a9434dec9e88680a8fb1b1c3565475a8ea51f45bf549fa2b61eaa9e5d3f12795527618186aca2bf091416a915ea9373f3c8255499807200dc18b54978c4a4e6a9d4c15727514a2620486c90ca24a22a4ac38b071e2b72a49c38f2901522ea4594929043164c32082011041524e564836f134d52462c38bf087e749741f984330cf5523e1b7836116f9523607890baa9170db41b58a14a913094489854878c9a12e433f46978dda1a5aa42d1d52735520e06888dca903191481a52afa55e29ba925d24b107d51fe1b786fea8fb51d41c88a4e8d1b1eac34646978bee1a5c418908d0d1b214c93145f78bee1a32a3dd47328f351e42c48583177951e66068581179951de0e581c7011e035aa3ac38507062a0a8d4c645071e0dbc8d49034a8e72a0ca38ca730afe2982834c64f20d151be7d08f9b09ce39daa36c62506da446a9ccc64f273151ae2188526a8d314a429384d90819519e11882eaa8cb401c3f9541b8a52149c35186a709b61364025941aa8c705bc76654619c7a06ac756545f869618623fcc4b90ff1435612490d51fed415e3639056a8bb132475d541ba83618629f7c62d09724fba592cb2507be2d2aa2dc4b9088e11faa2cc67908fd515e1ef8b788faf04040a587d6a1eb43d40995403a3f6500aa2ac1931ba9514e0b381d6a1ff0e9487f5451886a0fcaa27c6c728994fc601d80390b614f2e9e593f0a89b195c1d48718a897017c01554018c4a447c16a82452802211aa24c5930c7e11143f054478c9e0ecaa22c6a30d4e44c2a21c2671de5510612282d527d150fe99f80b0a7fb20fc83293db099621143d988470fa24ff48c952e781ca) (ReplayFast.packedGroup 6 0x2bf45c882012b4634a26a6c60f0bfe11fc6a695a5275e4b8c64783df27ca0dbc5d452e3ab4a097c971819327ca34946c88d8f008208840a992e6a7cb1a9c28385972b354ebe6268c5309ce30ca22ccc990e4216742cb823903fa353419980390d4e141c9c986070c221aa42ff867f052a026c07a84592b4a56a4a95807b06b20224ac9445992722fa403d84c117de24e45c8861d225e01ec42384bd0fa211626a6c6a70a0e165c6148beb2ad25692698d393216932669c986070bfe1b6c64c84390cf532660b482652726181c2ff85990b3a166c36d867b0cfa1c2411e80fb04264d249a3805d005601544bf8a9d9a6616d46d14265a726370c36d939304ca2a740398c989a2756ac9d94c99a17633ea1dcd42d15a509969c986070c2217fc2cc8071047208f41198d131a9a34c464c8d770522099454b8ad10772080467d8d89151a561c1644c99a72608cc698823d1a9a08e46898d951b6a181c3088599275e55941858c9909ce2acc9f282672ac22bf2ab2c6a72ac94ebe9c98db51b2a1a9c9d795658616141a9d7d393275e0c2c64c53afa72608cc698823d00e2181c308859909ce4f9457e94cb0592561c67d4a9da72636546da8421006616642ce82131a6201049d7825f2aca5374adc95b706160c2464c8d1302a6139c54e893701b601eaadbd3932b6d56e62cc859d04264e4c69894dd2af256de0b28cfaa9bb181c3088599008a5374ada55798bfe1844981860700f60ba49a6957905215596adb93930d4e184435485ff0a0e0c2c6bb830d2a5656a414b929f06b14ebeadb93930c1e1a9c30886a90bfe55941858d77275e140ca9583592b52406c94f855f098611faad4d5a913054ebe6bb952b0c221aa42cb859d275d55969c9859d0b32084c6988db51b2a1a9c64c850709ce24e449b8ab327ca2bf4199807b05ca5592adbd3930e42370aadac8f112fe080446a4d6d9ada3472ad9cc2b06de287aad8cd770e0a36ea9d7d3af06b134566e18d970b423452ad7d2cb19f556ae0be95aaab5b04248ce55ab82fe40f2ad4c36f10f9569e30885ff0522569c5f7836d1565569e30386110d52472481e952b06a60d640bf808f05920ecaad2cd711ad6139c64555118d665442aafd55f1a8d568e69284551879567e1bf890ca7cb2fb41008b34a7271b642cc859d0482084c9f2939312d225acab883332a8155c630386110bfe0b9416480ef0d014e4e9f286d90dba16642ce82410426181c3089571058e0b3c07693931ffe33fa9c9c6110d361a9c9c991810a4a2ec2ab8d3e50c22181c2cc859d0482084cab88677059203bcad1958783763ffaab8d3e50db21b743078cff2b16059484a90672b3e2ec29f2d5870db256949f2957114772b8c1c48a3aa7cb5694ac3903927ca568a81cc6110d5216742cd88d315c623541bf8aeb20720d6aad2c6d91b16561e36c83ad0766568c0da90bb27ba561aad1c6d919fd56861b98acaab3f1a6c35381b90a5155c667f93e58db2181c2ff959f27ca431c34053e58b2e0ccc36c85ff27ca03dc9869571225a490c4788983273a243aacfc0732175567636c82410d3631fcac5559b943627e41ef89e0ab33165c2ce954eab2f183c2cb85ff0b3632e424083ecaacb181c2ff867f1a9a165c2ce807101ea07f4ab255958e520efaac9c073098202b2ac8c6110d524a7cac7c3592a55563693a83ecab17181c2ff867f0db21a0222cc459175d544630e9510a5834b0464d5589a1a222d2ac3c6070bfe4f94ac2c0f90d01560e61c8cdb04ce3352a25c59d0b36019ca255179a2f23352835d06b19015606035806705d555fe69b8d0704ce3112682c225045234123e3c7c707f155f61ee8506aaf71a6c37286730dc555e601c86110bfe0a540fb80f500f555de23683ecaaeb16642cd851d081d55ce68185a11a4955c617382e9215d55be27f9554aadb05640e7556b8336425467f55698b2e0dbc50d5567890203cc85550dba1b60efa965d2cb19a95596689826718b1536606784a68b4753642d1556381d201eaab0cc590f7e0b22aafcc8909ce3502aaecd151a9e099c62d555b846a207aaacc1d919b5555e34d86a70d521a840dc81b521c946062cc859b2301555621a8f62aaa7159460955518b2e167413e954f846e07f2688cd110b42364aaa6c60f0d4e165c2ff859b086610d4240850507e14c3e087930eaa97147425054d185ca5342aa4c6050c1a19f28bbd49922ed4f9607b93e4a15b10e485655479de63c141338de68f171e2c3c9554581e20a4a9b9c5fd26e5550e2a386deaa83179c2f4807a91f723fc47d8569171e243a83cc64d009601142239078aa7f2144394912eaa7b10bc21c84a0aa77176c3f751f1885e47c428e8027081554e61b68625071e46aca405537808e012c297502f8716412a78fc58d1e3d1e8e05680b30c5e4cfa396c48d23c1015602580548b77191c177837f0d7e08042dd881310321ea439687a321c240b6817902c8b2b1acc2ca50cd8c824332a9ac367048e52de1cc88158c8a10fa2dcd04b102a16e235dc42d081d16ee35d85ba8993132435b8696a8ff1af4a5b444f889e033c25550458b22187482283bea2f720fc380510d8d6251fa405d10d101645ea9cdc6af2735474e1c2843f887e54d434591d2aa6b40d4343843ea19b0e4c8708201219a0aa2a99c23b03f954c617c825b06b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1674a998353058e0b241d787bf037645e2495c29d06ea4c340f6869b0d52165c2ff859d0e0e1b8488386e30bd254cc1a9831502c6475c9a49571122b0eb46c5481b83da4b42402c1bb03a511660dd81d686a716642ce82a5846a084a14ec2a51ace11640f686a90c220d646a983530b3254a418883132b563ff414e445988b2329c1d781b919bd11660f68d530d5216641908d1d1ffa0c421a9c04700921162152c1ed0d520c442cb859d054a018c0fe930d2b510a9635482650c220a941ac83530df254aa1a9c6a90c22099415283590b3207b41888ffd0c0e20145758b85261a566497882c9058e06ec1d742a5854a0d4c402d4f1261a537a1a9c1ed0d5254a4308880515d60d4cad583b2900b07b435495290626042481e808f0b320c447fe86070c220b24167959905be4c345c283a322ca0b3418dccdd256a3362152c1ed0d520c4c94f836f06da26dc13089aa853b459422c42658b32167414d8217053a0eb4690820104ca0a946b3836306be30ac9868ad0854b16642ce829b042e0a741d68d21040207b46aa82650492165c613832119520c6c354835d29c61eb43c682a518564c345688a1f05aa1884135944103d22e9c18a87211e0e4bea152c5990b3a0a6c10b829d075a34842cb8201184e4e74132429d854a4f7415286a90c220d6414e82010b32165c6138ad106ea30ac3578804853b16643548611054a0d641ae8597053a287c50d864106e60dd44d58a21122a56543c9429d8b32167414d8217054a32fc354861106b20a7440d8283187a063464392f919b1206e14e829b0b32167410b8cd90aa74f9c81042a58b32167414d8217054a34841d981b519b10a9614e829b03da1664ada820112fa56ac1d98d550642338c654815921290a7614d8599053a56d4100897d054a56ac1d98ce31a7a49541508c6c854b0a6c0f686110d520d6c1d982a51a6e0c8465281b919b50a962cc820105aa4f74568429d8b32167414d82171a4234641d9881b06ba0d1c2cc859d0536085c65f8c2d0b2e0b546998cd90376319c14e82a527ba2b3c56187210aa64114569481b83da346c1de8d1c88b3329c1908d1c84cb2dcc1008aea83db09940f693930d36116413281ed0e42404a22cc4350e421b7a132c1ed09c24e4c2cc845918560994039842b217613922eac92b1b35139640d8cea84cb4e4c0f68459130613942cc8c2b09c2099485f803b0c0e165c2ff859b1ec60fb42298c2f128e140423a8a9d0cfe208c6798cef1036175464284870b7d30be2cb859b03da0fb47b1939308b2260c272803b0c0e1a9c2ff850502c242d4617867f09860cc403d4c2f8cf230ba272c03b0b2e166c430843507da181c30785ff1932559c33f4459a726181c2ff84e508b21b6c33d44598b2e166c0f684e5086a0fb422c803b2726326630385ff098642ac36d867c89cb1164270939304ca42fc0f6803b0c0e165c2ff85990b36139421585bf0a460fb42438453097219fc4118a9d19e630bc280847519de321666a8cd9006201046408c3902a65392617c23d0c1e1a9c2ff84810a0a03cc80d4a9d953a10a42138da6953b46fc6da44e588b2139454e82d10b32165c6138329225e212c3dc95b3078d2a762cb81ed2726181c35385ff0b3619fc21989471ec60fb428284c30662406a272c45903da13849c985970b36139454e892b08660fb426190bb10352a76270939303da181c2ff84ad0cfe2a7403b902110352a7601d88231035251e2cb859b257924ae6d585b51a51206e66c85b519f513960f684e51ec601cc85d8cea89cb0cc49c9845903da00ec35385970b3613941f685d508d2130c86145d58c0e17fc33f882319d513960f683e70abe367a22cc1ed09c24e4c34d86a70b2e16642cd8065008e012c4bf896b07da0ee436d852b20f2251c2b6892a87732a746e142658d361aa40f683b9086a1a842cc95550472151c87382650b3a165c0fe930d061213849c98dc31af634cc6d185b52b650ee6698826584721b6c2ce859703fa4c3418481e903da0f7427093930c0e17fc2cc833304ca0ee44c18c2b16aa3094abc8433085619fc8de82e1163208042c68d28877318743578f65225d09962ce8597047207f4986830903da13849c9859912ee309c61495792ad210ac6b68d7683db07b418481ed06160ee436d859708b213849c990bf04ca1a9c2838beb12e2175440d877509c925c621184291b2113962728c85263e34b42738c8689cb343498f8d2488b307b4185845889c316642ce929288b30ee439086a707721b6c28382651a22158c965860f0bfe547a1dcc1ed272617fc303867d2aa219ec07d823d0d3625c42cb90b502d2345485741eda7261a6c64c86df08b20c340f680370e42326413293930b3216741988213217e13842729573185e260c6158b552b4e080458c8a2105c20dac1dc4c2f8c2217fc1b683b9052e5374ac844e58b2e55a461444e19ad6342468e84230b424c7c178d4cf0ba907b626f8721193209942cb85991a9a108c6878c2f1a1235c411385a109c213946138b531852175437f86bd103620fc3ba82f103d9343e26f845902c21c846874d4d88b205843908d6b1a1f184435491ed2b1d11663548459062d321668784e7190911663538c990a0e1c8413293930c1e165c2ff85990b3a3ff411c81fd08b219e45fd82e125d211fc6a68bed166a) (ReplayFast.packedGroup 6 0x6d46734781a1ce36322d2c0ff198a040c0828c8f195a00dc02390d68407087c190820283df181c30881ef059e2a7416541ef98e235fc0f6807f01ba066c0f7874b0f0200342cc859d042e34942d28cad02020c8c6478203043e086c6ac830d1a1916966388d7f03da03fc04d80470b4a331486b8103006e323a2d2c0471afe1a6c3038719019a169440dc38b11711696ad58385053b0e2c56a426583da16642cd840d1b1a123c56b839715c907b62cc859d05360a9c0f641ef8b32167405e933b053607b610b8d24819b09940f78387019a07bc1be9039147503360f7837d0c0e18442cc80cd1ffa0b1c1709598819b07b43549529053a09940f7837d0c0e18442ff859d0b360c542d2912d06fe0edc48782e105960a4c066802b024e4bd45d345a583da1aa418a8311053a07bc1be86070c2216940248a9d05962e141ad837a8b4b07b4354831506220a740f7837d0c0e184416382cf008a16921dbc38906fe295214ec72104ca07bc14e831d077634cc54e8d4e853b1c840f68d6285331a6c37086e302c65502132c3b703de0df43038611053a2a7414c8ae3059e23c40f682e12b320994acc86a9062a1aa42d2cb8510560dea1dbc29d076e19d414e930d2b3207b43548cff25f20c521dbc2f103de07b46b083b72b62370a178c1ed0d36173c39086e0853b181c2cc81ef0b3a0df4308829915c60b1c109807500e255640f681ef0b32181c1be861105322b8c163859d042601d403883bb25f90a6647788f103de0df430886a924360e341ad95ab149507be0f6869b0c0e17fc14e81ef05e233fc371958512c907be14e81ef0bfe0d74384829916a90bc614e8d7b03de0bc45aa81ef0bfe0a7438395510b2e2d4c0f6869b0d521b8c4308d970b4a2c9c1ef8b3509fa0c522d2c1ed0d360a7437185ff0e0e169411f85e710c219dcaa886a9185e30aa2d2c29d10350bc62cb81ef16a60b444db429d853a19d4495811b03de273430885ff0b2e2d4c44b8b55053a173c178835d077e211c40685a503d22454149809b10921dc40cc492b83de165c5a9889716aa0a742e781ed0d5220f248ac1ef11e2165c5a9889716aa0a742e782f106ba0efc423880d0b4a07a40f686a9152e0c5430886070cea0d4c48a82d515c60b245c2837b276630b452549158b2e07bc5a9889716aa0bc41ae89b6912f0a74986867503de2a5c17887051a920b54571837512f90bc614e81ef0b2e07b4354859d05e22d5498686fbaa660c42178c5cf0b2e2d4ca7981e904c90a760f7872116a2165c0f78b5316aa1abc30e869b03da1b9429886fb1092212c39587b9139a0dbc30385ff0b1e50741e2429986de2732132c1ed0d520c420f7c1ef12ea099448a41ef853a24ac132829903dd09964ba81ef053a24ac13281ed0d3617fc370805d047e179c17888d518fe33fa178c5ff00ba0bc464280612ad6225a642c5ff153a55c434d81ed0dc21b8caa886a9248630be0b183149857183c2ff928308fe4d1c0554a9d8b321674118821285e30bc40248c2a92eb0a740f789750b2e09944958a9d0d3607b433a86e50b32167417182132aa207b43549529062a49ec6159165063530ae3038611074642c41784a9d85a20d7458a8b19136f417c1df4975853a07bcaa8892b03da1a6c35486750dca0c54ab78299053a07bcaa882650b2e2c541d68d891a1616846bf429985c20dea0f7c1ed0c0e1a9c30886a90b3a166c4db907f2a5207bc54e8299075e25d416480c7038206ec06681c319f600ac08c81252a8125d62cc859d04260d4c038807503b233ea14cc29d136e1844303907f0d5207b4a9482f103de2a741a381d319fe33ec66e8cdb19761b5c33983530bce08a46798cef19b2039c21280410642327c8b28c81005e0a6426f8f63257d07be35481ed2a52184430389b720fe24ac14e826503de0bc44ba835b0d36173c0f686e50c0e17fc33f84390d521a842cc81d319ba336c77e8cbb065a2e9c2a3854f028a439c64f8ceb25920c8420e8cd91ffa0afc66a8c2b18ca00c406f915326292e9e2ae8cf692eb0d1c0e98ce285e31aa468941ef853a24ac4db86a903da54a45d38c2f05e207bc0a486110bfe0cb466e837b2a8a0762178c5cf03da1a6c16c92ea83df1aa40f69529185e2e9c0f742d9aade1b920f7c5cf03da1a6c30885ff0dca55bc0f7837b25ea0a4a0f7c5cf0b2e3bc4ad78cdb19aa339c4ba842305e207bc16c91ba985f07b43548ba7062930b6187916518561efcac180eb059930ae30386110b321674164821300e201d40e78cbb184f327c0ce8c64974f1844303907f0d4e1aa42cc859d0b363ff418782c9058e0ebc06681c3038246ca5c2c0370b3a166c047810900552b4ea1c93ff132d2a763038611058e0d4c6c449b784ca24ac58c8597162a0a741ae81ed0d36181c2ff859d153a26dca99867f095a0efc424872b0dca14c42c78b12936f099414e8a9d136e2a344958b190b32167410b835d03da1aa418a811b15a62e145d38d3d1a320ecc0dc832119492e9e54689b702362e140af8597162a181c2ff83bf10921dc40ec80f90cfe06642e7826729e52e162cb8b15077e21243b88cdb19aa099c0cc4ad3951a07b4abf92f519b92a7654e837305392a76132892b1632165c58a861d0d5e0a741ae8aeb05de445c4db8175161924ae390892a92fb0b4430386110b2e)) (q (ReplayFast.packedGroup 6 0x323c6538947176632a438f8bb90199168e35785a29773003401d8bb88b4718742d14bb98b322edc31e86b50b2e2ed448e872103a62ee4ad5861d0d5e54545ac4ca99b5a16346db4ca7994e143c2888cae994f367428a8cb4991f05648c54c87816a003434d86070c1e1a9c2cc8c7f094e33bc2df848d19d633dc4308cf325b614942878bb2990b165c2cd808908ea45149c04ad5808e043c56a4c7f928e33da638c69b047e19d463f80612129313635385970b3610dcac6938a896717442594c2f8e0a1572616c7050abd306e00681091836140467b8265170b183c0848c1b0a0202d43038599094e16fc5938b8498373d8c03b812a970b55bc353869b0b3216fc29281090076165c2ff859d0b3636c46cf850f176e247481e93c107da01e421b8dbb0b6a084c6974b5583620742593c48d091e366a51dc76d02f525f609987670fe215024bac105026522ee19188ba905701148b44805820e40f23f3d40720011de627e855c8eeb11bc9bd400d801a364a35dc0f508de01f6059930d0abd003603e800d191e339c132c15f218907b60228b84823b16642cd86ba814311bc2ad407d99ce04746c7800d191e1a6c303860f0d4e16642cd815f03a607640cd807301d601f463884a7198a123420680a11b1a14bc6568515176504766c7800d191e1634673811d1b2102866c7800d191e00dc303860f008e4c3c0d88c71094e1234530407d801a323c6c7803702da04746c881ed01421f9c3a3875d0eea32b4023810704ca40f4043807d18e203846bc4775820a30ba132c15f006e011c08390d703df06dc9ae41ed801a323c30885ff02aa3564186830b1a1a35ac0f68c4d052e064413489a683db003497a8c8e823b183c2ff84fd246215742ad801f261a11fc8a690008143363c0068c8f084a15045aa80a1020e32b2050c00d191e00dc303860f0b32166c2868b550a1e32b46c680472752104ca6c903c801b339c08e8d4104ca35640f6800d189a03c408e8d4104ca35640a885990b3a074c0cd81b5037206ec6628cad18e2040c5aa81330ec607643a6807504264a6c692400d814200340c68cc519ce07bc178c1b503a507be132811d1a8235640f6c3bb1afd0476132882b1ab102861328d59023608a41128d4112563432006c1ed1b1e09946ac8151001a32b4080811d0eb202843bc88048143040401f8d8f04ca35640a8802f0b32166c3a987590eba41d420a92e908323634207850d026a0c841a98d24801b07b46c782651ab2054408d802f008e07bc178875912ea25f4638803d0e621dd40508d0d264e047466280ff001a07ac56a8c4d04ce28ec6a04ad58b3a166c01a8c1a814307b46c78975005e07bc1328d5902a225f4638803d0e621cfc1788759008e046c30385970bfe16742cd80391256047407f8007020600ac6628089189a028412f95330cfd25f61788759008e09946ac8151264e047466280ff15aa4c3a4bac2651ab2039c6a0882b92fa339a178c1ed1b1e1de4178880581ce03844158d4118e234943ebc2310f030acc40f42f1805e07b46c781ef04ca35640a8907500823494132811b0d5216647fe831483df1054212841912ea36420f6c2651ab2054408d802f0d520bc40f68cc502060c5408e892b0eb235040f78c71007a037c83a8ce701f207640b381590f0107be132811b0d520c544958d411ab20eec4028ce683db099408d86a9062a339c5938c4d190a09946ac8151190e31c43eb81b51afe07b40f747d7990e31c413286a902360c4c4958ce71ab2326465681ab0fae0c7c6168d7e993303e4ab64c8784ca1aa408d8313125600e46738d5902a2011404781b3261e40f465680ff16aa04748ee8753035a1d746bf8c2d026932161328d5901c625f46a042f1845a08a41784c2d868e00e430386110b323ff46928321195a011c98782c90755099667390c704c92c9e9768d9295ab01a40de813e92e30adc99749158cee19e485a42f19a8219dc6ca426599ce42ec48a8d4109c234946168d7f0c0e184416389710eea20ac39f869b0c1e17fc039806700be03c4075914d189a31c4593807f014206346c98cc503a656ac2af8ad50e32129c13282f11b2930b608d8c2d00ce017c07880eb2aae074a616c16509c2349448a8d41043a25c43ba882b008230b40179405039e33140dc81bb195a31c40a59153253530ae0b29404964f165c2ce825f04ce47446864915a17a339a415cd8f0b2e167407380e101ca35046388c4d17f620ac48a8d0c92e313844b84781882a1a6c35486a10b321e046c849719a4a25c4656814b185601040178c85164d1e0620d92c70f01321606d8731185a03e46734c2d985a363a593c971195a052c080875f185e066c5934c2f96aa04ca616c42525d21b746c849718c0e17fc4b88c2d15aa19fa616d0c719cd25c66cb815b1a4a010401786d912e2365436d82211b22054c3988c2d0cf2363a616c0e501c2339c6268c71036e400a615c22115aa36525aac50d0b32166c28885151b224d846c64b279ffe339a572c04104421cc256ac6d91b2d07be638819b03de53fc8ff811c94771aa419489b792560c524bec97d06521a6c93d86e492fb19d46cb497192e219d46ca4971882a25c420e8975aaea3632495c6a92aa20c4a402c8051afd245612f8c02912f0a1c3df482b810e4a3a2d2c087015507be04d81ef0b4a) (q (ReplayFast.packedGroup 6 0x324c3078607016a12942cc859d0fb620942ea89ec8fb700bc6d5803d016a351497f822b196a31c46d381530e6a1d0466287db260e32c407f81b9220533162cb859b09be0fc46d4845308ea17046284c7182ca183c2cb85ff0b3610d44308c712aa932d66d5822b0c1e165c2ff859b18b610d4430955502ce31c61f684df09021f6c07892d51961316e34d86e481831a9c2cb859b0866251c07c8f6307da114c06091e10336316ca29850498b7057c06085970b3610cc1f6845323c2066c68f4b5582b203e45aa47db829653ba060cb59128e3152051c3f50146037406f80c116b219dc62040a38b2e166c21b83ed08a60fd405187410e961704060894701f22d6433b8c410fb6030c52ec19b01651f6e14d82a12ab630f2060c5970b3610dc1f680b50c0e183c3ed40a38b2e166c21b83ed08a60fd405a86070c1e028c0cd91e101821f6e2528c5108ea1f6c43387bd047e08d452e8d45054234a2060cb590ce6316a051c3f5016a32d463880a300fe29744a380f90165028e05a83f518e232d42cb859b086e0fb4229938b0d3603043a4873f0146297407c86731ffe3eac0eb4a5d8b2e166c21b83ed0c0e183c30884a518a211d443387db135e29743de4c71886e00ec6384cb5886e00ec14d955b196a34a41508c711a8932d614d955b16b219dc65a802d187a0a846204cb5998a03e414d955b007a34646638d1b045232d4a298d2c998f03e47ff4cc581f200f41508677198a3ffc69b4cc5843e32d4a298d46996b106c9a7473d8b2e166c6778433128e2d647b183ed1872114c016807f01ba028c8f087410e7a066c3a380c1053632d4aad8cd9054219dc66d4cb58eae1eec26f803d19f6107465a8cf32ade320469d8c9f198a33740a8822d0e6933162708cfb083a0fd427283ff0a1a49b265ac41d007a1a9c29893370a0a33741868cd5044e4c5c8b28c9e970b0fd402b80b50c0e183c25684a5170a003467b83f50b2e166c4f58cb50b9e10dc65c8cbf8b4627ba65ac59913da181c2ff84e5153a19fa5c2c00d170a01f6078807d195f1f6c0ec4ca988ea327698083ec970b003402b860f07ea181c05a84ad094a32745c288610d361a9c2928c8f13cb329c4f24b858c1e17fc2408b851909327630783f50c0e02d425684a5001a219c01d85ff21ae32746548481190932a600683f50c1e181c05a84ad094a219c01d90d7193a1a6c35388611952333429289e713ca06942bd898b019a555c38c4ca9801a21841fa869b0d4e149428789e4993b0fd434d86a70b2e166cab781070a56279464e85011ec60fc44f189e920c6114c299819b23c2314a64ecdb10a2632da642c6a70b2e166c1f883ed086a141252ec235059112ce07882cc81671f6c0e74057801a297402b8cbb096602cc67b4c1b8c3a1abc82640b396b2181c2cb859b10c24b9423a8c4d19020fb40c7807319be02cc141934c896732ec34d85970b3630e483581912ade33dc66f850106164e2c372405794ba003402b8c1b0966311e2808f6300e64bda259c00d016a306c64284b30c1e184404c803b0d361a9c35486a1188e0464872944b191701840ec4c47816a00ec0238159188e306c645860f128e181c64284a510c21a6c30886a90b2e166c8d2819b2aae0d6c38c80cd03b201cc1f68cb908a60dec12f8c9d164e477a64ecc5318a216345ff4c8b990a218434d86a70a49311e645818f031a311a645cc330322322a642c947176f181c30785990ea112ce61b80dd005a003460d894719922184666803d016a00ec34d86070c1e1a9c35486a1094a331c24584b3176e14ac8728dc519392ede663860f001a251c30384a50076011c86b8bb7027a074a5dbc00d128e33244308ccd0a1e16345d944b3998e251c6648861199a109434d86a70b2e16642cd850107e24e2c97d845319a614ac64e814f0a262ed42598bb698371f6c90a860f0b2e17fc2cd83ed090203e44b286a71ec614142ff860f0b2e166c1f6826509011f6e01d86a70b2e166c03b807500c201bc0b38f63299a0fb209cc6110c1e026401d869b0d4e1aa435085970bfe16642ce859b009610ac42190d707da120425d813903a204f47f3956f21c904e60b3813880af02d400686070c1e16645ac80570ea3129c2df405794ba00345ac8c1b0b2e166c654956f25ca333c3a884531b3e36a400685970b360fc426f81a500061d2c3f58db10a1e163402b47518d4e1a6c29287511b3636746428fd526c51d466d481a500061d443ed93631b6132a60068b5901e232a44b286a70b2e166c28283f108a636c466781a51b3e36a49b18fd5000532a6006807d81e211d403e4c8581c2470c99a819b275232da60dc5970b36321460d8b5908ea36a2642c599090e16fc2458c8508ea367a643d0bb0dc932162cb859b18370fb403b92f296b3165c2cd84332aed297605a800d0c0e183c2cc8c1b190e32a40448f5f094e16fc593869b19522b543538599001a181c30780b501123d7c25385bf0a5e321401d8a5d1b3e145465b4a5d8c0e183c05a84a70d36247464a8da9196e06ac4148a5d0ec606d4ad5874d0e3236145ac937707320332654c00d0c1e1a9c2cb85ff0b3632a4aa68f6307da14149048480995b033434d86a70b3216fc2978bbb17032e045ff4ca9816a0034303860f0b32251c25385bf164e2ee600688610b3216fc353869b0a4a) (ReplayFast.packedGroup 6 0x7b461b81050e620f9c29780b303a203340dd87188e6307b40d08c368b47013c02880db06461df21f3c04f00a60f9a270c5990b363d9a1f3c3e7026512c61e583f887e31e0c09843e78ec61f2c1fc4353883a41d216ccfdf26110b2e076897080af138402b40c198760c3462240a5808e201203ec425096242e429d405780860104693400d801a029402b807d01d632ba03ec0a500ae01f4006869b10c203ac6434057801a015c052807d01820b2c2cb859b1952015c00680a500fa0b2c4a38c7506a6317c303860f0b3230c40c68c63094e2ee42df848918e50306165894710c20d4c62f803b0d4e165c2cd93011ec60fb426f927505b231b40e9819b018205640b28c6118d60c7c73540c18c0e17fc06042cb86a60b2c0ec86a700ee059c2828f6286a755bc623881d0597165c2cd807316b101f6052800d0b2e166c21b938b07da01f42808a5d25ed04e608292d280fb003402b807d014a04e436b84370cea31a436c8c6b0b2e166c9c585cf0076181c3538611189a141465c82d918da0b2caad8c67053e0c7457085a315bd0b660e981b9036a555c3a88c8a8273003421b85970b360fb4052803b0c1e17fc075813905b20d4c4308167090227ac0eb4353801a029409c869b0c0e183c1f39149037606dc38c835287cf003403e80a5027210dc07580450076181c307807b0e3e05641a9c7db094232b216cc045086e165c2cd83ed271600ec30785ff0b3a14042408087024e00aa09cc67300f9029603e8057001a319409c86750db231fc006807d00ae319416c8c8119ba0544677802f0b2e166c09c843707da114c9c584df19b6039c11486d719e631342128c3913ca0d4c66c80410e621cfc3aa80a5000e048216cc59b0b2e04e43c0938a827331fc67d82d919aa089c0188045007616642ce8cef084e04e4ab78cf307ce336c57280e707e21ddc98b8c9f020e40f404395832526300c66c43f183da32ec3a08cf70b2e166c28092e507e230e4229808126490f9e09c859b19de0f9c0728c390b2e4b9467b43e785b233543eb8cd903b603b409c956f19e607b467d8cef084e089c018804500761844354859d0b360f9c61c8087005603fc0838c9f029e48bc191832119c6337415b830b25ba0d6438f91ce87cf33640208cfb19de109c66a82270062165c2cd83e70e661e145c28cdd15e6026c66c8cfb044e183c2cb85ff0902140429192fb09ca478c64f4b8599f6109c66a822719b2010401883e70e661e1404d81db0c2208f480d842b19d648945c2829b06164a1417543e7aade33cc0aa814f19ba327c11e901b170a0f9c97d4b858b2e166c579c3f10f03140467b413999f633bc2138c81027230e407288250f0205440a98cdd29f233ca3c0c2d919aa1f5c66c81db008233ec11380310076165c2cd87310e7e1d545798cbb26ce1e048f54af38fae336407680450b3a166c047930f0056327c07f922f064625c4671478189be114c1f844758d4e1aa408c94fd062d04e609c935085b333ec022860f0bfe31fc23a8cdd045a1e0416c8c81125632140178151090203a45728cf32aaa10d46778cdb01ce33ec213803b0b32151c2a7884300f633ac117804309ca174a572c69b0a621b9216cc4750d360b623c0c4750d362184372447599f631fc67785970b3a08e418681fd061232045798cf302a633dc3c0847526a11e060178cdf04be109c30885ff18720a54072819323e62b943c08cd895e7011401d860f0b2e17fc2cd843510c205a41f69563090101f602b807d19fd27962cb859d04be54ccac1407d801a00ec34d89e515e62e1421b807c970b279485a4b5994ba0fb2579c00d128e36fa52ec60f0bfe49f24f5c59d0b36011404389ea93cb059c86288612ade321401d860f0bfe279424049eb90ce00aa4f2c0f102ce16742cd8c7d008a021c01581d110cf1a9c35481b7036604623edc0eb0d361a9c2cc88430a5206dcab645d5a1561b8203ec6e302ca567402f81d880af003402b807d001a17549808f628bab00342ea87da903b1a6c64347db8b32121c2df8b268ea31a6c35386a90d42017c07890e48bab0034132894701f2175239ec14b23b9175635389650a091746243857328f502ce243857317fd028e2478c4e80fb166424385bf091e33aa02bc057001a028c03e8ceb016616642df80b50b83181c30784a6827311d467b40b38b2e166c675842b07da114c29186a7128e2d6461c91e10356066c64f957522ca141203ec00d0b2e166c03e8433128e03e45ac83ed08a602cc6278a5d23c102ce21985990b7e210c7b18b5901f2251c05a80b3027206c42a392c680fb02d400686070c1e16643a880b50c0e183c2cb84a513d6183c30380b5094a003403e86a70b8217440ac8167103a27922e8c00d086e219c2e787bd2b2e32fa2e0c0b50c0e184411f82351a86349c16482a1135d01f630385ff00fa057c060d0210cfd01f603e80b5176e32446d085970b363274627802f0182109c3078607016a1294070803d0b2e17fc2cc84530902170443089ed13d61d046ce85d102a61cd2060c0b50c0e183c2cc87511b35028e02b80b5001a00ec34d86070c1e17fc1fa8b850e7a028c06084a50baa55bc43386e50cfe4c0441145d5814603046d5841d0c1e0fd430380b5094a18442cc87db1b02209454e85d51a520b3c1538af2904b181c2ff867e8fb7)))) (q (q (ReplayFast.packedGroup 6 0x110c31e82630e5d228e108842b223e212c3dc836d0d720e2c2f682ed1e6e54a2434c2110856226c1c5894911621ac43ee889d1dee0d744348c1b0c9e22a4457857f0af654ec4518409114d25be30e86b107be4ff23eec6b906c61f724a4c731113a226c45482ef042218c445686b308560e2c35c84cb0d2e0d8442e49478d8a154249ec63112391586108891707be22c426f80350076158443c493b8c4e41f2498c83f100d24b60ff82ac923b00ec455896e90d300ec4558868922b1b0c2ed86de91171abc853421188560844445803b006e4c7449e893b0ad210aa445c42b0ade15ec4a448898af6238a437c2ad115d21a686888ac90cf1ae47f748618e0a380a215c42b171e20ae4ad803b006e4c744a2856512d1207e3119504903b398c6f2818d1d8d20160d08e128fb71aac28447838d56141a2d2cebf23323a4a215c5a50855171e358945c8b4b171c2d2806900ce21a444481cf002a004c496818302e21f6c2ae871b1d9916960348067002a004c0ec85a50b8e060c3ed87830ab91f6e01b80350fad16962d285c787521a122d2c5a510de15ac42d45a590d61b040348067006e07643ed88050aba1c6c48587130b8e23e42d2888a900b00dc01d87808fb721ac034806703b200dc01a8015002601b42a8944f03061e0c2ae87d79cca50c476447838e3643c23c0cf27282a39922d2c16f0b4a37823bfc2fd0e111df631d8292885723bc49b806900ce00e401d842b0e42260435895891156420c4b9890d05e654a40ec855d0db21cce77a8f32885723bc49b8733130221ec31c88b512b618c44b98035007610ac48c809f0ea30f7c702442b8c7222d4034806700d601b431b896924e215942b58567121a567c4a28895085624a2399c8ef126e01a40338035007601ac03686b1082625cc3999083223e2434423883f05e61f44832952910f6256c19484ed20d2246444a93b302da4fe43a0d45b12511cce30e86b111de22d423a890d2b3e0bbc1b1911710f605d44ad473186ea3bda2e3c015002606222d2cec709ce39422d1c9010c622422289c8e90c6223b223ac3731ded10ae123944f06be00d401d940928b62462209c03b1155084649685691261035e21594d28127035c01180210122024c80c821108190f9e0be82fb27650c6e24c831b01ae171c22580910c310c6e077842d09324c8c2064205805a00f496741d7a04a45fc10740b387220e0c575409d89e61ab2028c9dd13ae013e2b489d4809b09d48934011809a004464f804f006a036c34d90bb03b2074c4b2815f2af627ac371867500a101360088c9f01b625940088c9f01b62072008c01101b6259404e804d2af50276008804f01b602cc85d809c816700341ee860f0bfe11ec9a88da901c231e204ec09d0022036c00683dd0d4e02cc060c9650a0d02ce059859d009e165c5fd809d01731aa418a40b3809e01443df930d0ab90276060801080a34bfc63480e11a89013600880db2175004602786110d52165c2ce83e71976041405983e7197604140eb8cbb009e00d406d800d07ba165c2ce809d18ca309c06f808319b62fec33b8cd52b5e2a74008804b023a10b496381c521560c6c5244011801a33ac1e58cfb009a01440198cd909ca076c00887250f9e1dfc99880b904090f9e02783e7053233ba1f3c04f0b2e167407080e718ca336c04e81ed17f611d214cd2ed19ed075e027801f240a33da059ccef01c2039c6328cdb010e1efc5fd85a504be0d6466a87d719b2076c60187730b46338c15b80a3971e0eb204ec0350b3a166c415404f809e038c05181d7258e047414c8d43194a038c6a38513001a0f2c06e8c6919b6036c34d8607013a07b40af8cc103a204140cd81bb01660f9a04ec0e301ba31a466d80db001a0f7435385071912557c4f9818d013a330424f81b3090e43ca14cc1d7014624520ebc0a3009e038c06e80e501b61aa46778cb118ea35143eb8d290826356c19081d702be26da0ebcda719621a6c30386a70c221aa40eb81bb036614a438c82991b01104e3eb8d291b4e32c434d86070d4e184435481652b0e075c6c081b3064614a438c829986b6144458d83850199028e02780a301ca33bc071927b1a89028e06d8965009e038c66d867919fd013e051804f189e30d461c869b0d4e16642cd84130a520a64217840d0e6230c406f927b18811cc60258c390d36181c30886a90b3a166c0dd81b310ce033c0688c4906b61c640158e5f0199104e34d86070c1e1aa435085990b36047420990e718a2129c8338079085e06ec40f8c53189230f4288858d06462ce214ccc390183057c06d81d88147013c6278c3901b61a6c35380a328a614a2051c69b0d521a842cc906321cd013e61a800d0d361a9c1fa83cb018230cc08085150a5e028c14c804f186206ac24783e6809f145400683cb1872013c02980db24aa43cc24383e707f206b43e78c490ece0afc09a8c3d06423ffc62242998146145400683cb186e06841f38a6f0ace29b2051c515001a0f2c1fa8c390d36181c0cd83e7014630c40dd80b38e3202cc06640c1986a145400683cb186a030462880e1186207b461b8105091206841f340c181b61cc461880df188219dc62c8c31006e0fd4006869b0c0e183c3538597091e14bc2558bb5123a168406083290cf20a62398cc3902be00341e583f5186a036c34d86070d4e) (ReplayFast.packedGroup 6 0x13242e58069002a04fc03381cf002600640698035002e2264342805d068e18b46e88841117e06746ea4017899200dc01c8fe506e6019c03481cf00d6006400b820f006a0b54437889b04021a146ec8e55068e063475c45cb8032220c16a887e899301a438b8067006e00e47f2801906e61244035806d0992216c42e918910bd13260338069006e00e47f281cf00320dccac080150026060c26444918922084400c8037006a00e44c088d10b96245c2f586311fca0dcc45888790c4e091416a809f288230fc6218789295a249c31986c11e1518ce24885cb122e18c401b80391fca0dcc4588879013e006446882d50bd601a40338035039e376a318c491121217ac01a80390c620d741af828f116118c63188491121223b40358019002e083c4688513055a25e2318c49100322344108898105aa18c445845eb8bd6124410889810c6318bc02e45eb803256022e5c49104222604316805d89221c7c02e45b186fe51fa289c249219912465c78490899300dc01a8e5689231c841088491105624da248c21112b6084401a803b092224643a082110ace25a2248c4cb042225a431889730d66187c1ef84430922173c876858d101d12461088969088618c44b98565128a1b142b3892907be187c26586b30dbe14c427487e30c5619343e8926086831bbc1a0443f831a3b5a108c21109920e3c21f82450c8a0b54248949310aa1e54154851310b21ee444f84748a2707fc1568979040223b2248c2110d7223b435a86b9087e097c00c862b0e424994475443f887e084423a88b127ea18bc168930309220944484449188ea13243228211003200dc00b803900d60e6418c820f11da0ca415686b90f4225e223ac62b261510fe264864504220d7421f88b108ea092493588ec88eb084423a8908887f0d74264864506f20dd444e824924d6226a131c3990e5d084628980190826098c10886331131084628982110826098c3118645092222b4480824506ce10fa248c5130422104c13186230d5e124444e83630e19124635785cb09220dc443244918d5e172c1df883f03aa415446b426385e654a4194803700723f941ae801904c6233440d849084c70bcca948329006e00e47f2835d0422098c4568875105a027c343940084c70e3c32282f32a520ca401b80391fca0d7437b82110c46098c3578c1b21b6446c16a86b7114a22bc93b88a68a2700dc01c851306e63f92289c03b226e18bc108862304c6006428985b1117a2404322838f0d5e446c35c88d68b6300ec89b82110c46006472f872f119a4e6c45c45138df200dc01c803b06ba526418c86ab00ba1b6c283836311ed132600c88c70ad2232a215c6492a7508462648019007200ec21585b10a2622fc48988a1071e1abc30e821106ba0dcc8e088f284233bdc108836311e5144e01c803b085616c437c80350e62144c9fa93f728b20172289c35d06e6144c2f885eb0c3a240493588e88a2700d401d945b0032144c34b82490efd1cc601a803b28b6345a397c2491029132613184c90826189400c803700721cbc7f282f306ba54a41948731117e244c16a838f21b51cc600c80350076516c398877f918215fc4634731806e00ec98e8701107e075482a888911c11cbe01a803b0e5e23cca2d85128e5f18941b382470d2f52dc34b443f873210fa34bc019006a00ec45f8e5f28b610fc32188c08c67233445e88b90d5e525a2d1c367087d144e47a857f11f1132648885f7126a1abc00c88c306da0b541c785cb21b623dc19482f32a51098e13186b1003222e41c7806b002e083c01d88ab055a23a44a788ea885718b431788a084c71ae4358801904c610ac45e91a910c910ae1c5806b0032005c10786b90d6200dc01c8fe506ba1bfc41f81d52926412c15688ce84c71ac43ee4019a1a20062108c03700724fd418c82d10652436a00cc8690422006435986b104c6168c398891c84c7098c21585130422137c034806d2972190c31e891d127a248c4b687210bb61b0c7f885510dbd098e1ae835f1dee168a00cc8690856098c179879f00320dac1af8864803321a413182ed05e6006431882110856132439786b9297240d448088510b224ee447c44c985da0bcc00c82110856190c31e8697099218cc47088db1fe223aa34bc2f30ac22412319c42b0d720bb4179801904221a5c2658561085618f44a845618d3e1c8431585db0efe1b8200cc019042210ac4768909124a0d7ca5c84c90c8618f44a189271fe225e2131c42b10d20064a4c872f0d720d74108826310f218c4398887510ca16441238fef099621aa131c42b10d254a4194949906ba0064397838b0d7200d401d82630ac2516c49386431f9e40d22fbc039007618cc2d845618ac22472131c42b042254a4194949906ba1cbc3da86310e6217dc480826311e51ed61c593a50f6917de215838b10c217dc4054861885623e42b488fc901710ac35c8211006a00ec12394b91fde190c265945b123d1cbe21588e30ad2239a131c03500760f7c04f88611c090066131836d0c4a084426f842b002a006447186b90716420ca36904d11f2190c4a886f705e6247c2cc86c30d5a3fc426e426388260db4312842b0af615fc13188e91282248c1c5904d1fe225b2131d11f107e211c3e888a3042210ac2bf88db0af623842c886250dda00d401d945b1fe2236447583df1016)) (q (ReplayFast.packedGroup 6 0x47dc99e441781ea10cc9b643fb882e0f2c245932d07f61f3c3a242b5856643aa140c1df056a012421b85ab202e0a0445293448427059c2a841e583ca084a1c9c39313992b865698a5495bf1c2c55e89e593ca2aea567c9fd0af6281a562cb010af62c1a55ecabd0ad215bc55a4abd9586159455c4a9d9ed6141a538cb6d0aca2dda52ec18d1cb92926076807a905f05dc4c8882f149d05de0bb92a313ad05de0b78177140d25f62b8897d150630042be8c0c864f0bbc35c832722a1288e8258be48fbf1acc3ef93da93d73f442ad49e58af62ada4dbc6030bfa011402584aa93034c7406b844e92fb25f4a488a7292fb160c89a49799bbe3c540c98e5c84d309a42d0894492e71b14a81497194462a640b8899c86830d941a0457192e215dc2b8856b17f125c64b88a7b0aca29c24b8c56f0ad229b24b6c6c528d61b7a4b4d321041d0c9635c8324929f2eec4a7495b8ba215a42bb8a5e92ab4d1c9a4818892a301e403a8550929f2e045d88c0c8683091c31383408eff0af484486188e831d043bf879092930bd40fe4945958a2e3c567856915790e961d2868492871ab428183dd00192506925910c927b549403a823924160c4a1aac2fb02fa0d5249bc1e906520c4249ac56713e124a61c586b906c60bbc41ec78723aa204641f92448f430db412391d2840f003c103479b8476090418a4799897e0b9406587a10d011dde2e7883c8e8f15bc2b48bf687df10dc1e983ee8013037c3cd87990eee1d1c40880090179249e12694d4924b0c4417a820e924703d413c80b7a67e02da48fc02d01c641d248ec14f12f924661ac92290d520bec46843f1820a06740bd4007843a48643a580bd000e00241f8491782c613fc9b54913838e473c0e24911846e0c42486c42d093246e234ac5db1f6e49e4a1086e10dbe10e40b48068867b1a5419e423f86ee41cc3f9823f05d603b446e490988ea1572482d41127f1203e0ba880e920708bc8d1490182ea27c247ec4bf258923e67ef935891ef111c94180ed10861292137c6270f1a1f4404f826e8fc31bbc3f048f58d9a21ba479c6c10dc523be313919291db0dd423a48eb8c6a09441b993dd03f643f498940158f1a0052474c15b037253ea473c215042e01e4014840c814b053c0a98e4e8027004c05248e5802642b2471c0132b552386009955691b7004cace48d98026550202ac01300a92006009880091af004c84c48d380265332468c01322e1233e009941a880f004c20348cd802642ca465c01323f1231e00990aa9187004c89548c1802644a245fc0131fcd22f6009916c9173004c8da48b580264372458c01321bd22be00990d6915b004c81f48a98026240a411c0131045229e0099050914b004c82148a380264162450c013201100ae009802a80f7004c03d489f8dee061244ec0130c5e492244dcffd0591226631481fc9113192ca2348838d4e4e34006487f8dea51f243dc0130d4a0bec17c825122e121e6353869d0d46471243ac0130872423a098c14d026113b635984ec88af1acc22b403b884a00ea2d6c5ad23b121be0b1920a90d70bcc8bb48698062548a279c6a309e5219637b91328ba31c2c2e843b787160eda430c4472a4d1fd635887f48cb303bc32c44b1882e12c2202c4d90809217e06e94fe90bb06cc92a485b82c2058c37340bb8dde02ea2f6c6b10bd9210632690068fff1ffc782478787164e92110c2210f0d20b61bf94c69057004c21e823f1205206e0d89164801706ac0a581010a2a002c96c403b8b1a00ea40acf25035e38b2407c3692135202e362926e8f6b1b24a10452b89a614aa3d7c4d30a8e14123d0c5fd0c0612923cfcde71e561154793452b8096011c2a386c50a551dfe83987f3097218b4223864d0b361664006938907ba1294a2d9283260a0b843df4741802641cc3f9823f0972193422388dd0942519407690090d4e1a6c2a589550a5116b6009864f1ffa1b0c2ed92a50b5a405a398c16309fa251c0b1920c81b31b3c91e40d5a112036406a84c50122193c874472f890e1744a3d856714f51c3600992a0813b058c04e920a80171d343e580bf00160fe2375c10126511a5e01680dd0e4d196624c80d48b9b4dec0568285267d113e26986c518b9083600986590d9210242e68f6f089e083482890dd027a14ba319cfad1c86122c7d846318d9e1d6a279c16309e6482a2fbc2a305423d6a2f7ce371c620a7c72145eb8d8a550a2eac023004e06222e5cf2507763c4a2d7c0ef24050f8621083e08aab037c0718dc889932a0c5238397149d12460df91048827053c099421186ea3f92069c7af211a1fec42585550bde1c02036d0651fd23f4a035c01300f642ac11f86e080d3004c07d8ff30ba9019e31485e30b5d0176a63909727ad00ee0a985110356150447288288073004c0238d34806f0c7c98440359f6237ec22a8fa880331ac487d93be80272e3c1088013082625ca009c49100260844486801911a64e74477401389221bac108801900d2019c01b8035007200ec035806d1fca0d741b9801311a622d4312824512b6017448c85f7215e164435782b1108e509c3a0405d806e00e47f28211002621ec2488373116a0064469835d002f51043c6884723190056423870080271c5c264803700723f941b9801900d2019c035806d0026217c16a885c802700dc01c8fe506e6) (q (ReplayFast.packedGroup 6 0x50a2d0c62d29ed127e381911e873b1bcc1ce8cf1131633e42ae84df09fa320c24f8ca1029604042d088050ad627ea402c5a1073a33c467c898b0de6157427e8c83093e3284080814b09be20142bb89fb90521d7c4e3c7550241201637a854717f116861ce86f319e233e42af86130c02262c2ae84fb08fe340437a86090dee14342b7856513da2fcc5388c19094e0da404389c719c1127e1ce8cf119f2262c379855d09f633a42af86130c0211fc68086f50c121bdc4fd849f0a1a15bc2b28bf312fa29c460c84a1094e21841b48087100a338436b9287200a33f460985a119ad127e4fd839d19e233e44c586f30aba13ec674855f08a6137c37a86130c121bdc4ff85690ace127c676851d17e629c42538175265632f24ffc39d19e2262c37a86130c1227fc5fc851d094233b42448bc493ff0e746788cf913161bcc2ae84fb19d2157c22984df0dea184c30486f70ae6127c676851d17e625f45b484a720ce070c57f839919c927ee1ce8cf113161bd4309860913da27fc50789fb0ae6147425089e693ff1bd41ce89ed19e2262c30986090ad2159c4f8954b140927b62b78565141d271e05589b09367114c9b349959052468469d439da60226544e389b313da0e7437a86a30c261824300867f0bb617a44be894f094223f44219147114127b634c86130c1219d43728823008a129c5f949b3932a1bd430986091366253a1cec995073a1bd430986090b1a253c4ff816713d927fe379855d1b6527b6a9e8550938f0e744ca86f50c2618242c6894f1b7226ce2538167133303ac0ec4995873a1bcc4cc89951b82157c2ae845309be14342c68db90a3a13ec6d28d990912127a4cac90120421bcc4ca89010d461a64a9b839d0c26182430089b3136219fc29285db11b216fc206914d138e1bcc2ac858d1b65271e2af909e93671824300867f0d461a6421e84310a4926c63048601135f1b5c33f49998d321a8c29486090c02266436b927b0cfd266635186990a5237044b286130c021bcc2ae855f09f645324cac6130c12129c07581d912031a8c34c815902ce14a2454c56b2a310e763518699132a240402281b7073a22a45f9439d932a24040d98ccb036e06ec6c186f50c26419c1ce899906fe2d240ba89cc93330e7465986f50d461bdc5918a7106460c7ca618d2b229635721cec6f70ad2266458e839d15cd26661cb839915b524064ca86130c121bdc2538999036206e46658d83135e24042b48b29072e2d6a480c6f50dee2f144808b5e935f26544cc81b91b061bd437b85670ae6269e5bb837f1691266635186990c2618242538bf32a6e22a62978529085e26642b385730dea2d2437b8b770c1218041bf8daf1b061b5c1d6867f05c622a24ccc6f70de626646fe8569165224a45ad4999932a1bd437b8bc516be26644808cca93331bd459686f716be06d41bf8d82932b1bd435186990c2618242b889990a5232cc0b3935d094e31dc4ad81ab132926660ac813f021e332c9ae86f50c2618242538c7712b606944cac72f14c5264e2ff860f08fd2636182809c9317163467a49858916000c91a84b091d3070c8b2484f860e1ab240cc1b9164223a2402c15d00a91c6e11694328dfb08c41074621a2ae00aa2ddc18f0322372a2b0cddd1cb5068e2d281a3033e384a003c2a1000d138e27181a51009138e70c81ab1d11002e20c8489001510fe38d9258860710fc6f8412fa61a0c0c02886f10d3e1c8409789c5134e21cc31584750ac2019c12390d305fa284c50887ad0f561b84310908b0b9e1bf44da84e313ee3eac50388d928920b943ea89e889c70bb4359915b0996281a097c12f0e4211d417e835d0ac20c0c02884e30b7620642b489cc903320642b48a1e9033019c40c85691355206631586f1048e434c3d6856914361884a2489f10aca28147a093b5216d16ee4e189a514161e9c50744e38ac2014434f84e3131e270c505906d11661c4c4fd89e70b7626ca271c47506ba0c0c033856100a21bc45c082ed09c6266c4e489c7048e1884459833b137a51243d644e388ea0d740288b810d3e0bb4271908d0676434c4cc87131309138e34f847505fa1b842e7835d0606019c2b080510de2138c4c98985132a188412390d30f5a51244c5950b0aca2632271c8190de241b4459871313323fdc3d6884f0af2138c4d1484f93da1bf44d744e3888a15e44ff884f136104be390819b03a6066c5c082f705e61a7c315847505fa1b8c3708acd09c63eac7a0856b033627ec4e1886d025e15b446c8e9313ce0eac17287d489c7158417a869f08ea0bf437082a50b9e066c17b86e3159a0c14181806700a20bb42b586f1138627d44d28a091416434c35987ad0f56456c406941309c6395472683211cb126262b489fa86070c0c23a405185e626244ed87210d3e41bc179805093130bcc4c489d6935b0f8c015498985e62e044dc8b8f13ba26244288729100e44bc4ce937d13b1262635c94810aee26b42b7898913a6513c02789dc97030bcc5c089b906fa0e2c34289dc97030df43428b80976b229423f4b85936626d42b289b097030dfc1c289cc90031c7c40046958d861a525b6c8a5206d2d660b280f90e19168e12385a296371894a9a4b01a2ba4152579c4d30a8a141a472c04511c9247608284251239140e355850295cb054c0aa8e588e8b13dc2ae45ab8b56) (ReplayFast.packedGroup 6 0x1ac48c18845107e1ecc0ea84e907ba22ac2ca83852096187c7f88ba08c3f2e241ef8bc68b2b515c5ab433997462df44b38bcb0c9a3fc461085930c7a1ad419c8c1d00ce18a42f181f90cfe12fc03d433989961acc1ef861f0fbe165427483390fc21f8a5cdcd8b17962d7435887dd16552e1e5cd8ff1170e0f7c5df4b9b97360f7c6074b9d96b63fc45b9904b163b0e2c58e4b758a8e15642b4854b0d8a2dd45e18957173a0e147f88c152096215c3958d8f0c0618a447e94511822236420283df1f8219b44db4d8f8c9a255c2988d8d0cfe12b42c74d8d8dae1f5446c4d8b8fe61b5c6c44c298afe302c5b786b10fba2d024dbc64d136219fc9ba8603136e033c25088cb21b12ea62658c2917521acc22183df0c3e444a6c4c62d290d356660c8c13173e35648c14d838986159c4af807a9b03159c60c4d7f8d8a0d7448dc64d1af6246c33e89b700f60cc43704d7b91fa180c3ea491b9236260c46c4d79978a2f4c5c58457179d35de24286809ae32e9431182b1108a1ecc27483dd07be22ac60f4d6d866201ea6b5c56712bd359e2b38b769ac3193c6ae4cc980ce22ac6b08cc89ac7011c0e24d618dba12a48b54d5da9da1a0426188d89ab718744a2491b8bc617a42e788d9215e544448d4d59a0763faa23cc479090103b602280ec88f3112423c4d559c963f1c7e5848b11f1354e0d28e229a9b343c5784d479c8a0a7c1518e3286070c0c7374d458c02184c23f4d439c4a3a540ce8ec292c7399c6f48ecd12c63a726a0c7050ac5258e414896326cd34f656d856915c5263e69a898e9a7734ec4f48581140d34ee2b5857513cd34d66998a170b06281a699c56b0aee283a397c72f1a6351ec4ad8a6290f71aa443d48e18376238266cc097031123f632688fc8d2b18ac34a47998c9e1e622d6c0490b591a5e01e8696947b086c8f1469186c61a424cbc14b2455191e0788cd88b5708ec2d544f38c9a539a226c69d09e51016226840480d310e403440bb8c8e02ea410c3871041263e4c789970ad22642454d47b12b622a21c6c387070228f2059c38d016534b63798d2b8a9653ea694c7bf04f61252693c043007a391a275c7010d6213aa692ce811dce0634703452fa79a148c26c852e9a4332442468ce891f338347438e4b1d6e23e44144d1d9ef23a9418f8f6091cf17144734d1b8946170486c4d19885e103268bc6f722e9344637b8d109a27510c6f34d118692238c3564d0f9a1e15cc2b48aee9a1f2c342b38af49a1b343468789f10ad2279a687c5670ae6283a686ca1713d215fc50343f181060fc2685c31f063a3a7a684c7471831340635286a9131933f656f8abd159525864b091c72aa6307a67ad30d0f7d33c61ee800d05860af42324ced8b36166430786072a110b7e5d28b990af62e5216ec2df05ba01ea4f6cced142e27b45024ced959e27b44c44c739cca31cc78d447b990a2634300861308f533ae08482f3031133a67088dc9031a3872673cec903423a6266cd2cd244d33066608fc299af0dec143831499a703840738e38923f107448f4ccd9d3a06ac7164ccb8efe20ea254c6dd061212a42fb4cc9a93a0f4c8fe86e0998f110c00c4cc582ce4252660c48f1c9132fe91f81c4988b3bbc743818d1c19276e7628c451cc126769f9899d06da276a65cc44726e1310631d8c41196b13ec23f494992923b4c4654cb3831a063c6fc4cb18c760a52657c32306423e42656ceb51d420c747544ca99c563b2c0ce8e9a943f287c7844ca5a30e157a650c0f300d531d614193d092d30afc4b445f78d5a0bf437040ed81da01aa2f0c5e100f517be2fb85ef18ea3dda649d43706f532467418e09031a3ba2003c14d000d07967fe81e506292a7e1b0836f06d62a7a644d52d0312071a642c5ff0c1e11ea641c949062526b645289ad07b5188694583550c4125264a4831898ff0d1c1bd4c7d9f0e31de1dd8f6c98eb0a9c7a44c518dea1d6c628940298e7063c7644c7191960c4a145c31306321aa414540078642001a636cf051e360ef478744e58b3233746758c9f19b2139428a8321167531ae0b191ec8b770bd418a44a9886a0f4c25445618ac216eca2a8e5094a70d841b78a5298d33c6c6f381911d91319e11b8a4898c73a64791819f1d9117de2fb85ee98c3049c4574c5f8bfe184414b4c5d8eb60d1ca574c5984ea0a1430c4c538bfe184414a4307860e0272628c3a70305313e0448109031102b675180ac989b17f4a554c499cca4f8c6f34c478dea500a208c42f08210a2613b8288988b06346f143fb801a13946328cef19d60fec61c4c4381124d02620c63b090130fe9a981ca85770edc51e838514950a2e14582ba987b180ca0f43db8056228c1ed4c3b82ba4d4a61bc02f006600b46e74c35805e00c40168dcc98670c7c1918f4c8b4b128c226840e834716940d18e1903523a22618c03d1c2d309e4658118824700bc0914a49808a2922101c04900f5076e0ed82028757403494e83aa98070c841974bf7846e08f418c4bbb86621b925dccbb901ca03846e34bb99bc603747134bb783e20c525c0cecd1c5a067474e4b6983fa0c52573c04501d201ea538c237047a0c5221bc437079e4792203c2f505ee232c20383da943f3c741de8f1293ff07947fe831693f70124465802b03be0c5a4c5c15302963a5a1a9c04306a52016372854f0a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce424f461f94ca0dde2bb8bd8867315242a3854b03f20c6c19c8b7b0ab6362c4ad947a867315242a3854b03f20c6c19c8377181629cc1c885d1107e07542c4904b177a3fc460445d186ba460a1bbc35d0aee29e48c1883f03aa174452f8ff1068729dc3fb904a867315242a3854b03f20c6c1ae85690b06132c2988a810afe298435891831b16211452c87b309d20f741ef88ab14f90c6e1bb835d063614c419c8a7b183230348c188490e56163c2ba84ad178a19346c58d390ab20d0c5cf43398a62132c19c8c2515061ac42c08bcd1b1635c2297c3dd11550ce62b584cb0a622a1c3589183108a1ecc27485670671127e2a3849f17b2160c533449f8a8e15a42bb8a6486ef29ac5f4856b17c10c6e31587210636127c1bb896b0f59127e4af87ab17890dde18d8b7b0ab6362c2b58a62868722ac60983df2a223c9c2e7945301d64dd219cc3dd14c622ac6c58a8508ae296a18dc48728f6159c2ba8a7a83f30ce42a5854703f20c6c1a18b7b0ab6362c1bb869117590dde31587211f6e2dec2ad83770dda15cc49982ab17b22cc45578be50fba1114327882115f10d0e2a3835d0686127c5f382ab175a2cc47f8903323561cca24fc5470ad22f7c5d58b2f1fe240cc6c58517171a207c42843438a8e15cc9c7431b86720dd40fc833906ba14c41a1831b093e14bc35886ff108a20fc3d981d50c3e13a434784cb29262ef48198b068c3f0f74455861f1fe240cc5928733871641548258b0e8a5f1bb45a78bcb18162e8c7f890330886308458883731592189c410449f867207e41a1835d0a5e460c41f81d50ad2127c7f890330a2e2d1469e8703871e412a28bc38b20aa412c584449f8d8a127c2158517203d14be6fe8ff120662c5c2b48b47182a2c2c1c5904b10aa1e548af837315810c6e1ae8d8b0636127c5e48b2b179618f435a838b0f2d127e1ae8dfd230620fc0ea8569178240bc594434383f20d7424386430686127c6fe86b10afe2e645a086b90716188c88d449f8ae607e21a1c33906e60ce418d81f906ba15cc2bf8c0b15762d0460486b1109907e619c854703f22fa45f0834306ea2fba1a1c6ef0a8e2cd42b38baf1fe240cc6c58bed15fa2e44221862310420dcc55941f986720dd40fc83391ff20d0c6128c0d179a2d447f890331b16308c5898ba50886188c41095a0868707e419c85470aba0dcc2a585470d8a15241ae8531203e131c28b8343224622ac6bc891b0dae101425692090e05101632693eb09410d0e298862d1b162f4c55586b12306127c42284ad0f6613a41ee93cf0e6507e619c837506723fe40fc8c0d088a0dcc5a88c250d8a0d74565901f05e6189428b8019085605b461193b3068507e619c85470d8a15240fc835d203e1f8c89188aa83f30ce41b981f886371b1421586490f6a0c6c28b8d1083f318b419c85470d8a15742a5854906ba407c28c8517080a019c2f181f91b0619fc909920f0f7e144e0e583470389101631685470aba1b14298852f1b021ac48c188490e56101436b858f095a4f3c33f44058aba3f1c2b38489093e2b0a1a1c82116250c6e31686f70d8a0ab421586490bb61ed428e85170cfe235c35684c306360d0c0e6433986722dec2a384050a261e4c5ec857f175a362c2ad479396f6151c2b9855b1b161a462b48baa8a27101419c862b0e423edc5bd85470a960d7434885130ab6362c49089e917922ef45ae87dd02ea18f426583850c9e503c578879306f22aa48af8b2a8a2718ac3908fb716f6156c3d4857f129630243ee864f160e0de41ae8abb05aa144c5a047dd8e4218ac6ae47a98afe2dba348c405067218ac3908fb716f6151c1ae85310ae6156c6c58691070a15a45e0904b10a2215c3d4872b0b1e12b4340864f15de438459446918ad22d6a202c33916f6151c2028be917c2156c2b38d8b175d101619c862b0e42152c202896b16fe303434887ad979a1eae3268d8d0cf91a4650b94250ffa0de48468acb21a62d42202c3390c561c847db8b7b0a8e1b14379854b080a156c6c58bd113e22f145af86ef09962cb4177882d0f56456c3598cc9179d10165bd87210c56156c6b38379080918fe22f8680880b3edc2b3895f182e2b0c5a4863f06fe434c3d6879522be358458643398672151c202837b26fa1f745f189f716c62f9c5ec81750d211f762a387dd0fc224a42b48b2e8fc3151c3efc56916c11f762a3856917bd1cce4d78680880b151c1ae8b6717de2f841bd89f926fa2fac1df883f1fd220b459a43398a9615241ae85311ff20dec9be87330fba10143ef833918162ef45b78c071fe20e1460d8c088fbf0d74298856916ea1ac48c18845107e1ecc0ea8b9d070a1c748258b8709d110161bd937d0a8e0d7439987dd28a215742a586c50a9214c43ef8d7f080a1b5c4db84ad24121c0c6128a17181a307c5d2896f23051c0e3818b9f294a304a381cba90e06460a3eecd8b0fbe2e6c2b48bc316b61ac43ee8b288fbf2f145af8bd313e2132c0ba80d30fca2cb2399c37b26fa151c2a5854906ba14c43f087330fc6285c5bf8c0d183e2e940ba87de8fc7159c6ac47e18ae630a2399c37b26fa0d743998c25142e2dfc6068c1f02ea111430e80188e670dec9be862f0aba14c46b585671832283c609910d10921cac2c784ad091211e490780a9050e3ca446c85230e650ce61ae84cb0672) (ReplayFast.packedGroup 6 0x2dd636d86dd241249ec3414ac58d562b125b3c5a5129d2d9693f862d19692d7e25286d70c152d1e9048b4696b70b7c04f8cfc800f037c0034b47a4f6259407585a5168b2e3c4a74b339a3a3de41c78b50965b1824595c613094d2ca61898b258d3e1b8258dc69d0dc12c5e76d8e73031a37d2584d29720e12bee36b8aef94f2428a567cc0d02ea2dfa2c2c93f0b0a25aa3b6c76d1d7e06b47444a359316398a519c6a72afa00324c9c00d07ba264a1c6c38d146a0dfc5194ac591860d6a560cc53109e0a3a4a1c6a90d4e250a53bca771e6108ee11d8c828bb31764a2d49b783c2553a338c43327910abe84486710cca0aba2d2c5a5136e4dd2305c6030c1619fa2d2c64d094e4dd42ed85a4957b446480a8482816702cc15d4ab19e063c82555c46f073a119a54fcc4d269929e6302860d0cfd29de2c68f2c8edb06840d38e9287e30fc43b6933482630c7c0984a6b914645040154957a68a255a531cac51625297e5678a16936f10c425149af97ae2fa42bd8bd88b9b03ec2e6499d81ea26749bd45cd8b9a31644ced12708e1258e25e84bf2035257e34c86e492af035c0fc49538d961ab249cc0f523cd24bea7a928e924318946ad491b8c0a0b222b8ccf70ae1246635b86b9167115c623a85708f4318943d0490b866635b247dca9f133923e619983310981235ea14831091ab3cbc2c68f2a9193236436f44c18986130403d48a780ee476a431c2371fc1215e2ed8ffc909b093c015480f845641d23a3c1f32a4915c678d85712916253c4078251109a1bdc3fb897d0c5e1bdc1288919262605f40f988a68ae33c6c426880f0e8e253c2b886f713da0dc455e93dd04a218bc0be931303e62342426c80f0dee253ca4487f8903f1fe44a7480f901e207c3a3c747180a1594684481f9e36207c94c952a903f0d8c78d480fa91e3c6a3ffd29916fd1ff607794ea8b1319842c447f78c5e414a252c6030c161a02058c64d097212943f9408d8f7e02c49bd808d094d1f8e2af87b50f7e23723f0cd45090a500a3efcc2713591f7617a8bb68f6b15742af84fb28b51eb605389ac8f5711c434047a99cfa3b8c0c68dfa8f2f1ffc7874793965615fc5a047038902198430c40d581de03522e8c64b275916263368618899730f4149825307b50ce676481a51c510b8e20c841f1f7107e632684aa83173c140718de6830f10f421c8682817718b46bb406b831602ec03581870e0a017c955406b80d6062e5bd818680d7061c2a4854701763d8c303860f0bfe152c36287050ab601ac3ee418781761a9c3629537030e02ec19c81870176003430886a90a961524286819b03f21b5c36d8dbb1abe0b8c211822d11c60d6c667818b037233da0fcc187017607e493d8cf683f3181c2ff81f90d01062e0068033002232dc01f818a80d74a0c035433983a633da171c6070bfe0e0433f81f9a41233da0c5c14d020a43d205dc0bb06ea062a05dc18b067207e4168854b0a8e1b142a482e309962f6449982ab14ce0c6c557858117d21c7c38a880112163c441be8be315f22eb42c88245017516062c18bd889970ce417184cb111e252c5c7858312d5132e0fc85490a960c6c5c7833905c6151c1ae85310b02132c5398c0b15761ac4312886318123fc42c48bbc899714c42a3833905c616040fc818b0dee132c38186b10ba221143d984e907ba22aca3d858314fa0f7c4208a588e070ce417185310a8e3fec2c044a5855e12922c0c35d1506303461285811596132c3588bcd21f221143d984e907ba22ac60f83df174a15742d042e38e06062e19c81f90a96151c3628549171e0b8c0c28cc503160c6c1bd87210c5634b485b80ed09c62374a3942e38d8a2e3c0fc854b0a9249ec3c982e306f51e4e17382e9063629249a49347008e06240e2418b808e011400d801d111e062c2714791808a012c251433986720dd45c785470aba0ce437b86c510de1e4c0fc854b0a921e4433c927b0f2e0bcc5388a491a364f84397479183f20ce43c987ab0a8e1574362854b0a9233143d4879118ea121c37b85470d8a21bc2a585490a1a03b43cb88f88f57151c2ae83390d8a1e4c0fc854b0a92331439787a981da4f843cbc6f71a551e4637b87908f270ce4381c6f703f2151c362886f24f6152c3628549203e0bcc53885191492144a348c55d1e691a3e325905686732e3c19c44a982ea241219cc4a903f20ce45bd927b0a961b142a487210a8e1bcc437850d030a1a3c2ad8d2d08a615a40768b81111a01ac65080db12c51a3e19c84a9030a07e493d854b0d8a15243908d2d0d1e2b4c766468f81da23ec52a806b03460b941d844a983f20ce493d854b0d8a1524171c72101da18ac37984a90c9e0b8c17294031ac601ea254c1f916f649ec2a586c50a921c84076862b0de6151c1d681c929fa1d6ca018cd90ab6197c332847f09521b8219cc1f90a96151c2a4835d06721a3c381831b0d221cce17182e500f51c0e2b4892e8d231a443ef8569155a2c6c57b469195622d9457d864529722cca347c5490a9607e419c835d06f60b9c17082e906360154215849f230615a441f88c912a60754381449f8ad2255a19cc1f90a96151c2a4833912720e0618d837a867307e42a5854906f60b849be831b12ee23ec46a895f130621f435983810492203a18dc2e705d201ea0fccb8f03f2152c2a385490636)) (q (ReplayFast.packedGroup 6 0x15ec4a544eb8db21e5a1fbc0e12636470a1facfa10a223ab2183c05b060e172c1fa8b7f16d618ac390891507ee2dbc986857f16ba193425c9073088e1fcc2f484a711ee13aa1fbcb7f16c61c8448a8b730c7a11d43158b570c722a6c58f92a7013e1adc574864f29420fdc2e785e324ba2de42ca8e0111be20243e6850f104d0fde32788ff0cf6534437383091216019c3d88433085a16545ae83f71bfd1adea20878b22bd0fd62e5830700b60fd46008be9236e2dec390855b122a308c2c9863915962d44a0c86b3129e307c2f1907287eb172c183805b16f61c8423a855b122a0d741c286b717ae2fc45fe94b50afe05d4a078bb3102641cc2e7882707ea13ca35bc721122a11d42bd8bd9181252d42c9863915762d04a0c86b3180e019c2f18b828b971ffc1b083070e423c1c183805b0e42245435b8c0116a22e945678c0d06fe172a35bc3070e42246431c89e5048e1adc31e8bfd0af6302235bd10b0d6d0fb631688dd29d213ca1b4c69b12850c1e3ff8907060e30045a883690b8e2fa21b4c30706d21e4442383ed00ce22ac1f481e907ba2e94137937d15950fb65a88791108a300435f82ef0de2307c2c886af07da20c23c8c3bf183e0fa48c68ba48bef0fa460f43078f2217dc183837d06d223d434591d524c645ea3c8c5f700b624641be87e28bef0da402d89190ffa1fdc95388f50d6217dc5988be526fa18f43c847fda54e1ff448c836911ea1abc4b0937d07d20dec2af8f9691eb543c5a6863d183651b45a5937d15291ff602d87f7a54e24643f1c369055a176c36181ff0dca0ca43f18b390af62d023f1c2ef29b60c923c8d4b9155d1ade5a094b9157517de35886af17c5172e266805c8b4b095ca5f458588be1622275c0d105d513a635f82ef1061132e3668f3487db133460643818c9e0b849d643078d6e1ad45fe42e78d3e48fa02dcb8f00b503b636d879680b7016c4f640afa262253a02dc0ed12a23fb4057805b16f6156c98682eb2906253a076c0af00b62d1c2a7854d0e4211d45bd862b1e0e31d427e82e721c6253c32680ed0d3e1b4433d80fb14e20c1c03d40ed8de603b465f43079492358a173c0af16f613f427787210a9a153c02d8b47129e0b9c34d80cd255a01a467642e78c9a11d4315872105ce1a7c368867b01f629c44aa8a4907d90b9e31584750e421bcc68b94030cbe17da057c05b168e14c417380af0aba26bc4a78907296a0dbc18393ef0fae0b7c08d862309d50c1e4a8830702ba058c0e381c518e60a0c8d8430792a23fb402a85cb09e64d42057c2e700b62d1c2a7854d129e02bc79a855f09961f8a057c64d0a9a153c366867919da1e4418d87e30ff202bc63487d707021bdc4c642e7968e0c1c348830700b62d1c2a7854d129e13a43da93ef120e0dbc16f8fa305ce545c67e42e785ce0ba42c2831a89d34ce407991e7099741e418d43078a620c1c2ae89af129e241ca5a86b1221a21143d984e907ba22ac2d0896107be0b7a183c05b0cf21b3436d8b470a9e15344a787910636522c99c83070fc64fbc5ad41c99d7e29746ef418786f60bd40f98314822f4d440e4405b968e045c2d2805b030e15440ae81c513da016c0c3855102c61fdc3eb8b9b129d016e52f894f1b161c842ae89511fda253c67b84cb00b626c447a45a5822e2d1c2d28b7b0fef1ff42ad45a594be1fdc3fe85a48fef31ac7f686db0d9a1fdc3fecd8b129d1fde2ae91e719f231244a7879719ee19341a38c7f0c5e500a3edc3ad28ed172e4a88b908b4b158c79a4117968e153c08b85a50de61c84315894f19fe19346bd867d11b21b440228cbe8b4b16945a3894f1b16495a2d2c9ed0db62d1c2d2894f1b16157c63645a5968e045c366894f1b16157c67b84cb19f22632265c55f0c9a1f5c9a8808d0b4a18bc25f8cf927a9045e4f6854d0a9e2d1c08b872108ea3c1c26585e9129e35ec46c858592aa0d1c9de44cb8c5611d439086830cfa193432787fd07da30ec1d681ca87db30ec2894117822e132ca45858507da1f6c5ad45858996045c2e544cb822e2d1c31784cb143e1b74aa48295011218bc2a6854f0d061774aa492a51272130c25c9207052207dc2c244cb822e18bc7db87f723ea04241878373244217540c493610036022426547f7822e2e745a388830c5e1ba43fb86d10dba253c3cb864d18b91fde2ee95490fee253a5cec55f0fb71fcc4a74117968e1b6c36b86cd022e522c1838b9d26961f6c5add3b116b637da5cec3ed18921efc9d8889d91ba253a1f6c7e3129d0c1e2a6854f18fe0dec9de86f702fe238c688898d11461f7461d807b0a2603244a741178d9a1b6c5a3811707da227437b93a3227a0c1c06692ad11c522762ea8b9d0212062400d808911392e7662488830112310c0c485090eb63d7c4d843ed8dae1f6c2af41178c5e1b3436d83ed022e04241878189012a022414943ed968e0d1c9de8d1109de1e5a08bc6d70db615342ea937d173a045c1f687db9b12253a08bc883244218bc3ed8509062a1a8c9a0811704ee006c5d0c8d1129d2e765ce8b338f6a253a2e5cb4706f6172c2778f348b970d1c9de817d1a221b5429e894f0b9640cc5998a62973b1534044855f240206240548cd7003a242a5cdcd8b26a1161603d805503f216125ccc4fd1f452e467f6855100aa541a5c3cc3f03910be612d82f903cd) (ReplayFast.packedGroup 6 0x329c84284e314dd00e667b86bb00723254611830d001a0f7434d86a70b2e4b6c38680170a52004c04385c119de56bc632848d178d1c3630886a918b900e667b8c2302c21a9c34d860f0b32166c36c82410e1a31fc96d855d1916005c2928039086223f42064c8b984645946454c958616308a645c6a70d3614a4303860f0b32166c36c93890e22128465392af0199310e006803318864642386c46f01ea4b843864c7f8bfe0c2c3844c5d86b220bc65d4c238d36181c3538c7f1846322c0e981b1036a06cc29495012af617044a74c2398ba28cc00683dd0c1e17fc645957b08fe156c6114c8b8d4e1a6c62e8c7f0c0e16642cd90bb00e6017c07580f90b82103429281d3129e238438c4c5d98fe1aa42cb859d01e242ec62d879b062a31741894c8189ce048263fccf718df28cc67f87210ab9317614381fc98ab055466e4c4d9a0a34da621c14f193d0106020803f194530fe30385ff0d0130ee66f8cbb031e3202619c223043a340a614ccdf1872064465d4c27a7be1b8a611cccf18aa063464a427f84fe499a610c01d00c204aa60fc0f508de1e8a60ec62b24d1306e70781931b8d305668a955d12893046a4686a90b2e167418a8287181f170c0fe4c0b86d247b2602c29d19c5300632791008b7747642dd820e97fb45948134bf1a342265a5ceccad063e2e725f6d1d90b76443a31fc62d0c7e18625f5c629202d2f4e45185048fdf382c3f78eea816702cc7924bd18c961eaa5e7c69f1a012f265e4831f063a3a3a5e4ce9306423be25e1cc3919be064c6404bc18042006c00f825311a12efe7ae8caf1d6919ae32f866b23f52d6e78e8b5b1ccd2ede210921c908711bc95947ad8abe1eb42ae40b1a8b6111c42180b0975315745d4855e975f157451984669753516c28093ee974b34fc6378d571a46001c655481f91620d6a01cc9730bd6113c21880388c4318840bf802a853f0a7c40f4327872e0c9a59acb35070e2bf25d1c6c50e122e8603586e2973b0c8c7a74b9b87462e4612b90a2970709448934b6ba5da2d5a5adc18f1d992d5e78e8de90326399a579c43315e52d367438eef031e3e8a595cb2b1efd262e94b898a968f3ac47208f8d1eb2001c7ba4b399a8e3de47a582a71c712cae7be8e391ef6261476b4b1f9e7e3ddc1338dfa962b18148674ae98c9a4dcc3404ae581e62b92018c03300623d0a572c04d27a914262698508959f30cc6858ea695630944a534a639a9a343c8f440b781ea02da4d7c9af1db1297e7c38ed9032237ca52ec661133901f622a807c91eb25cc2ae429f853e23d2433c8671e3120762c6881c94931bdca2f4a358c5a182c23f428d84f60a3430c42fb89b60bec08c47378b1a1cda45cc527009622e23ffd3c501ee1ffc23b48139bee204c76e49e59f0e39c40c78ed8935f3a3470e8ed5000e3b424c5c24d135e0a4a4a5cf771c863e3c75980071eb5146e28d90d889133304244848d1c8d24664c58a35029e3932211c94b12323f242118fba936300f43f6494b884a252a4d7d17f20460b124b5cae51e1a0544731494b883e109c7df4943a3b2408c8184919884210a47de4907845650ea2f0c54b0a9201ea2efc5df0bc123fe96e919a91eb0a8c71747e196620e2c5f4429d870a0a72270c5d5081a10b42df87e109c2264a46fc24f11691f3671d87cd1d551cde212873690cf163478b4833a5164882418d31d0b7e113a413c3bb08ed20862938ee50a5210c4923481fa51a38d2026c0f3009a119a409c18d1ce9202628284630a0d1ffe1dd87a88ffb2ac42c68f008ff7229c86247f780be322a3f7c18d1d091a5639086490d291f8e31493848e3b1c7456142df96ee0b7c5a447cd9eda001c7a8452d8a5a19ea3c8c7d7068e3c8a2e5c6270b26091432085ca8f1719343df88dd01191dbe9da8b9e8e3b027c5cf46bf871e0e2c56d46b785aa091413546518a5e2c522fbc36f2319172e92f944080bb05d402e45958c9a1e8c9a88b2a8803194420085df0fdd133634e850680bb0dfc02e433d92161b8a14ec38f0539034e38e838501a620cc81480ae860f034c41642dfa1c22c32136c6b310cd08fe17090a529964e649a88ffd1879005e5c78016815f0cf4a06405b8d3e1b8a00bca5f060e016c00b8721047e11d202dc01705be3004183805b15960bcc05793b31626091416a8c2506e209b48ca83bf0bee2fa2136cc0d05e630941b88625019a25ac37b8847101a1e3413691670af2026c0f48bcd28b6019c89893ef07ba307c12e825b0aba1abca0988a30a02173c18a928120e502be16f8307002e016c066896b02fa05fc37b894f103e44c446e855d04b61efc01583e328b5016e00b830704a20b7c06686f7015d005e00b872105be2e9460684430dde016c1838c01002e165456584cd0c4e18ac066896b0dee24546118b5110422c4c12b83e7074654c45d044cd974a05b460684cd0ede4f5a2cac307231e005e16f8ba518020c1c612859515960dc460684cd05e6172c9d980171625172e6128acb06e22e940b693d70ff621248c6459585be25ac183855f27ba44b41b981b50ae108fe4a79483047d0b7e18388ed05be2464183894f290623742e5912d03824f7216fc30711da0c1c2af859505e62464a4585cb276605b44838adf05be46b44248771032d172e4838adf2a72298a2cad12d27ba0dcc0da8571127e))) (q (q (ReplayFast.packedGroup 6 0x208a009c69b0dbe01a498088da802301a400892090025004600980690d3600e402086e1241e264c616806900d60044303861112ca49ec2e180eb25860b2402b8b84808300e400986db061201a493d920f019d00e600980690c0e17fc36b882b0d01004e034869b002603e4643806900262d64abd401380261a6c01c86e5217a01a201cc0130d3607b403490bd002720940348011001a0f7434d86070c221a842ff80130dc600e41b48c850082057c18786470526170c96181d901d61c84164837b130e015e6a48d2f054231e2020c03900d2004c35485970b3a0c543cd81fd050e074c4708d491abe0eec6c2403980d21a6c00986e30d4e18442ff870503a600e40af92f5061e2364149899301d60dec0208d1118c100e65198c1113260102009c03900d200442cc859d11b61b642f2805706160c24949801280d3058467f867902c201a435481230622566412f85970b3a2fec0668cff0dae02e4024804b008a0fea05cccf7019a02e40348161024613f40b186a90b2e16741888bfb046e566443a930d1326158a05cc16100d224ac05c406982c216742cc9293047a033436e81690db6004434d829901f601a402a82688533033408ec6dd0db60472134c599077221da0b0c123019a33fc36d92f0824733fc066871f00d600444f640cf8c2217fc149800d07ba165c60a40cd99ee058462d869b0dc619d4066816125e103360b0957b0d3605843718c5b0cea4b6c0b08c6f061e033c0918039019a004400680330b2e284443887350fb233cc67790c107be12da0f6c6750dc5058635081ed02c20a6460581ed05320c2c1af830d25da09a21afc1ed05320c2c186801106be09a667f86d904d10d7e94f92db10e509a662f800d0b2e09a214cc1ed061a004400683dd0c221aa42cb8cff0db256bc185835919be27641b1835f14324c344a241ed99ee33fc36c8a3319fe30bc354855d261a0c5c00683dd0bfe167411c8fe0824733bc0738cda819f313468282231a0d033662a8cf28073003420f84211b4d004e00683dd1b6e4b046d68d4f1936054c0738c330245004600880132412033c00980110d52165c2ce80cd0db649ec188803918a6303a067c013019e0994067803900260044035860712ca074c02f80eb1fda170409388af036a54044a740cf802201ac009829903da033c4b242998026482400841ed807200341ee860f0bfe11fc61680cd8026004493d8c3e8073004c90780108027004400683dd0d36181c30786a70d521a842ff85990b3a166c0098439019a00e414c8c2918d604240f6934b0a8e0ea436d86d70cf20c445608fe100c601c4015883926310ea600880cd00720a64614833fa6963cd214cc0cd0022004c67b84fd014100e600880cd02c6004c21c806b0071033600980cd17860a6461d40cd99ee16642cd801100d64d841ae86070c1e11ec871816d07521c1438880cd12fa005c1ba856f0ad2253c94c8bf51ede1ad419f8afe875311ec87185990b36004403593610d36181c35486bb0db61b5c37d831516661c641d481bf23b2139237dd13b2a0225f235dc47b21c616642cd801100d64d84303860f0e2203344a7897d09563dbc02281c111c6301223dc5990b36004403593610026167490287750036007c98687ac802733dc008847b00d61bec2a38c6b1852058c2a48013001a0f7435485ff0b3a1aec36d8311268601c47f0930d0152158a35dc0110df6004c34d86e118fe1de223dc6fb002211ec35d8c29269633da35dc0110df61aec23dc6fb0026004423d870d0db633dc00683dd0d5217fc2ce84fd0ef22544188930d1fc11c360088ced0c0e1c444a7447b8bfe181c00980110df619fc0b1800d07ba1a6c0798c7505061f9c27e847a8d7700341ee860f0bfe11fc35d8cf709fa350237dc0110026181c35485ff0d761b6c18a892b0cfd1aee009811d8c0e17fc33d40cf91063fb2009c0110dba10f436b801302c6033c2a884fd1b7d004e00886d70dba181c35485ff0025033e2ff8ba31e822e9a01cc55109fa33da009c31512561a02008cc2300220994008869b00261b9485d80f72b15004e0088c23001a0f7434d860f0d4e1a842ff80cf0dc6074c009847f00720da497d8529023a005a01cc55f0d52165c2ce8038823b01046d8858d1b51033e00890bb00e6017c46d40418d52165c2ce856300734c3438286fa8027004497a8c228023308c01c81ed0022316cabd869b0d4e4b6c2e091810a4a005c9d48ca717662c9c6324011984600e40f685990b3a0c349ef84df066233cc94992df0026010485f80cf001a108434d86a70a520044621811d194d010600985990b3a308c01c929319e60cc49ef84df061a1b6433b8041019f011c94889631ed101060208c331a9d004e611803903da0034009830b061a317c2cb92db0b82033c134ccd519be30e41348cfa819f1a6c30386a70db24604388852517fe033201cc013184633dc61480390e0a157c4c9830b2af5010600684210d361a9c2cc859b0a5200440209389194e310a01ccc230d360c2c371401398461a6c303860f0d4e1a8400981ed253e2b54032804b2a6e308465384ab06d224fc42192da8027308c01c8c5b2af61a6c35392db0d76005c29285292302004c06785c08d771a6c35386bb00264ea404385250b82460235dd2db0d36181c30786a70b32166c29493890942) (ReplayFast.packedGroup 6 0x3de40d98e390e5a3a94288853108da39bc080803b1efe03e41e5807b040607b47a582c5054e2312389c72d1d4a05340cd8515026511b62e18f08882f105c326846c8a1f35443898302879739bc20a8439086610b47c08f7b1efa054c1e5848f0a1e0fe43e4875519011cb60f78e3902b2074c0ec88a91cde06c476b819b01b603c407c8df106063dfc246935b0e5a470c7c18f7b08a6156c3a584df09f61d5c7c0815323d507be0ac81ee9153206c76b810702b23e0c91892270a023e048b28f7b033606dc2108e3903b209940788f7f1be2123422a858d07ed1afe35f9434908728ec05f4353845a0d4a1eac10f036244e2056c02307aa02b23f0c62128151e260e381c525ba0af4161847088db354407a846d0f451cbe03b8d510e273e0c338d2050eea210c006c62f001916c608480891e7244b40c4458191521cba21ec62d088e19343f9867111a24a3a1c9d533062909fe079827e86470e641c942d980d64242152c2a525261b920d4c1a906460b6499d436b887a01ec12093f085571aec0c142718c1e2b32135c23112490136491804d04e108465f8882883db011c7ee41478c1e051a036c4d30fcd00060008b8f17d10006499806d16c61604533801713ee1c4c5f382f306ea2f642bf8bad0fc22abc2d88af90c8a0b541b581ed249e0c44a5d821106aa041c00090bd047a505a0f6c5b115f20b541228b31055607a48ec826b20921e245f290cb03d91f861ba93dd02fe24dca5d471380da2d8c59886b913ee16c457c8713155e23ac5f186af23511c4e2d88af916621ae4a9c45b180da2d8c47689f717b216c45f48be7055624cc2bd857f227e2f5c5d6883f03aa160c533820d0fc2288a2d8c06d074a2d8a036c5b10e262fa44998b310e3e20045f1939d00da2be2389c5b112522cc22d8c93317ce18ac39086950e122f941ae8713162e1b140358ba30dbe0ca41998331216e2cc42d884c111b22be41729070962f2f5c00b858714cd1c4e5f3843f17d101b6360871314ce0aac0368bd895cb2b945c78b9695cb2b945ca4aff836a4f72575c1751d992b962b48b92926f07cc4bc43c190961ee4423878d04d624dc1e04ae1858a276256ac4f711052b4e4ec8b16957b0c042cc4a9fa412483c54f4aaba85219d402d4a5d99060c4c2f1942893b3486c4ec4925a3b224924ecc29d13b12136129884c88d7383c0d28e5088bb11ac22e859a87532b4c4ee83a916ed292658a82c8946719342534a19948a15ec5214a1193ba0dfc4e649fb8c5e16724eccae306fe2baa4dbc05b062526761c28b1c9327553c188498d86c6098a4c3d291062525e636288b50d3525b617e8ff492c720441d9495796d62d6a4a9c08f240d25467eb82c30efd252607790f2801b00345e0493f801a307a49ec00d243d02de00680b68cd70034335463f801a18fa497c00d17a102c600680b085cf00341734585801a1612495c00d1491146e006851a809b00340264923801a2b92146c00d051923de0068a5c8b2b00342ca423f801a08fa477c00d1555238e0069386855f0034157484f801a213a2e6c00d0b992386006892e91b700344a94747801a1d1a468c00d18b1231e006899c8b1300342c448af801a2632441c00d25011c0e00687028f5700343d5487f801a34a243dc00d27a921de0068cca90e30034a1f486f801a3142144c00d05112196006940290830034623483b801a2db21d5c00d0755206600688188eff00343bf42b5801a0ad2140c00d050120de00694ae9057003449e4825801a248a318c00d0c61036600680d888cb0034232481f801a4e52408c00d10c9202e0068fd881ab003406a47e7801a21fa226c00d08990276006809c8e63003439847d9801a202a3d6c00d10dd1e8e00687a28eb70034a97470d801a5492382c00d29f51bee00688d08d7700348fd46ad801a48e2354c00d273113e600684f88a73003429c46a7801a44c2350c00d10811a6e006901e8ce3003499f4495801a1252323c00d26651886006875a8573003415c4113801a044a002c00d00091866006920a8a4300342904611801a49ba307c00d2479181e006923a8bff003492045e5801a45f2233c00d08cd11c600684708b83003441d45ab801a20da2d1c00d206d167600690108b37003430c4599801a1ab22cbc6c50679162e179881e80db0d8c03644b58b1612d2272c6050c1a19ea25dc64f29ad0f961f281fc896f027c4774285850a25e223dc5ab0629101e945862087f718a433f43df825205aa1dcc175015d01b60368810875305c457040d382ea034a1c3c00d06024e1a1b4c9fb22dd0d7e1c289b8853300343698538850f08d40f24285835e306c71041a7850a069c0d78e18850b354c75f4271850a4f42069c36301a509a69f78abc846f23744ab41ed870e457a01cc14d007105862a4896c824718bc43d411d88ba19c2067c271136d033608d85608173252418940698d56101a02bc4bb11ed010631285a28073087c601401381f610e44634011836e4592006c00d0fee01a2006c069002248240064011802255ec006401180d2431c006c00d00d249ec008800d00d2047430886a90b2e17fc2ce920f0b860a540fe8310801b0044009800d18b61a6c37186751ae6357c1de8d48801b004423a8069001a0f74303860f0c221a842ff855f08fe4bd45d7401380261b6403488252602)) (q (ReplayFast.packedGroup 6 0x6c26046a180361cca18dc01b06350b7600d82dc8c87006c9dd4627803631c22fdc01b194102e600d80b887b7006c1ed45cb803626b2034c01b00d116d600d883a8afb006c43a420d803608322a1c01b11b114ae00d88008a1f006c46944fd80361bea276c01b2795138e00d88ca8993006c3de446d803621aa235c01b1185110600d88c0887b006c45f43bd803622f21cac01b22ed068e00d88b48303006c45840b1803622b203dc01b1045019600d88a480c7006c451402b803600aa030c01b00f5017e477847111a9012e00d8501024e2ed2024c6f50d8e18442ae4047887a02c2022c9571e69006e3fb801a803b0274189401b83021be4030805f003a006c03180650092060c4aa804520f2157c025846a808b060402f806100c60124235806512aa006c00e8183171e1be402280470a2642742ae852b129d012e02280470a264272024c045008e132402484e3013d012602585b3030213245c7806100be0114023806300ca068c44a88f108820124ada85b508da193c65488b70bc625dc3578395121e095c1de907e8347068c1be804b08d606042648b8f008a011c35a863d21de40d44288729235e13b42208049076616d42368ca90bc62512276c89126fa22020d1c4c900c2018c02f8065171e011402381a3112a15a4446404b89922e3c025842b12fe15dc44944c9808e01140e2449f802e027a0c0c18112ce2e3c24f8982877b19d45c040498092011402383bc83030074476801b0992060402f8061039e011402384ed0e422e02276c72108d60074476801b0992060402f8061039e221c575888c8993011402f806100c623b40328955008e1fdc0e244ab8c96166a1dece8f1c3e067475c42a98c8a0aa41de832488db0934170864f20fd11ae5c7887d10e615a44364441809601140238d42886b190c3d0441795b2159456d440986c60dbc4dc4401804a4eda105c8cb0b31080e9449049081210041058203027622121fec63b0b36094c46f43f380a218421f8c109106d0fae255804507b5077e31782e10e76077c14843cb8e3e22ca103c41d0b6a081c1fe40a78896007c42680a70e050dc61c88b2286070ebc78a42ff8de61f62153c19b066a06140e9946304e309c44fe8a070afa089a138c271131e1c8478882711a76027a138cb8f0e4209c400084d30de63d042f58387263a3d0437987d91e0e113c4b680d684e3285c13889b516f6281c26f855b0afe520c4f442718d8a1c8423a869500d6284c36f85cf16022712137c4e322ca11aa0a0c2710a3e453a091c60f0a32050204fc09f171e2a0a04fc991111e027c9868a8114e60dbc069857f0af6293c5308a6f0dee094409186a71fe21f6452c8a7f00021ad431e8941054e0df4890409f84de027c4768a4e84df09bc53e8a2d13222a041818001232a211c3e882ff14b213b453942ffa76a51c2137ca2d13222a041818001232a211c17f864f013e293c12b83710dee18a42f188ab00ce166c1ee81e9023a09bc3058a590d4251c2181c09f149e0d941818a6e86cb1b141a0c4d30d350c0e2bd8a7285ff28b4540862513220dc451c8701107e075482a8a46813f28b404f8a8113220d945239383211a212c8d6409f945a26445bd869514fe164c31e809f0aae29641a08a72813f0cd438584c90e421bcc4c88a2d06ca091c000809f105e29cc482874114c1027e000869514fe18f419a847503a61c8431586f3145a1bb44c88a59013e0bfc2208a610c9a1ec4438830314fa0fcc3a843039156019c1f5830f27da409a17fc6270b2626441b282470b9617ec39c8a390f1e1f4c32793e912760b449ab8a7c854f188c6634227802e26420f6c425244506a60358fec800b3c2400281d2826f48dc8e14005800a3c22049c0ef121a1264316809280ab11a42ad403b860a1662002c72d1d4a11b40cd8d5100763e040b381371dae04140d48e39008a03ac47281bb00aa01ec7bf8f791efa10d428a8f7b1bda1f3c3b38131105200147c141a9826e3b5c01d8f8102ce1cb4752846d0352143428a8f7d009610bc02a82ff0426036c00b85650ada3e0c1f884fd060506a605a813700763e040cd81a9087210d42178b2a83531cb475281371dae041401d8f8102ce11b40cd8d51035201ec90480db1efe12348e1874b1f061d840998829029a00167378f61000a48c20d4c1370e5a3a9476b81050336012c02f8f7d091e06a43b1871321763d820d4c74d0f964d6400184b11be23dfc20b8f7a826f00ec7c081371cde4d2c7c14137836638e409b8f7f091a334c01d8f8102ce1cb4752846d0336052c080800b1efa012c217805505fe37c49ac874b0eae1d84099850d0a863fb209bc1b51ef206cc71c803b1f02059c3968ea508da03e421c820300f63d2c16282a7117500ee3968ea5033614441138ed7036606d471c813702be0594737882900761d8c7bf874d03521cbc6f841a99cde3de4752846d033601fc06e885f03520a6c2dd8f4a826f4c043fb82271dae1cb47528511029e00fc23681ed026e07643de939704ca036c6f884df1efe00b439b42278e5a3a94288819b04363dfc3968ea502da4c04132850f0e7a39ba10dc5110b1a247209bc059036a1cb47528511029e066c0f6821b1a3a04dc3b387f104ca48442a0421b83da4e5c396830d1e76089c10d8f851e9601245ac8f7f0b1a25cc00b41ed836a) (q (ReplayFast.packedGroup 6 0x3e7c0508003091a004471e4003814245946be80a110363b7c08380031f42010c7cf84250b1a020c286819b036e38f407091c30e961eec3f58fa3244e140426f8f9b0a76042c0aa8f9d1f120c0429040a180063e840218f9f084a163473b8153014203fc71e80e1091a04fc0cd81b11dbe3e8c0818cb307ee470c229874b234e1d5c31c93d3024103fe0508e771afa191c07f413f814239dc0ac81cf01e203fe659822c8143000c7d080431f3e163413840438106000c7d080f916aa3b7c07f8fa3193206dc09e92271cee02040a98103000204fc08f8757008602846fc413f996615748c38774823b10cc8f740ff84ca020c26f8b551dbe000c7d08d7d1cee2bcc0a981031f4603fc08f82710eae047209bc4991f39010e0cd81b7008504765aa8edf02b235f468f8671033606dc6fc8043808638f207fc6711965020e8d28c8f1dbe000c7d081b71c7a4a4473b8fa3001e3e7c07c8081010632cc2378ca50ee9020e73b81031f42054c041819b023e1d4c3b48179066a0a02040c4df28de04742198469098a4dbc0fc404381061d2c3b593590ace05ea007c58d002d000e0ac80810006003c09e8d1e801f000c21c88cd07aa3b7c040851d0a1a056409f81b7037238f47cc83ff001e39dc9188fa2801f38f40cd80f91f3a046c5fb800501be003c20e836b1f49003e0178e3d0106086402180bf026e1d2c007873502a23e24120823d04663e9414f82211ea5000e1ea8edf010214747ce850d1f3e106407f819b036e04f471e80e10006261409b87491f360f2439f8fa32462483c27d8e771bf226cc9fd40ff9afa0502040c1590286453c6478edf055e37e404081071cee32cc07f819b036e06e41aa8e3d01ba0dda1ffc487091e47c47ce437784e21e3c2b6856510850abe078815903b10a060bd82710aca1e3a116c3d51dbd087e7c48225043e3cf2103d3511bf200b424c8f9d0a2a126c01f8d7d020a0684099876305023e2410382af000a125c0718f9906a60ddc3348fa4840f121c24c8f9d0a2a04140d081330ec61f2c2588f9b0eca1e140dd80d11f320c7c24b86771f4a08b420e820707f20ffc7a983c90b66240c2d4449787760012140c73300f63e94002822b123d087e7c48d7d043e08a41168f531ee23e941408027092d16a63e292ba892f47f414082f7024e0c4a020c9c9139a266c31e804087cb147c30843a180520f921cfc0f500c1078e1e784970b524e442e281e30926166a09bc48f026d06960e9916502ee042404f8e93035646747114177813e09c40bb81d3034a07220bbc1d3013e05dc30381a682ef1bdc0bb42cda292418c0ac8743227106968b2876d059a03ac1cf81a5034238521cfce1b03563a2a1cdc3a1073e0e6c58943a195ba0e845a8434187220e245a8417782ee330a138cb8f1a6a089e11387c90d8a0d0411386c50f9227145c78a17071609c435c86f7140e000435885ed1a1a0bb47f8818114261a9c827862313bd1f265c78a1713ae09c449489c48f7b1b147a085eb208e0e1c4c042dd85ba093431d8cb1052202a40fb80608f431a6c1d747998abe142a138c27114291e3e3c78b8f14091e3e4e987991346091c3c7869508ea28041ae863d24d627023ccd30d0f1f280c3c789d2880f0d54203478f92522702386c3e30e711be608c802a8a5b12e4326862d0a5a1fca30fc2e1049a52a22f0c447102110f62b48583013d0fee2f183fa87e70fcc4e84435897e1ad2065c543097e032c3cc900b14910cf619e80770d8d0f0638f8f10874b1e440d78e28871f3afc0c78e5c86f3178421e437781de21da158c55b16f5098e2b4801585620d7400a8bdf171e2f843de8aad04c60e3c41f401585620de4556843f17c200545b0835d0d2a2f7431e94b9165d0ac63e9801516c20d8c37c8377155a1e3c41f838f17c21c7c158438f802a2d841b187a086ef00545b08263107e3fa48698b2e84c7189400a8b6106c60efc3e78bdb0a562f8430f8263086a2bdca418baa856311d45ef801516c20d8c2958bdb077e211c40682b1155a4e9ca9042b188ea2f7c2958bdb0d5e00545b09083165d005600a89f4848b2c543999548802b0e9423a82f3074a0ddc57b8bdf06de1f2455682d5048a189400a8be1071e54e41e08687056100565ef8aad0c4a0ddc57b824505e60e9437b86c10e1a07a400a91668e7b192c39e47c9874a4f74a5d81f30f922f84360869b0162192c4fd47c991d62f6c5ef836f077e20fc0ea83770f910e965c78be106ee2bdc1ba837317be2ab4a9c86b9165d0dde1bb83a517c10dde1bb8a6507460f9c9e3942b06ea299459787df17aa1fde2b780168fbf0e2c532850d0aba3c8c91381b11cfa084475947d388ea2f7a3e7cb8d11162f6c9be880715591f26597905515ed1ef65ef861f0aba27d43de8b6127ba0dcc89681b521391ef63c7883f0f431e1c597478f97be0efc9be8bda8ea310942148fc48b83183430280ef0b811d065c7898e8e7b44b49ee86f50c5e1aec437420b80ca179200dc01b04150ff600d83fc814f006c053436b80360daa39cc01b10991cde00d8978880f006c20340138036004a2cbc01b0b2d162e00d858a867b006c19e473380362d62397c01b17a5177e00d85de8bc3006c2f0472d80362b12389c01b11f11bee00d8a6a8ddb006c3ef46c78036232235ac01b121515c600d85708983) (ReplayFast.packedGroup 6 0x74c004c1530236026c3eb80eb0012064c409818d033606ec98487a90eca1e9403e8165278a0eec19780391daa08947688ecf04fa519a004c11b01361f5c0c6800901d6002c3d480371d1a0c7c85d93c4806f046c04d800903de1f5a005c7d703760162004c0430236026c3eb818d19d2002400588191d1a00dc9ac803d0fde4824690403d831a046c04d87d70016002440c8e8d0a22063408d809b0fae002c00488191d1a064c40983091d9e33a406e804310521d8c8cb8eed0db2311201bc14b0236026c0058ce901ba00f4021874b0ec220a401b85110fdd00de08d809b0fae064c409818d005e482464890bb01ee11dc36e804528663bb2005c11b01361f5c0048ce9031a4f1400592d71d1a00dc3a5805300f725943f740378236026c00487d7031a4f1400592d71d1a0c847688ce900fe037402180bd26b20a6c69085bb006e08c476a4053831a0c8476880dd007a010c04d811b005e1d8499b88290dd6014c776400b8136046c3eb80f9192203dc03893c502a20024674807f01ba00f4021818d005e074c0dc8d211d1a26bc05f800b03ca1d2c692871b0b8a3bb2004c11b013633a43eb818d0f5200249e2831f1d1a056403d807d8236026c0ec87d68013026c08d87a90086064c40987d7031a42ec04d87d701ba03dc23b830905463b3c111826700120b6a03dc0f7104d01663eb80eb2292073c7ff8159278a3a34190831f1da225a43d4405583a61f5a029cd250a1a402a022c22904464f141848ece806f046c04d87d724121fbc977818d006e3b4403f80dd0136052c08d80450ec61d743a680bd26b20a6c24391d91d9e088c8cb86971dda106c4738d24808b1444414403781ba046c04d81931026063410e82a1006e4f14021885f0e9e1e741848ecf04ce0b6a021c09b02364bbc3eb40378fae4bbc0034027a3fa4cf42699274800b37bc6fd83bb1be5000e78e802701b635f40018e3d01c2037406f8f9f1bf23dc433287a308c21732001c02700a6036c0028fa100063ab40078d7d006e207c043860726a23b7c0cd83f51f4611bc9c08f9f28de163409c4037804e00140018ead001e39dc6fc80e51f3e0fd40e9819b03663b7c6598fa3132a137c02a946e804f00147d08043004e16347cf4027804e010c0028fa100063ab40078e770202052c1fa946108263c747d1875f0ece03e404087550fe200dc29f4027808600147d08d7d0b1a3e7c02c8027082a106c09b80d4804f01640028fa1008616347cf80ef1f463c7400183f51d5a003c73b814b005e00fc6be802709be51bc2198469023a011406a936f07921c9c24387c71f39009e0028fa1008616347cf805901de3e8c78e800307ea3ab40078e770202052c017803f00f6121c24c8f9d00fa0fe425883c91f3610cc23480452576081c39386291dbe1d74013841280fb001400183f51f423ab40078e7702964a5203dc00f1cee000c7568f47210a3b7c65981a1132901660028fa1008616347cf80ef1e3a000c1fa8ead001e39dc080814b005e00fc0cd84130ebe1d8c3aa803720ea011408a8f9a808b10cc0224037800a3e840018ead001e39dc080814b0a6a00dc08f40458432087c0b280608087001400183f504e200147d080031d5a003c73b8101029600dc021853b138e1fa201bc0051f42000c756800f1cee04040a58059084a1084214841b1f3e3e6c7d28f9d008a1ccc7c48037026a1d943d2832e806f000c7568d7d0642078c7a940059e3a000c75680371dbe0684021807d1f3e003c73b899704221d4c3ac850d0a2a1d747ce9309085e00147c48b290642040a01bc04300fa3e7c0078e7700063ab403d819b1e3a06cc0da8e3d1f3203840058f9d085e265c3a987590eba00dc0028f8880f73c749af804300fa3e7c0018ead001e39dc080814b1c7a51842468f1d02ce400c6fc93590e961d5c090400580063ab40078e77029600bc01f807b0dba00147d280e7084e203a021c4df008501f69048f1c804f066c0018ead1afa3d1c42e849b0efe06b47cc400f9e3a03fc0138f1d00063ab40078edf00fa036c07b80eb01e2001471e8df9033a00b40508fa1029e1094085848709163e7488c8f9b021a1d7c3b1873f0e9a081499682d326290436013800f1dbe01f406d8f1d01ee00140758e3d01e237e401680a11f421094085848700e6122c7ce840b0052000c756819d00e20414209810d262a4a6c14d820f1ea5043678e807d01e237e4013800f1dbe036c07b800501d638f401680a11f421094085848709163e7488c8f9b08aa01cc20583c900063ab40ce874b0f820f84299849e8217000c756819d020a4cd43a58761262e4ca4115821d1f3a3e94081d00b1ea5028678e807d00e6009c5cc821280fb4bdc78e400f9f46042478e802724623e840078f1d021248c400183f51e3a057c0e880eb1c7a4e5c2808f9b096637e40018ead021248c47d0814f09be01f2013cf1d03a63c74081802701424e5c0858df909be000c7568fa1029e3e6c28681b31c7a03fc03ec0dd0b1a123403e410b8212467c0da85b08207009c7cd80a11f4210840018ead029e143476f81050342104c3b387f10a8202847d08f1d0b1a03fa050cb99014103fe1328f9e814315246be87ad1e3a057c4a340279f46140478e8d7d244e009c00f810d0d8a006a041c9eb0ab9000e0018f1c808724247d140038086))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c368801c839f03ec93341c381e221ea0d2c37b0005068e508838b06bd068634c87d90d8215c20cfc4b91971067627b838683271b9436181e482f717f448d41799cda39a41508e1081af157c2b840938846035c0494177899a056e2b1857082af18b423f41558dea12aa0a8c83319d6264a0a7cf1f1e41052e58685651609050e01f8c30827f18bc14b4139a03a30ac1ac4137860213e2098c7d9060a1eba08ec131023a04ce5c78a0e82632e3c0988557026604745c78a20826704dc099811d04e2155c49a8567133e0d9c1bd8134826f04cc08e89dd139e04dc2bc878e826f1b0437a84df07e504d638f8002826704740998b8f135504ce08e8133171e2732099c3e9023a04cc5c78a1a8267047435783cb2106277208ec2710ad2047438589d502630d944f6411d84e2155c08e85691419047619a8557023a23ec08fc39705de1ae441e411d84e215a44e1411b8ad209c2023c62d008d04560e9871f1e6904461388a771e6a13042af410d8c561c1a085c101000904164ec8fb4820751d40bb41018366074a07fc09f07360692072c6f109d1038632781de81bb0e3c78a40d98f22312203ec4c300f9035633788e0817f001467440bd8d460ff2056c44d0d35028622492528127106c3a840878d4a0b9a040c6c50a9601dc09d946880ff018c376407d81e22d9203dc28d0515017e37b870480b3209446340559906178c59440438a9a153c030401b973a2efa004cacf0085001600280090c0e003e0e98cf8801301540f78cf900b2001402a87bf001e0024896807b0036005c02f87bf03de4adc9a88cd7030e0444173806502ba01f202fc1ef02b6017c0a1407d8f7e09ec46a85891e69017e06c8f34803700143df800f00aa07bc004805900f609ec44b808726a2006c03586c500fa1aac0d1831522de0cc403f82c108ca017c3c0800080ff03a496e8203042901f6002800f00aa00243df81ef0506166417e8796803714248a184d307c6147c00d407b8f7e44b404380e926a2041c0ab92fb060a4a4401b83e50fce143c37d89d9041245ba02cc05503de0024791405580aa034400481c7000a1efc007912d256e021c074805880f31b142cc4059a41e076485d815f19ae061c34f944d1172253a02ac009038e00143df800f225a4adc07492dd00aa076485d815f19ae1a7c24e89d880ab00240e380050f7e003c0cd93510c763b8c6c38eb310fe3ec4907821b1f65014e271801b0c221d1c0d1402d879e02b2007c0050f7e00241ab800f0c0e33d437a8cd11b0e35d41d4839114a5003e00287bf00120d5c007802d00aa014c37a89d91b0d0156002800f005a4b743df800906ae03a432a89d91dc63e5c0c792f71cf9014e9a892dd088e1efc07481d92176057c145400f99f2003a016c64f000a1efc95b800906ae03a401686f519a2361c6ba81d9066e54ac4809298805b1efc9a8863b005a03a410592f705ee42ec189400f800a1efc00483571e4631cc00781c6805b4494159916e801f1efc07493512522055c97d8037001e0b7496e936513b1003e03c85450a1d002600287bf27ba2e3c1d6800526a200240dd87bf0c760adc15e800f052231cc1868c6c801f001400481bb26a2070c00780d10f1233c415b82bf0f7e097c44b8efb1d323c147938f2b1de6107c0738869029a052c787830b1cc9003e0028009037633e2004cb210c0d001600280531d910016004800f18d20c2c03f800f1e1e01647978155001200144748e99020a31a4673807d0a2204cc795876300aa00b4216807a80ab23a4293842d09321434797815519f203540cd81c3061e3a6429394691de6041409985b30eca1e1402a8a3d01263bea03fc00f00b23cbc002800911d201f403f8f2b0102149c36484990b7e124c2414081801e002400288e900b23cbc03f807d1e563cd438784b9129d01fe0078009000a23a474c81051e1e0164797815519ce01f428881331e561d8c486802d9e52055479a8de70cf219cc0168f3303160d4a03ece9919ce086a03dc26912190166004800f19f231a426588ae80ab0a6c15f81db1df5011624d877f0b821252007c005001203ac0af8458800b003c0f78009000a003c18292fb19f20112007c0050012014c0078f2f061601546f3400f801e00140298cf900122f3c366809c80ab0024002800f00a63c3c02a8e99020a318c79181310eba053401f81ed1e5619e4029879680ab08941878ef280a7014c004403d8d321a8c294400580aa00f400282b304d5015663480eb2175001652f8005032231dc7cb404380863d6a01ec009007a014e0af899880872b3c75983211f1d00f60048c691df60c2c787803d063a3c8a01ec043001231a41878ef306163c3c112830519f200f474c92fb008b1f64948403d833600f2021c00918d20c2c787830f1de608948b28c631d322f2401ec1050f85003e0078fb4802325c40ba816f1455003e0048f351c1a0644007830f06163d147ca80111d6e0c7c7ca8225020a067c3e140398d8a2e8201bc69d09a61862005cdeb031a39a2004c7d703a61f5c0f780eb188a002400589650fde393c0cd81bb1cfa42ec10d93c519220eec33c8476801731143eb81ef001203ac0c689650fde374c02a819b037642ec10d8c910cf20012004c7d701d6375c729800b039e06dc746800900f5002e7298dd70fae05640b38e8d0fde) (ReplayFast.packedGroup 6 0x1b498681ef15c904ce23a930d00d615945c78ab8825f2dec0978b8f261a143467e412f825e2e3c98681330d2a2b442b48ac682671c840978b8f261a04cc55c8569156d04ce315870924e6155c377806d261a1bcc3628ba300d6411c0bb83330e261b7c19e8945098e0fbc1188a7700022a6c54a86b3105a0bbca4f412f971e18ac9868abb158611d434a872106ba0dd455f8a990ade0e1455a949b06522e8a036c235044e04cc138806d13e600544fc950b0ace278a036c06d046a1bcc0998a05025e1f62036c13300da1e3c1ba8c1c80db04bc036423584e204cc4c4812f05fe09c413182278e42089a116c59304d9089e11382710c6e1c2426f81330de608b43c786c500d62e8c36f833302ee0cf4389904707de29dc118d021094a4532116c2270c6e49c2113c4df0561089633b86e6826704cc110c56f04e101160228950826704cc10fc56504e108769b48183021e22e203cc6f300f1086e9ee817f0e6d014e014802100a5086617e805a8413258c1d742078d3e1b54189420591060c4a101c3b705760e0c1b84201933a269a0fcc2ef0402190481641f189a61bcc2a387bc83df017454841a591f606920f6c1ad1d39079e73d858d1cf1078e17e87d883c30e0c75f41df8bde002456b41d18612452c0f341cf80de25ea0d0c471127106460028e2882f7193c33f934d17d605ea0bbc2fd0b3105c623e936e823b157c08e855c82df0c0456a93de82d30aec32b838c803b1b3436d801c821b114c2ad810c82c31824a60415b846a2282043c087130d05462b7951a82733b8c6fd81911f2d035e06b8b7102de29d206bc17102ea2942067cb4b168615a45c78b52813b196c333859a8107004c04182f30d061bdc04e86d10dba007204ec01301062c5480e82f306b2033c04e93ad01ae0bcc37b86c50fb2188409c94ba81af004c041809d24e61a043168b8f01ad033e34185db0bce07040df8ae9019d027600980830d06176c2f382f3162a0d6480e864d013a22240df80cf9dca076a04ec01305e61a0c37b86dd03a1020e009808302a2056c0b0809d09ca40740678889067e076a067c013013a19ec316815b24e60bcc06786df0abe0682067c15b02c20cfc041409d82b61bdc041812902a2004c17985430bc60b94067901d171e0ecc0ed86d10139033e17986f708d6033c471831082c3004c17986f706b2110430684e511c61f8c067831082b7020c17980130dee056c1ac860d09ca1f8c06782990621056e041815100261bdc0848c6b23da216c33581db0305054617986f70d8a1f642cc83bd089a309a041c2f3010643fc325831303da004c0a882eb0d6a18bc95841518106192c179815103da056c80e80130fc60c5c1d382e9273e07f20adc3510d0905461798317002605441ac408385e60c5c009808302b60d62041c2f3062e004c041901d02b718340a8c7e3019d020e009808305e60c4c24882cb14ee0544041801314ee0bcc18b819b278e089c13f8b568107056c28682f30626124416580130dee05a40bb851b0d3a134c0b086a10bf60ecc0cd80831aa905de36a859882b725f41798317278e09fc5ab89ec82a3333404f414b99fa0b5408840fb81f600aa09cc2f30dee060c9cf882b11321aea07dc3a11fc1016637b84fd04ba00aa009c01301f601dc0378333024a01642cb86732121049638f88f280b303ec199913d02be04a423a80590972056a02cc0fb066644f409282f3062204e40f9805910b619842da88a680b318bc07d833305e60c4437b865d0cee0164558413982be01d437b81390cba19dc33985e303fa0784453863f0ae104e60af80750dee216c33688a70ae21614234825b1fc103ee07d8331002617a484882f303da04e46c486e70e3e253a09cc0fb066244f400985e921221b9c38f847502a104468e5814a81f711d400982f30dee130407d86c503020ef43ec846d0b320bc42ac84d902720c4c24884c108ea149c216806101ea12fc62485bd0b12044209cc6c50dee186207dc4c108ea0bcc5c7813901f6169480e835905e2035a09ccb8f098211d41798139062e05462af82650ae104e60e78b8f098211d400982f3061a077c0308543086612f445581512a921b1c09c8176839f2e3c2608475039e077e07c80d6839f0bcc18884c1002601842a18433097a1b9c45581518cc21bdc0a881fd0f462ac20a8c02900420784228858880270bcc0a881cf06260c5c0b480130472239436e86db2a9216b480e888905921c441d941cf85e6058c0e781ed0af9073e05682f30daa0c4436685ad0d8a1b4436081cf02c6054421c95490bba0d64084888907660b2404789490cb223940f88551122e0faa0e7c2f30dee44b480e93ab013a1b5436886cd0622073caa4415185e61bdc0ef912d203a456412e81e3013a47d436888ab0d9a552436a815083c7077c80e860d251644b417981ee83bf10e417983a72412077c0f180f5097e130c23a855f189234320efc1f906a210e40b181df0c5e0c6c9d0829503ee0e7a0efc6f705e602749e386c50d9a1b540ef81cf062107e690493c708720bcc37b93dd06b248a4306861704ba07bc0b1809d128e049c27f853d07b616bc0e241ef86260c5c009823903fa1b6c9ab41ed847a24420f1c6b50625077e17983a70872077c18986b5097e253a0efc2f324121bdc04e86d5143d076e53b801683a3)) (q (ReplayFast.packedGroup 6 0x2ddc11c836f056e137c9be854718261abc1df8847108a20fc425908b1fd21ee45a4820105de3fdc3f29077078a17d40b983292122173c2ed94f3182e07740ccc6bd22b616dc3bd83cd09a1038e0e98ac301c62fe4168819481c72b0c07182d10029038e28680e3182608e45618807108a1ecc358852f20550486071937d1825038e0e9823917f22d2407180e516ee171c04240e595fe44b2071cac305a208e41b783bf108a1ecc2cf8bf9002a43dc3b7894e810b2ddc11c836f077e212c3dc88490ee220fc7f48847101a211430e86af0b2225644ae8b4904023fdc3f280e5078a0f0c042824b02e6133c114832d0e4a1c8c3a98773024207740cc94f30b4e038c9aa412d86de000c01c8329040241da086c10d04be04bc79a812d0515043611c836d04be1ba460681d3100e04bc42482f30ee20d9c3ec810d063e0d6c0b681b3032e0da45cf4367981a4c0400a828b06ce084c8498bf886cb02ac79a412d8dee0bcc3ec825f025a3cd2168c239100e20fc7f4836505a2097c096c0ab12fa253ca41812c85a308e416881d3001e4274098897c85a308e440388490ee220fc7f4825f06ca0b4437b810d05e60c7c1ad816d032e2e7c3538bb086d323745d8431f84ae04b635f812c85a308e4403883f1fd20b420cac239100e20fc7f4819505a32ddc8698b48832b097c11c836d100e0d9c362828b002a212c3dc88490ee20bcc0c0831f05a201ac08581951e5d0c7e179818108da42740da8358832b2d2437b810b0f7e00140de942f1bce05b474c86bf0e3a065446a831f0c9e139c389845d1f250b4611c836d06d20b4416a8b9b16190da61e283c706fa1afc1948b910cea0b621b3c28b06ab000c03583551f990d965a490d306ca2dda086c23906fa0e8c08643618c02185414982b286bf1bd436088ae851f48b41479513257217cc21d839e835706ac71143578336459440b435586aa3cd47aa87330b1a3f2a1aac6c50dbd0d4e34d84d305150cfe14580ab09ae135431d87390b350cf6145927501550cde40e89da865f0ebc40583b2864f0acc0f18866863b12f421a4025804200941b4411d84b20262023c04702390c6e02387988093011c0244317808e42a2182c0470ef10bfe02388f485fb011c9e14187808e061a174c0470f690b9e023948a85bb011c66b42d3808e324a165c0470e890b06023952a857f011c7fd42bb808e39fa15bc0471ff10ace023837a8563011c59e42af808e2c2a153c04716050a8e0238a0c853f011c4d44299808e272a14bc04714390a3602389ee8517011c2ae4281808e2fba13fc047169d09b60238c2484d7011c5434269808e2882133c04716f9098e0238bca8483011c588423d808e2c6211cc047183108d602385588463011c517422d808e2b22113cfb31f52139c73e41f18456174a055c0470abd022e02380ab0506022c64941ef82be15c20f1c04711f506a658a808b2a3906960028816833f2a54549819f0ace2a3a0cfc1a50782067a0d2ca930ad22a5a0cfca930aca2a420ced12d27ba0dcc0da808282ef011c2698690825f011c0d240cb808e157402bd3dd019650ac37b82f30fb2253c023855f0c5a0fa437b82f30fb2193425c86a704b611ac34d86c300ae220c46d867f01aa553c5d4831480af18b43268056825b011c60c8ac3021b418458640cb8dee0bcc3ec897c81672cfc2b28b4880bb0c3caa34047887e11d4390805d00e6011c0ce894e80e71b14035833c808f0174023894f261a04b406593e680bb11d41ba87210d2a01cc037810d087e01b402e86a1204201e61d68f2480bb11d421f872100ba18ac03c87d5129d01b6037807306fa01b203cc6f303c62e8a02ec43f00de01c423a872116f618ac2ad81a90982086402e80b3204208c43ea86832a1a0fbc03c894e816701c40378b7b0ab6130423a81a90e4229da036c9d90c9e1a84a59405d8e4211d45bd806d0ab610fc086837506ba02cc02e8b7f181a2d44000824706fe12a40978bcc821b2e3c02340b38e160434023c581008e01bc039847506ea074c390862b0faa1a841d880b2808f1c8434a847516f618ac98686f30b021ec409686b50072011c0bb419d8e4211d45bd930d025a1fcc0bb40578fe6015c296412d8e4218ac3d8864d16f61bcc35a80610a861b9c33e8b250e6229c2065c72108ea2dec315930d0de60344065806f0b5604b20bbc1770ab5032e3d8864d0d42032c83d4177866605da096c333025a156c0bbc54f02520864373847b153904b63908b7b0aae067c2ec9072821b11d41ba835d16f61c8434a805d021a04bc2ad81f1002e15a494c856f166e1e9c5fa410d88ea0dd4086847506ba1c8434a870b0c5601b42b4857f129e1e4c5ae86c5174601ac0ba83290dbe0c9c2f3812d28d1043623a837506ba1c8434a8b7b0e16017431586f3129e1b145d1806b010204340bb86df067a411c00a855b098e0fbc261823114ee2dbc6048c071682091c116412f8c9a4c34a4188610a5904363798ba3106206742f5405d91da04bc036930d021a2aec5538a9b08ea1c8454a805d054e131c24f8079026701ac10c410d825e01b49868133154a2a6434a8721021a0d8455f8a9306fe2e3c561949b06523d0456f4133825e15a49868133171e2a82099d30d02661b043628cfc82671bcc5bd87210ab611d409986e3043205dc3ec84c70aca) (q (ReplayFast.packedGroup 6 0x4862b58084802b2e3c00a81d309a6014436280c30d360482061c69b056500565c78acb0022161c55b4011802a28c400880c3145205ce2b2809e8187005451880c307822892061c0151462027c2b38010802b10f45154011833e004438b80c2802326940288a2b071200541598011030a074c75e4015934a01440b987b70e520efc2fb910d128a2a941f4801482e701441e183290d821a6c179871f0a5604940018b1b128a0d7c3bb4151a2122ac2028c15106da0dbc1ae8741278e496c0b983a700a223ac0bb808513862824a9f905482ef05441b7874100a2014c1b68173074e05dc10f8a0482ef0dbc08d405384361b14029405186ba0dbc0a8874106da05cc1d3836300a205dc1ac816d06fa4f1c92d86f7134a067c4d586b9290215ec42889a30fea1f644d0417786de1d040a8836d02e60e9c128825b04ba26944d587370af6268a0b9c35d203a4a2c896825d134a1cdc4d1857b0d0a26aa0a8c36f008102f626d80650179051e0cd86f705e6074c1458151023e339c69986c1028e0ce436081d30dee1f9c0c0851902ee23548448588823f066c0e9811e82a30a2c138811f800a0ce207ac02b024e189a027c62f0cda0c9a020c04104e2013c13480610d8a07aa068c07700de152c2cb404184e2013c02080610d8a1b0c3c7819924b60934170874101a23ff4a62815081a3193c12686990c5e064430f86cb02e5013e36080608083030c159804f06c601040d180d080830df402780c300c21b0c02040d1808e3e5a061c71f025d01860f082710e3e030c03089cd0ae626f2030c061009e034408f8363009d03460f0871f04e20344061c0f500c2078438f81a3009e030c020c1e30082047c8e689aa818703d40f0871f033209c40618673073a078438f819901ea030c36b867324b60934170864f04e21ab411f80ab075e53147fe861f0f4603c446a40c3a4b60934170862f04be193c0d184bb1b1202ac06180b7092a226c30f40c3890e361c6de8d4b075e473c115819b18f6037c16d8d6f018503d60f0871f13da3fc468640d193e2159c042406183c21c7c138826900c2176c2b9856f051a46143c7406183c21c7c138819924b6018414c804f04d20a5c31e926b048652e414f80f50d720bbc0d1868d129a03440ff85b9064a173c19482d903d715bc3c740d183c21c7c0cc925b053209a402780610c7a52e414f82e10c9e09c4a65873b075e03442b9828c81eb0b8431782690c9e03d4148406183c21c7c134819924b6193c138835d03c618bc170824d0522018407acffd29961cec1d780d10575018631782e1049a0a440fb82610c9e176c21584bb085a02dc07a86a50d6a018498883128333068c0278249033209a414c86450d724154177926b10aa214c3ca894d03f20aa449682968333013c0cc836321c242344258859077e460c82a89f914360fa48c689e08333013c20489cd131a08040cc8623107e26ec8c183e9137d07860978b8f03c2496c02783230c5e07ac9be820114364e744e6420186c609244c686450c3a49ac06741eb849209a414c86450d724154935885510a61e544a6908703f20a5a0f0c6e90c9e04bc31782e1070209340c880b704c20c2401c85ad0e7612545a2404f809e09c20eec6c30bbe1b82027c04f171e27720ccc24907321914349419585ee0bd427183cf0b950646327862f049a0e0405b861e80a71bdc1b9805282e702dc25d412d93f21f64502412184060c0a043d2910626021c0ae9428810b283c60680850a1a077411c836f056e1b1409080ab05160fa426f82d109a6304c34d86af077e2ddc4238845107e422c7f48b4904023fdc3f282ef20ee17d4125817306520cac84885cf0bb653cc60b819903d5048609080e3047242740428cf902620654561837316ee4df4609836f002a460c42587b9107e3fa40ee8f2f0a6a14dc358895912ba2d2410087e521aa41dc1e2816d06564874086c0df032102160ee812101c608e45fc8017010a4274797853305be0052042c10d0242005c11c8bf903ba038c1b7828b0156137c16883e91586304c04286f704a20dcc2c28866821b077409080e304720434561812d17f2005c8b98f3506ca3cc41b9828b0a663f6c10e412d81c60434561823922e63cd41b2837305163f6c0968c1283bb077407181e1047201ac8b941dd81c607840868ac303ba08e45fc917306ca0a2c1b98fdb09be08720f0c1dd051602ac36b86cd09be151c27790a117f21a6c10e41dd8242038c11c836f03ba2fe400b909d03c2137c16fc2d115864df41b9821d810a304a0f0cbf90a6208e400a8fed0d62460c4228849129e1ecc395902b0b1e0f7425685a10b2a1e7c5cf41dd81c608e4035909c824325f416f8c0d03ba29ec07186c5024215d45e2864d015633e453d88d50cda12fc43d8de70e3a003410e800506ae1f5a090cc0d01c607841458581088e193409041e183c22352090c6c501c60b442698ac30b461e8409042df981a0774071836514ee078625c858083bb038c11c81dd0516151c4be41dda13a01ac4be412194f62ddc0c283a903c1038e606823906de038c09081dd05160d540e980e326fa304c0728b770472077400a94a3107e3fa4145810b02420dbc10082df20ee0934170864f214a0ca416481b9063e1b5c0358a9e863f1b14848803d0bb617fc14341dd81c6048428681d301ca) (ReplayFast.packedGroup 6 0x20240ca811d07690246066828b0156012402f80af001e45944be858109a63b04308852508e6065404882b8819b033400780af03a6459400187d70c0e0ce2066c045008102d61598312809301140e9800300920ce402080b50d3a017c02281d3015e459419e8bfd0e1e0eba024c0af016a017c02281d3001e4594303804100921f5c26680ab08c611cc1d540b5808a010400781d30006069c303805f008a02bc8b280490fae13340558469066e2e3c081405f815e003c0a04045808a1a6c05a800f019a181c0e980af22ca000c360805f01560504266847308d2038419b8581068217841d981c881c302bc8b280b500be4f74023405fa42e057402f40b5801e033430380b5015e4594001828b017e03843608d3481c31a6c022c00f019a181c05a81d3015e4594001869d028e038414580bf04e2048c46a8f350cda0112070c133015d03360e98003034e02bc007916501c202ac1458141019a011c08a813389a621e208ac63b101222242ce40cd81c2000c0e9821f034e02bc099814510f201bc08a834517060332099c0e10516074c00181a709a6045400181d3034e0d141a68b8f1ac90456007828b015e050405581d322ca000c2839275101211cc234859b066e192c104947881c3074c19c8002801f1bd42c080e10972003a070c6f50dee02bc1ce882f0b022cb41668cbc801f02ac00740d781ae01940f98c3c81af11fc386859a815f035c4b980ae81af000c0e9828b19cd017602e81ab1d25001e003858d168d001e7578f571c7e3dcc0038f8a801303c407580f700e202ac06b81850362488400b82b31316075c00485ef082d035e02080f10ffd034e1b986f701a6181c130815081a7035c13080d281af094480e834f0e3e094437b83b311120b8435480e103424d3405888da81a709441b9901d04720eca000c1ed0001033e30a8200813f0d1c009409b8eda071c001408d8d8a151c2278805011a444421885e3046d023636285470fb2113c4028503213e4de415685be80bb06ac0d78e128093181c14587d68007026c001808d0091004636c8a7880071bdc001819f00a21d040e9909d1e6a0dcc00888071092212c3b887b9011a160402e816d0696065c3538a57087a296a046c003022901761b981d30dee160432687f900ba180c30b8871286e1f5c1be830f1a260f1202ec00503a616043fc864d011a129c3eb867900b9000e057800305e61bdc0fb40038006026c024ca55013e15a452640038e3e02bc0cf80510006033c0998048819f0ebc101911c815f2e3c4be409b815e291404d81731485026e04d80af148229140cf8051047a033c37f883f013e159c0c8936506fa508c3a040cf813602bc0cf8a4b02ee2862057c23d066a067c028950f06fe0bbc05783a9222902be04d828b0229026e11e8135002202bc31a913703f63f6c3a083dd019e0bbc1bf819f00a21bfc88a809b02ea295a067c135002202bc3a08fdb066a067c0288a3f0bee20fc8328fe9148a034c1dc8a4b06fa05a4a8040af847a060c05782ef06fe1d040678335033e035c88a40cf8d821d040cf82ef06fe1bd409a801100a218749ce911702ea28dc32b82410b320bd417b820b019d09060cf84c709a63aec53640cf83a61c7c1b240af83060cd40cf8051148a033c1df883f20ca3fa4360874102ea02bc1be81690e31060e11e8241033e01441df883f1fd20cd40c18a4b07521f920c1c19f00a21e1c0c18a448483067c02880cf2a1e2a1211ec19f0d5e1a2419a8051047a033c53a874101ae0c1a11ec13526fa004204dc051107e3fa47fb85f110961ee441f8fe9108e1f441bf8ff7048617e422d809b21020a4a09ac19f00a2091c09a823d14963fdc846884b100d08f60cf809f070a014411e86870d16498c498423d833e15a48418a44826b067c028813504be0cd4159419f857e067a088c23d0e2e1bdc179811104922c4c5458625002e1f64a4a8b07000215fc3588af1209e3fc45874111847a1c5c028819d04822a3417986f7161a201c42387d102221b143ec869b03022bf492d856715ea511457684b712de1942088c717022109062b4823d00a2067438b8240833b0bcc37b819d06e60394009801d10cd090656d8a89100e20fc0ea851702223fc4531423d849609043428017047a15bc153424b84820a9c1d387f704790906347823d048215a4157424980a6005a11fc1d105b1051e34d872d028d08e6360873c814f18ec053421d8dea08720d5c1ad0355022ea7e808a812714c404940e184aa0382108c19b042100de351803681431354050423186fa2b82115c6c506f1029e01180a6843f066c137421d8c5a24ba10dc6c51041080601d8ac083ff18b438141f98c5a1eaa0fbc7d9051507b65de8b89287a098a0f5c443088a2e2a0f0cf971cfa063c77141a381561604231945a8037006c571856f15b1067e5c7826a8023004411841998c2e52f20c8cb8f1a61060e069874082ef027c0bb883f03aa256c7f88569068505de0289183077e29a4403937d144d047e342811e824320540478183021e07b4792411f833641049b481850156227c316897d0b021b1417f860f00b10056047905c80232e3c008801502422b2a00ac0110ad626945c78011002a047c090c5831575047e5658015802a004402881d305164274159811f285e0e440904015802200542bb80150022)))) (q (q (ReplayFast.packedGroup 6 0x179c2ed86670cb602740bc8f2b10e2111c864802f09120b8c69388d5201d030e02a8043014201ac06188d50086030c03d82b30142015437b82f31e0a1efc3c581c50a42122416a8aa881871c4c9bd40a18f16253a03dc04300d30acca15811080ab010c15987170195002e00589ae808700dc021805516b600dc2b08c7300221c7c36d828b01560cf42699445129d015601b80430ac21efc63987750022458c18983190d4a0154594871f01aa05ec1d689d901b901562f1823a808700dc2e1804301e2483c85d8a5c80872e3c2e1801122c6078c01b8813026e193c021804d0626320c35286290bc6166ca14927b24122d7a026d0bd21761b6407c80ab0c5a19fa021c64f0b86004401b805516ea42f485d891501d627fc1644011806e18543068011008601a46398561009a231c89381a914f20fec03886d9190501a60218011006e01ec38f82b304b60bcc03480a10153032c3eb40a18c1a185430288c70eb629e203dc0430c1a185403d88c7035101ee0088037204d010e00886170c1a185401b89fb0d5201ec13d82730fae026c38f85d101560a2caa484c308d21c4c54e85e90085026e01b83ad13b2072203dc6170c1a004430a803718e6158413a827900f624fc199810b051d004630b860d0c2a00dc5c785c3002227ec12782530d52249c1d689d9055a026c08181e101d202ac145833f026203d41f180a1040a01ec98e945b08221e0a04dc0110c2e18543548b8f0c1a27ec4ec83ad006e09ec1448273018e04c418a809b0f51004600785c326022e3c3068605006e0044159808d04b6097412b82f30186154c034867f01f2482446686b5248e073408c831501f60382034c6d90bc60e4a008c037026a02a45c780e900d204dc89e8013002104de01b83ad03c62b4a034c00f171e185c30a80372856096412a81e310260a2c0558063290608144a78831032a01a209ad0bd0aa649ec1898319106a50a2098d0bb0db203e49a641278e26042e36c934c820742f48aa40e9962a091490489b6818f185c3068615051209cc58a82452412086418a40c38c1a096c12b82f30b86154c9ab824516d102ee53882ea815303c4893409b85ee094c30686150c0a02ac145819501ae48243c1408d868a0eb412682b2806f003c046809b06020c2c01b80a90186166405586010e2602ea061c6a309ee14e2054c03701360c1436286cf03b61c4c055409b806e026c1828124813700dc08583050dc600dc14584f702161a6c28081290156023418288ab0dca17a42f386750a86196c33985db00da218404d9291089e040c864802902ae0a9407480a92336030c0f1832703fa0b24188824305da031c13f826704da098ca42822c818f2484380883f1fd20cec5b98b7f21de2de204dc1c50136031c1d6410b806e0a2c09380ab011a0c1434c869f171e1f6402b9291002e32240e28913075a3f8c16182bd021618fc2c28326820f0854200821681771bdc30486f50dd21b6433f8ce103c60b0425d92a9053a3392046c08d0c5a4bd40af9021006e0b2c132828b0a02012c6a280bb146a0bd446d408d815600de01b92f5011a4a4400281c5020d02363628107006e33e409a84d30a8e04a48888131109e04dc46b85e90bce2b9c0464135820e4bec00281c4820f000c8b281a4806f00dc8b2800303a6069201bc03718d20c2c0028cf9011b071497d9291020e023201dc6f706c100de0af9021026a00dc3628139061e030c01d8615295104e60af80370d8a1a6c06781e31aea2af409c40cf819e529a09cc6c502be35d463e8619027206e44b94135800a2e3c0af8133a04209945b340e79cfa3ecc7d88f3f1eee390c0178153084a088c07389b0825b1e6c5dd4061875a0182091cb390221006e1628b39003501e64ec8078823b18543048161058e1494063815a8237135414541158b864c04264815f015d042e31d824d04161794233916f03e60ad461e4009836a2dd4004896481ff005c07f41039a32103421886e481c30a2c002402580520092066c3a5189102bea4682dc81230ba44a7408595f62c22028c05103c5019e1408ab3166a4182028c6a90759012631981de808f06b474c404180820a8c0208b8f023609a2020c049008e09c4020898880930884023404184e2019c02880410092014c4d2406780a2012402380670d72201c41f81d5292640bc2b9925b141608344f340678092270a028c047000615dc13840498236011e3a0804100922e3c0288271033a283c02387f912690126020871704e201444f08623231a211c3e8878d0092286c507827100820bcc37b856508ae04b2024c041033a26ac37b80670c5222ac0f481f507ba1adc257925b13e2095c1f384fc808b192c360884080670124055800f039a024405784f30932018400b84df01360734075804900661634757851104224bdc0f34033802e3b847588faf21763e34019856f0aca0212019c14d007e137c0cd821112ea39ec3b1815f0a0240847d38f750066107c0738044815f01844a7409185160122030c2ff0091017e5dd84c08093017c02486c50b15012602f86c50136012400181cd0216018202fc0490006017c04d81cd0216000c38b804080bf026c0248003039a042c4f640498336003a022c22920e9003e5c780cd008a003c057804900be074c8b280030122069c4be828b0156134c7608611067a) (ReplayFast.packedGroup 6 0xac48778b3a802b0034001862f066601d4002800f002e005408781bd037e4a4460089d900f2053c330867319b2257ca14808705120c5200ac62f066601bc00283df02d60424008828b19f220da008c0030c9e19343ed400f8666001436280d1212204ec32d803d10c90036199806f00ea00141ea82f102ce057c08081d30d0a07940cd8231174a45bc007821b001a08aa007c33303361a141188ba5002e001c00d894b0ce6491ca148205062a09dc2c280aa8017480416e400380060614002400380420044005800501a6227c001800f00ba25ec82d806f1dfe0334142834903ed003e00880050006005408f800e802b0054002402180220014001810922ca467402e401f813a1b92008c01122ca001408483b311120d3c1a3800b01a6227c001801f1d220b9c04f801d11aa0b2c0b782ab11b60c44337817a803f0014ad68011800a0d1c44f80110c0e00846244011911200141a8800b01a6227c008801f0043068c19780aa803f001423393b0802300141be800301b24f8404481cf2001002e002800b068e020a007c0471e45002e002812100050016005862f006e007c01080230516001422483e309aa453406040058016007c0e980e5000a028c005801f03a60394002800f171e2762007c0230516004400780210d4e007c9808027005e0094271840d24ee102a013c0230516008400f81d3001618bc00884fb08c605540138ed3036e00ca013c01f03a6002c00285c30c5e004400780230042118c2cd8649042a45bc0aa828b09ea1a9c01b8027005604f44a740258042002c00f81d301ca004401b802f09c600b401281f3022a061c85e877c805f008400f81d3001618bc008844b1da605548a681b712ca00ca016c0230516008400f85c3260200dc015807f2392233493d896516be01f2013c4e30df1008e0138011001e0084353800b003e074c072819b0b864c04002862f006e008c14a8025249a03c426492dd041e42ec0ac80b913ca11243e6815500a227640f04023801e0084005802f014e009c00886a7003e074c07285c3260200143178037008616ec0c3802301e2132496e80af02b20bdc271806502aa16241d689d9005a0122021c309291a1df2017c02f004e0084005801f03a603940028011043a0eb4082402f806e3112013c037004e2d34013800b006e0a0c6224027803e074c00585c3000a00dc85e85bb22de49ec01080e52602003c31780110cc6029c33a86790b361cbc8b0844908f20c5c313402181560084011cb8f0016007c0e980e5000a00dc1d689d90f510086005801f03a603942e19301000a003c31784c903864d440ac864b075a0732002c00f00161aa400f803703a64c042e180e5000a112c22484e30042132408a81650625008600f81d3001e002c354800508961124271864f00221a9c170862f006e0a4c01081f303b2082c0ac81190d3a02f4a26894e800b007c008864f00160b84980800f0d5218bc01b81c3294e0a4c18481fb268a00844b281d9063605240ac8235278a00dc61b800b05c20a6c12f80050fde200c23b8555028608a45db4021801618bc17080110526007c00786a901d603e4a6488570c15003e00f80370dee1a9400780ab19a2325c0c7818d1aea02bc62b400f8d4a182400f800b006e003c01082e12906008c098831317e61a8c34c806b05b200f448081b90239008e2e193010c124eb490488cd007a2fca010c6f50d4a1bdc00f803713b20eb46468cc3031e06346b480af1895007e0058037001e4f7400f8b8f0042182430986a50046009c6c49483097223f4250879b11420e7400b813b00c1009e01080270516008c3528609003e002c01b86e9024e0c4c5f982d90bb620c2013ccf90041008e01080ab19f1008601b8023004202ac3eb40218016008c013862f002200842cd801f006e02dc9a884a50c16532436c85db050d009e0118b8f0016003c9ee809b075a045a010cb8f00164f7432780ab0041008e5c7800b001e4f7400886a70046193c47f809a8047007c00593dd0c5e004401b859b08961124271802318e61f5c16e812703f1008e005862f0022166c225844909c61a9c5c7801f006e0a2c233846308be18fc06b894f09b6046408991c8803f002c9ee82e1171e007a010c9d9075a3c8a00fc00b006e4aa404d89d901160372005c0370086007c00782b30e2e02a4007804305660bcc9d9801105a64c040dc8553004201ac0058073122a35ec772400b806e003c02182b30dee0bcc01087d905164ecc2a9801f08ee01a405f82a100220b4c0dc81bb0336008c01386d917da002a013c60b218e0b62011c03700860044169800f03720acc37b82f300421f64145806b003e1fbc05293b30aa611dc05f80df0376050c9ec84d90a4e0bec28680690132162404e81ff02e213b46488093186e163416b87ec8043008c145800f00860acc17993b30aa6003c00b804305660bcc9d98717003e00dc0104023801e005c02182b305e64ecc2a98717003e00dc02b8021829611da00fc00f008600dc0138b8f234e03c49bf948d0c5a008c010801f0566170c0ec82f3276601642dd82ad0102253a013c02f0086009c38b82b2805f010c01b80f3062e0bcc9d980ba804f01543df8043002200dc782807b05360acc37b82f3014201ac362869b025a136408680c31e1e0c5401c909112d616ec114802711ee)) (q (ReplayFast.packedGroup 6 0x253a006c62d000e101c945901d002649441f1886314f1002e003800505e61bdc1a3801d000a001c00181c1037e1c5c00582ff113a02aa005c007000a027c1be800111aa0b9ca1740098002001c0158737023615c2001c00100061c7c00386c10002001404183470e29000600282f1000e00140048001001a003c00580f70202074c2e180e50b4a0bac17983150c9e0b3c7fe85d7202d002e000800d001e002400380050202074c2e18b090015003e0068001000a0f54003816516ea074c9198717122a4c048108ae91dca253a006c0f92176482400082250002002400380050202074c2e18b91001716ec09140018012001c37b8005001a000490480f90cc219cc08081d30b8642ec81880e50e2e002c2dd82f30fb20ab4372894f07da02ac90b400da17a198c00280070cea49ec07b800903a603940d982f3227a02ec538834b03260b3a000c0070dee001400081d303661c5c17987d916cd000600081d300170024003800503662e6c08882f305160c544a185ee8003002400386f7000a05b40b286d916ea0bcc89692330c162bbc53c8f39203a0d7418487c503a605f438b8111001a4dd4145800b0bde08cc083820f08564064014888326de186c26e850d0002038c03381eb044e006417e40018002003c2bf86be801f15cc0734001800a05b4000800f163e00d4551400f8ad21afa006c005000e44b479c82f316ea1bdc0068883009a02ac27a8484801b0024282800b0a160f4c64e4009800a04240af812b000e0bcc37b87d90d0a074c0d98132800f001c0028c4f000a001c084800d0256062404b8095011e00240078589127a17ac008864d097e12f418e81dd107100460048005000e04240c48097012a003c2c4893d001a04ac2f58b44801f001c0028009001a1a6435186e90ce619e400780cf03c635d49a5805f0155003e187803a8013001400381090312023c04b8a33001e001400381090312025c004800b001a04ac00886990d4600542a39111212210dc2924015971e00541ce80168023003c00280070212062404b8095001a04ac5c7894f0d8a3d042a3801e801f001400381090312025c004808f012a00340958b8f06160c34180813f03c628cc6ba87d9129d002e31684808013001491080070212003409580ab0c5a012a003cb8f002a003400280070012180430486130d321a8c37492210db61b640058011073a19fc00b803d0a4a06f4519800f0156138415684030d421bf2007c0090c2600440028b8f002a001c37486db073a005c01e81bd1466043c0c486010c121b6433f90bd00161a649e08c490036003a008c00b00121a645c78007063a1c4c010800e80172e3c00380090dd21b6c3518015000a502c08793d9002e0e7418e8bf280132e3c00380050016008c00880090fc20092004c64f0c5a0022012c0ab171e001c005801b000a008c00886210c9e003462482f12042076406281888047002c5c78007000a0c74389893900431fec00d80ab1891006e15983090c3d002e5c7800713b20eb4005831d0e261fec0558f228017002c008cb8f000e005400686cf0d8a1b5436981db20421a0a005c0050c42062404b808f1466003c316800a801f2e3c0038331000a488410782ad075a27640558f23129e0f549808b7528d1002e5c78007000a18840c4808f012e28cc3f083312442083c1568643051620c44a74009800a20dc43286310da619ea003c009000e2aac01080b4800f002400d82ad002a001c0058017000a00349a9800f004600942a180110dce257ca14804f062a0c4c33f82b304ee532c24a8952804b03bc036814e8047001400680150012001c0059353002e072c007c01b000a0704007401b803617a411794290629006e0f285db0325003e1d6864f05921cec097808d064e0c4c33994288017003400286c521221b8c33385db0a860a1c32d867500da002c1d681bf03820664467400ba1221b1437186730cea176c143800d0a860014005810f037a502c07e400ba1221b1437186730cea00342a185db0016032410d400b8d8a066c00280fd174a1f82003c009002a003400283d505e204042e1902103b203e400380170d8a3d54848803d0cce196c43240078336002c18994290bb60a1c036800680170acc0c390a503ae27640034009802a001400782b300d6002c904927b2602483c004821316be3102005c015001e00140058015001e01ac0488015001e01ac159862f000a2d143268cf90996219200ac1d30005003e002819b001e005462483d505e20404904927b0b8602144ec85bb1295005618982f728160012007c3130516151c3528207000a1f84048400d800a01d40378333001a0acc77f800f19060c4c2f1942902ce153c1458c48801f04a41458333001a078c159815f02c604a40928003002a003c0f740158c5a08d478d400d8c5e0034002801b0cea197c37480150da2219200ac62f001a006c33a80d10cee005417092a90666016c010815f025203fc14588d4803718bc0068333000a006c4af94290dce198c1f88021862a09f4189401b801a059c2a7862f002a0b844ec92a905163c8a006c62f002a0ccc002800d0bb6192436186e502ce153c1458cf910c900560228004801b00542a7828b001a00540ae80750666058c0f280030a96005c9be8077000a17542078e991df63c3c7828f29064225841dd85150166) (q (ReplayFast.packedGroup 4 0x1bdc28683530e6e0e5416c806b06123cbc7958f2305f21094a338bb91c5223540e5848d0a4212d4251838b0f250046006800b0002001c008835309d6004400382f3001600341ca806b000a000c000817f0e6e0d4c28682d906160c240098b9b2066194c0de87bf29c224640c58f2f186a3ccc7828e9911aa00fc483401385b20c24002830b000e05fc39b801b00d60bcc37b87d90302000411f85b30c923fc42e484030a42148c35a8513123200c406d89531e0a108c7998e99007e07c2008c003002e002c00080110db219cc36b87fc8023000c0038717002e003434d800b000200140be817f05e6004400c806300260ab4324865323b219fc31680ab11aa02b436d8314803707d43e2401987ae10144a74013800e002c0018001001a004453c901d0c16005c34d800502fe0bcc03180130dca23540e8880b0155004e003800d0d36000400584ef01d90046003869b000a05f4000866d0cc2004c49580b107b2004400c80ad0a9e1b6c3ee88e5170d006600380130dca0c2c389831a8023001c002801306961a6c0bf86f709e2117421983d1086a1b92006c00b0d9e0034008800100061b143668017001a19e446a401180021e5a006c6cb0d9e1b14005800700061c5c00286f7051602ac008800c802b001c00287170dee00461a5800f8d4e) (ReplayFast.packedGroup 3 0x208001000e1bdc002800304a20dcc04180d30e3e014c2b8800f0155000e0038005000605fc17980010012020c1a5834700161cdc039803900d601c448a81d10c9e0b94a58400b8006000400380090106002c00a80aa8017000479a4009800e000c38b800502fa05fc005800d0d36004433c8013002e0064003928b0011006633a866f0cc6001c34d800502fa0bcc000892b07b20064056854f0a9a1b6c18a8c67170d006600280070d3624ac058834b00021bdc37288d506660c240558b8705f2511415a4013800e000c00080110cf219d40029339001a002c0bf819b05e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34302 : (runProg 6 (evenMask 217) (s34302,get4 s34302 0) p34302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h90 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34302 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z935,(R Z4871 u78 78),Z935,Z935⟩,⟨Z1797,(R Z5801 u112 112),Z1797,Z1797⟩,⟨(R u117 Z2739 117),Z6858,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4052,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1115,(R Z5040 u112 112),Z1115,Z1115⟩,⟨Z1974,(R Z6110 u16 16),Z1974,Z1974⟩,⟨(R u120 Z2909 120),(R Z7154 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),(R Z5278 u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,(R (R Z6348 u16 16) u64 64),Z2180,Z2180⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7428 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4730,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1555 32),Z5575,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2416 47),Z6578,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3501,(R Z7681 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R Z4903 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z5845 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6936 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,Z4142,Z249,Z249⟩,⟨Z1135,Z5114,Z1135,Z1135⟩,⟨(R Z2024 u111 111),(R Z6176 u16 16),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7226 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4528 u112 112),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1349,(R Z5429 u91 91),Z1349,Z1349⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7456 u16 16),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4758 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1573,(R Z5688 u112 112),Z1573,Z1573⟩,⟨Z2576,Z6646,Z2576,Z2576⟩,⟨Z3577,(R Z7762 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4956 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5982,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z7004,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4210,Z304,Z304⟩,⟨Z1174,(R Z5170 u109 109),Z1174,Z1174⟩,⟨(R u120 Z2068 120),Z6246,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7299 u16 16),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨Z1472,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1472,Z1472⟩,⟨(R Z2267 u60 60),Z6462,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3375,(R Z7538 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z745,(R (R Z4804 u78 78) u91 91),Z745,Z745⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5727 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2647,(R (R Z6700 u46 46) u64 64),Z2647,Z2647⟩,⟨Z3635,(R (R Z7814 u46 46) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1077,(R Z5005 u112 112),Z1077,Z1077⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u120 Z2893 120),(R Z7076 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4334 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1212 120),(R Z5220 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2138,(R Z6312 u16 16),Z2138,Z2138⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7365,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4650 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1503 32),(R Z5543 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6526,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3425,(R Z7642 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),(R Z4848 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5767 u109 109),Z1734,Z1734⟩,⟨(R u124 Z2701 124),(R Z6785 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z944,(R (R Z4877 u78 78) u109 109),Z944,Z944⟩,⟨Z1808,(R (R Z5818 u109 109) u112 112),Z1808,Z1808⟩,⟨(R u117 Z2743 117),(R Z6870 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4082,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1120,(R Z5065 u109 109),Z1120,Z1120⟩,⟨(R u47 Z1982 47),Z6122,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2917 57),(R Z7173 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4414,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1325 90),(R Z5287 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2187 u122 122),Z6362,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3206 u122 122),(R (R Z7433 u16 16) u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4737 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1559 32),(R Z5656 u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2421 47),Z6594,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3527,(R Z7696 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4912,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5862,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6942 u16 16) u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z270,(R Z4158 u109 109),Z270,Z270⟩,⟨Z1151,(R Z5141 u112 112),Z1151,Z1151⟩,⟨(R Z2028 u111 111),Z6198,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2943 121),(R Z7247 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u90 Z482 90),Z4550,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1394,(R (R Z5456 u91 91) u109 109),Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z6426,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3331,(R (R Z7470 u16 16) u46 46),Z3331,Z3331⟩⟩,⟨⟨Z722,(R Z4766 u78 78),Z722,Z722⟩,⟨Z1599,Z5707,Z1599,Z1599⟩,⟨Z2598,(R Z6658 u46 46),Z2598,Z2598⟩,⟨Z3591,(R Z7772 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4960 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z5994,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7023 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z316,(R Z4224 u109 109),Z316,Z316⟩,⟨Z1178,(R Z5176 u112 112),Z1178,Z1178⟩,⟨(R u57 Z2086 57),Z6270,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),(R (R Z7303 u16 16) u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R (R Z4622 u109 109) u112 112),Z546,Z546⟩,⟨Z1479,(R (R Z5487 u91 91) u109 109),Z1479,Z1479⟩,⟨(R u124 Z2276 124),(R Z6478 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3384,(R Z7574 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4808 u78 78) u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1659,(R Z5733 u112 112),Z1659,Z1659⟩,⟨Z2660,(R Z6727 u46 46),Z2660,Z2660⟩,⟨Z3644,Z7835,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4010 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,Z5015,Z1093,Z1093⟩,⟨Z1961,Z6054,Z1961,Z1961⟩,⟨(R u120 Z2897 120),(R Z7103 u46 46),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4346 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1224 120),(R Z5228 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2157 u46 46),(R Z6320 u16 16),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3105,(R Z7384 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z592 68),(R Z4670 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,(R Z5551 u109 109),Z1510,Z1510⟩,⟨(R u47 Z2404 47),Z6536,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3441,Z7646,Z3441,Z3441⟩⟩,⟨⟨Z864,(R (R Z4852 u78 78) u112 112),Z864,Z864⟩,⟨Z1755,(R Z5773 u112 112),Z1755,Z1755⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z6792 u16 16) u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R (R Z4883 u78 78) u112 112),Z966,Z966⟩,⟨Z1816,(R Z5826 u109 109),Z1816,Z1816⟩,⟨(R u117 Z2748 117),(R Z6897 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4100,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,(R Z5093 u91 91),Z1124,Z1124⟩,⟨Z2000,Z6142,Z2000,Z2000⟩,⟨(R u57 Z2922 57),(R Z7192 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5296 u112 112),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u47 Z2196 47),(R Z6386 u46 46),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3258 u111 111),(R Z7442 u16 16),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z660,(R (R Z4744 u78 78) u112 112),Z660,Z660⟩,⟨(R u32 Z1563 32),Z5671,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6610,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3536,(R Z7704 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4920,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5954,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z6967 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4182,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,Z5155,Z1160,Z1160⟩,⟨Z2052,Z6210,Z2052,Z2052⟩,⟨(R u57 Z2952 57),Z7260,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z514,(R Z4562 u112 112),Z514,Z514⟩,⟨(R u124 (R u90 Z1435 90) 124),(R (R Z5466 u91 91) u112 112),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨Z3351,(R (R Z7482 u16 16) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z732,(R Z4775 u78 78),Z732,Z732⟩,⟨(R Z1603 u96 96),(R Z5717 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2611 u122 122),(R Z6674 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R Z7783 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z4973,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u109 109),Z6006,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2844 117),(R Z7053 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z327,Z4246,Z327,Z327⟩,⟨Z1182,Z5186,Z1182,Z1182⟩,⟨Z2105,(R Z6280 u46 46),Z2105,Z2105⟩,⟨(R u124 Z3086 124),(R Z7328 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4630 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R (R Z5493 u91 91) u112 112),Z1487,Z1487⟩,⟨(R Z2290 u112 112),(R Z6492 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3390,(R Z7593 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4816 u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1692 65),Z5746,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z6749 u16 16),Z2670,Z2670⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4023 u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z5028,Z1103,Z1103⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨(R u120 Z2901 120),(R Z7124 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4368 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1250 57),(R Z5261 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2164,(R Z6328 u16 16),Z2164,Z2164⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7399 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z603,Z4688,Z603,Z603⟩,⟨Z1520,(R Z5560 u109 109),Z1520,Z1520⟩,⟨(R u47 Z2408 47),Z6550,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3456,(R Z7651 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z892 90),(R Z4858 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1763,(R (R Z5789 u109 109) u112 112),Z1763,Z1763⟩,⟨(R u53 Z2725 53),(R Z6828 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z4892 u78 78),Z970,Z970⟩,⟨(R u4 Z1825 4),(R Z5837 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z6917 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z4122,Z225,Z225⟩,⟨Z1128,(R Z5107 u109 109),Z1128,Z1128⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R u121 Z2935 121),(R (R Z7198 u16 16) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4510,Z436,Z436⟩,⟨(R (R u90 Z1340 90) u122 122),Z5312,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2219,Z6402,Z2219,Z2219⟩,⟨(R Z3263 u111 111),(R Z7448 u16 16),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4751 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1568,(R (R Z5680 u109 109) u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6628 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3545,(R Z7740 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4930 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R Z5970 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R Z6981 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z291,(R Z4194 u91 91),Z291,Z291⟩,⟨Z1165,Z5164,Z1165,Z1165⟩,⟨(R u120 Z2059 120),(R Z6232 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3012 57),(R Z7294 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z523,Z4588,Z523,Z523⟩,⟨Z1464,(R (R Z5474 u91 91) u112 112),Z1464,Z1464⟩,⟨(R Z2263 u60 60),Z6454,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩,⟨⟨Z737,(R (R Z4799 u78 78) u91 91),Z737,Z737⟩,⟨(R u32 Z1608 32),Z5723,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2635,(R Z6688 u64 64),Z2635,Z2635⟩,⟨Z3619,(R Z7799 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R Z4995 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),(R Z7071 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z332,(R Z4322 u91 91),Z332,Z332⟩,⟨(R u32 Z1196 32),(R Z5213 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2123 121),(R Z6298 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3096 124),(R Z7349 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4645 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z5533,Z1498,Z1498⟩,⟨(R (R Z2395 u109 109) u112 112),Z6502,(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3417,Z7600,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4820 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),(R (R Z5761 u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2694 124),(R Z6780 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4042 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,(R Z5034 u109 109),Z1108,Z1108⟩,⟨Z1970,(R Z6086 u46 46),Z1970,Z1970⟩,⟨(R u120 Z2905 120),Z7139,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4390 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5270 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R (R Z6336 u16 16) u46 46),Z2171,Z2171⟩,⟨Z3158,(R Z7414 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z620,Z4702,Z620,Z620⟩,⟨(R u90 Z1544 90),(R Z5566 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u47 Z2412 47),Z6564,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3493,(R Z7659 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u90 Z905 90),(R Z4867 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1787,(R Z5795 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2735 53),(R Z6847 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,(R Z4874 u78 78),Z938,Z938⟩,⟨Z1799,Z5806,Z1799,Z1799⟩,⟨(R u117 Z2740 117),(R Z6859 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4054,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,(R Z5041 u112 112),Z1116,Z1116⟩,⟨Z1975,(R Z6112 u16 16),Z1975,Z1975⟩,⟨(R u120 Z2910 120),(R Z7159 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1319 90),Z5283,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2183 u122 122),Z6350,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3183 u46 46),(R Z7429 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4732,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),Z5580,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2417 47),Z6580,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3503,(R (R Z7684 u46 46) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4907,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R Z5846 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6937 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,Z4146,Z250,Z250⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨(R Z2025 u111 111),Z6182,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2940 121),Z7228,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4530,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1358,(R Z5430 u91 91),Z1358,Z1358⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3317,(R (R Z7457 u16 16) u46 46),Z3317,Z3317⟩⟩,⟨⟨Z719,(R Z4759 u78 78),Z719,Z719⟩,⟨Z1593,(R Z5691 u112 112),Z1593,Z1593⟩,⟨Z2581,(R Z6650 u64 64),Z2581,Z2581⟩,⟨Z3579,(R (R Z7765 u46 46) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4957 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z5983,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z7005 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z306,Z4214,Z306,Z306⟩,⟨Z1175,(R Z5171 u109 109),Z1175,Z1175⟩,⟨(R u120 Z2072 120),Z6260,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7300 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4614,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1474,(R (R Z5482 u91 91) u109 109),Z1474,Z1474⟩,⟨(R Z2268 u60 60),Z6466,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3376,(R Z7542 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z748,(R (R (R Z4805 u78 78) u91 91) u109 109),Z748,Z748⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5730 u109 109),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2648,(R Z6710 u64 64),Z2648,Z2648⟩,⟨Z3637,(R Z7819 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3990 u78 78) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨Z1955,Z6038,Z1955,Z1955⟩,⟨(R u120 Z2894 120),(R Z7077 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4338 u91 91) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1215 120),(R Z5221 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2145,(R Z6314 u16 16),Z2145,Z2145⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7366 u46 46),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4652 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),(R Z5544 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6530 u64 64),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3427,Z7643,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z4849 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z5768 u112 112),Z1743,Z1743⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6787 u16 16),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z947,(R (R Z4878 u78 78) u109 109),Z947,Z947⟩,⟨Z1813,(R (R Z5821 u109 109) u112 112),Z1813,Z1813⟩,⟨(R u117 Z2744 117),(R Z6874 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4090 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,(R Z5066 u112 112),Z1121,Z1121⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z7179,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1326 90),(R Z5290 u109 109),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2188 u122 122),Z6366,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3211,(R Z7438 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z651 u109 109),(R Z4740 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1560 32),Z5662,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2426 47),(R Z6598 u64 64),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3528,Z7699,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4913 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5868,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6944 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4162 u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,Z5147,Z1153,Z1153⟩,⟨(R Z2029 u111 111),Z6200,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7253 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4552,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1399 32),(R (R Z5457 u91 91) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,Z6428,Z2239,Z2239⟩,⟨Z3337,(R (R Z7475 u16 16) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u47 Z723 47),(R Z4767 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5709 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,Z6666,Z2602,Z2602⟩,⟨Z3593,(R Z7775 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4965 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1907 117),Z5996,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7033 u46 46) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z317,(R Z4226 u112 112),Z317,Z317⟩,⟨Z1179,(R Z5177 u112 112),Z1179,Z1179⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3083 124),(R Z7305 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4624 u109 109) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R (R Z5488 u91 91) u112 112),Z1481,Z1481⟩,⟨(R u124 Z2278 124),(R Z6480 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3385,(R Z7577 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4811 u78 78) u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5736 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,(R Z6733 u16 16),Z2661,Z2661⟩,⟨Z3645,(R (R Z7839 u46 46) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4018 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,Z5020,Z1098,Z1098⟩,⟨Z1962,Z6058,Z1962,Z1962⟩,⟨(R u120 Z2898 120),Z7108,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4350 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),Z5234,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),(R Z6322 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7388 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z595,(R Z4672 u112 112),Z595,Z595⟩,⟨(R u32 Z1514 32),(R Z5552 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u47 Z2405 47),Z6538,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3445,Z7647,Z3445,Z3445⟩⟩,⟨⟨(R Z885 u26 26),(R Z4853 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨(R u53 Z2721 53),(R Z6814 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R (R Z4884 u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1817,(R Z5827 u109 109),Z1817,Z1817⟩,⟨(R u117 Z2749 117),(R Z6902 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4104,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R (R Z5094 u91 91) u109 109),Z1125,Z1125⟩,⟨Z2004,Z6146,Z2004,Z2004⟩,⟨(R u57 Z2927 57),(R Z7193 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4490,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5297 u112 112),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,⟨Z3259,(R (R Z7443 u16 16) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z669,(R Z4745 u78 78),Z669,Z669⟩,⟨Z1564,(R Z5672 u109 109),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3538,(R Z7708 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4922 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z5958,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R Z6970 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4184,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,Z5156,Z1161,Z1161⟩,⟨(R Z2053 u56 56),Z6212,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2954 57),(R Z7261 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z515,(R Z4564 u112 112),Z515,Z515⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z5471 u91 91),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨Z2243,(R Z6446 u64 64),Z2243,Z2243⟩,⟨Z3352,(R (R Z7484 u16 16) u46 46),Z3352,Z3352⟩⟩,⟨⟨Z733,(R (R Z4776 u78 78) u109 109),Z733,Z733⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5718 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2613,(R Z6676 u46 46),Z2613,Z2613⟩,⟨Z3613,(R Z7787 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4977,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z7064 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z328,Z4250,Z328,Z328⟩,⟨Z1183,Z5192,Z1183,Z1183⟩,⟨(R u121 Z2112 121),Z6286,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 Z3087 124),Z7333,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4632 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R Z5498 u91 91),Z1495,Z1495⟩,⟨(R u47 Z2310 47),Z6494,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3412,(R Z7596 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4817 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),Z5752,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6760 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4024 u78 78) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,(R (R Z5029 u109 109) u112 112),Z1104,Z1104⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨(R u120 Z2902 120),Z7128,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4374,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5263,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2166,(R Z6330 u16 16),Z2166,Z2166⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7407 u16 16) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z605,Z4690,Z605,Z605⟩,⟨(R u90 Z1531 90),(R Z5561 u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u47 Z2409 47),(R Z6554 u46 46),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3488,Z7654,Z3488,Z3488⟩⟩,⟨⟨(R u90 Z895 90),(R Z4859 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1764,(R Z5790 u109 109),Z1764,Z1764⟩,⟨(R u53 Z2726 53),(R Z6835 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4893 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z5838 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z6923,Z2753,Z2753⟩⟩,⟨⟨Z228,(R Z4130 u91 91),Z228,Z228⟩,⟨Z1129,(R Z5108 u112 112),Z1129,Z1129⟩,⟨Z2013,(R Z6166 u64 64),Z2013,Z2013⟩,⟨(R u121 Z2936 121),(R Z7200 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4512,Z440,Z440⟩,⟨Z1343,(R Z5422 u91 91),Z1343,Z1343⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨(R u124 Z3291 124),(R (R Z7449 u16 16) u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z705,(R (R Z4753 u78 78) u91 91),Z705,Z705⟩,⟨Z1570,(R Z5682 u109 109),Z1570,Z1570⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6630,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3547,(R Z7747 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3866,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z4936,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6997 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z301,(R Z4196 u91 91),Z301,Z301⟩,⟨Z1166,(R (R Z5165 u109 109) u112 112),Z1166,Z1166⟩,⟨Z2060,(R Z6234 u16 16),Z2060,Z2060⟩,⟨(R u57 Z3013 57),(R Z7295 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z526,(R Z4590 u109 109),Z526,Z526⟩,⟨Z1469,(R Z5476 u91 91),Z1469,Z1469⟩,⟨Z2264,Z6456,Z2264,Z2264⟩,⟨Z3359,(R Z7511 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z739,(R (R Z4801 u78 78) u91 91),Z739,Z739⟩,⟨(R u32 Z1611 32),Z5724,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,(R Z6694 u46 46),Z2639,Z2639⟩,⟨Z3620,Z7803,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3974 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5001,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R Z6026 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2890 120),(R Z7072 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z334,(R Z4326 u91 91),Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R Z5214 u91 91) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),(R Z6302 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3097 124),Z7353,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4646 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5534 u109 109),Z1499,Z1499⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6510,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3420,(R Z7601 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z4824 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5762 u109 109),Z1706,Z1706⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6781 u16 16),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4046 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,(R Z5035 u109 109),Z1110,Z1110⟩,⟨Z1971,(R Z6088 u46 46),Z1971,Z1971⟩,⟨(R u120 Z2906 120),Z7140,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4392 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,(R Z6342 u16 16),Z2173,Z2173⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7419 u16 16) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5567 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2413 47),(R Z6566 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3496,(R Z7666 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4868 u78 78) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1788,(R Z5796 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2736 53),(R Z6852 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z4875 u78 78),Z940,Z940⟩,⟨Z1802,Z5816,Z1802,Z1802⟩,⟨(R u117 Z2741 117),(R Z6862 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4062 u91 91),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1118,Z5046,Z1118,Z1118⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R u120 Z2911 120),(R Z7163 u46 46),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4402,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1320 90),Z5284,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2185 u122 122),Z6354,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3200,(R (R Z7430 u16 16) u46 46),Z3200,Z3200⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4733 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),Z5586,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2418 47),(R Z6586 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3505,(R Z7687 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4910,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5852 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z6939 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,Z4150,Z251,Z251⟩,⟨Z1139,(R Z5130 u109 109),Z1139,Z1139⟩,⟨Z2026,Z6186,Z2026,Z2026⟩,⟨(R u121 Z2941 121),(R Z7237 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u90 Z469 90),Z4532,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1363,(R (R Z5447 u91 91) u112 112),Z1363,Z1363⟩,⟨(R Z2236 u111 111),Z6418,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3319,(R (R Z7460 u16 16) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4760 u78 78) u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1594,(R Z5692 u112 112),Z1594,Z1594⟩,⟨Z2582,(R Z6652 u64 64),Z2582,Z2582⟩,⟨Z3586,(R Z7768 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4958 u91 91) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z310,Z4220,Z310,Z310⟩,⟨Z1176,(R Z5172 u112 112),Z1176,Z1176⟩,⟨(R Z2078 u112 112),Z6262,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7301 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4618,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1475,(R (R Z5483 u91 91) u109 109),Z1475,Z1475⟩,⟨Z2270,Z6470,Z2270,Z2270⟩,⟨Z3380,(R (R Z7563 u46 46) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5731 u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2649,(R Z6712 u64 64),Z2649,Z2649⟩,⟨Z3641,Z7821,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3994 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,(R Z5013 u109 109),Z1087,Z1087⟩,⟨Z1957,(R Z6042 u16 16),Z1957,Z1957⟩,⟨(R u120 Z2895 120),(R (R Z7078 u16 16) u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4340 u91 91) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1218 120),Z5224,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2150,(R Z6316 u16 16),Z2150,Z2150⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7373 u46 46),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4666 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,Z5549,Z1508,Z1508⟩,⟨(R u47 Z2402 47),(R Z6532 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3428,Z7644,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),(R Z4850 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5769 u112 112),Z1746,Z1746⟩,⟨(R u124 Z2706 124),(R Z6788 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R (R Z4881 u78 78) u109 109),Z956,Z956⟩,⟨Z1814,(R (R Z5822 u109 109) u112 112),Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4092 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,Z5072,Z1122,Z1122⟩,⟨(R u47 Z1986 47),Z6136,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2920 57),(R Z7184 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),(R Z5291 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R Z3233 u64 64),(R Z7439 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4742 u78 78),Z657,Z657⟩,⟨(R u32 Z1561 32),(R Z5664 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2459 47),Z6602,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3531,Z7700,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4914 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z5903,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z6945 u16 16) u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z276 u78 78),Z4166,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1156,(R Z5149 u109 109),Z1156,Z1156⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7256 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z493,(R Z4558 u109 109),Z493,Z493⟩,⟨(R u32 Z1400 32),(R Z5463 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2240 u111 111),Z6430,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3339,(R (R Z7478 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u47 Z724 47),(R Z4770 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5710 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2607 u122 122),(R Z6670 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3594,(R Z7778 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3880,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4971 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7038 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z321,Z4230,Z321,Z321⟩,⟨Z1180,Z5181,Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z6274,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3084 124),(R (R Z7306 u16 16) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4626 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1484,(R (R Z5489 u91 91) u112 112),Z1484,Z1484⟩,⟨(R u124 Z2282 124),Z6486,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3386,(R Z7584 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4812 u78 78) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1674 1),(R Z5737 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2665,Z6734,Z2665,Z2665⟩,⟨Z3647,(R (R Z7845 u46 46) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4020 u78 78) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,(R Z5021 u109 109),Z1100,Z1100⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R u120 Z2899 120),(R Z7114 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z6324 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7393 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R u32 Z1515 32),Z5558,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2406 47),Z6542,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3446,(R Z7648 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R Z888 u26 26),(R Z4854 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1761,Z5782,Z1761,Z1761⟩,⟨(R u53 Z2722 53),Z6819,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u91 91),(R (R Z4887 u78 78) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,(R Z5830 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2750 117),Z6908,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4118,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R (R Z5095 u91 91) u112 112),Z1126,Z1126⟩,⟨Z2007,(R Z6154 u46 46),Z2007,Z2007⟩,⟨(R u57 Z2928 57),(R Z7195 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5302,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u47 Z2207 47),(R Z6398 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R Z3260 u111 111),(R Z7444 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4746 u78 78),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1565,(R Z5673 u112 112),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6622,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,(R (R Z7729 u46 46) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z4923,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z5962,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6972,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z281,Z4186,Z281,Z281⟩,⟨Z1162,(R Z5157 u109 109),Z1162,Z1162⟩,⟨(R Z2055 u56 56),Z6214,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3010 57),(R Z7264 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,Z4566,Z517,Z517⟩,⟨Z1447,(R Z5472 u91 91),Z1447,Z1447⟩,⟨Z2253,(R Z6448 u64 64),Z2253,Z2253⟩,⟨Z3353,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z734,(R (R Z4777 u78 78) u112 112),Z734,Z734⟩,⟨(R Z1605 u91 91),Z5719,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2623,Z6682,Z2623,Z2623⟩,⟨Z3614,(R (R Z7793 u46 46) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3884,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z4978,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z6014 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7069 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z329,Z4252,Z329,Z329⟩,⟨(R u32 Z1184 32),(R Z5208 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2117 121),(R Z6294 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3088 124),(R Z7339 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4642 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,(R Z5508 u91 91),Z1496,Z1496⟩,⟨(R Z2320 u46 46),Z6498,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3413,Z7597,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4818 u78 78) u109 109),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R Z5753 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6764 u16 16),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4026 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,(R Z5030 u109 109),Z1105,Z1105⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u120 Z2903 120),(R Z7133 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4378,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5267,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2167,(R Z6332 u16 16),Z2167,Z2167⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7410 u16 16) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z609,Z4691,Z609,Z609⟩,⟨(R u90 Z1533 90),(R Z5564 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u47 Z2410 47),(R Z6556 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3489,Z7655,Z3489,Z3489⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4860 u78 78) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1765,(R Z5791 u109 109),Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z6839,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4896 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R Z5841 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z6928 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z243,Z4134,Z243,Z243⟩,⟨Z1132,Z5109,Z1132,Z1132⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨(R u121 Z2937 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4520,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1346,(R (R Z5423 u91 91) u109 109),Z1346,Z1346⟩,⟨Z2224,Z6410,Z2224,Z2224⟩,⟨(R u120 Z3292 120),(R (R Z7452 u16 16) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z716,(R Z4754 u78 78),Z716,Z716⟩,⟨Z1571,(R Z5685 u109 109),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3550,(R Z7753 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4952 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5978,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z7000 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,Z4198,Z302,Z302⟩,⟨Z1169,(R Z5166 u109 109),Z1169,Z1169⟩,⟨(R u120 Z2062 120),(R Z6236 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3014 57),(R Z7297 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z532,(R Z4594 u112 112),Z532,Z532⟩,⟨Z1470,(R Z5479 u91 91),Z1470,Z1470⟩,⟨(R Z2265 u60 60),Z6458,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3372,(R Z7530 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z742,(R (R Z4802 u78 78) u91 91),Z742,Z742⟩,⟨(R u32 Z1617 32),(R (R Z5725 u109 109) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2645,(R Z6696 u46 46),Z2645,Z2645⟩,⟨Z3632,Z7806,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3978 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),Z5003,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1951,(R Z6028 u64 64),Z1951,Z1951⟩,⟨(R u120 Z2891 120),(R Z7073 u16 16),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4328 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,(R (R Z5215 u91 91) u112 112),Z1209,Z1209⟩,⟨(R Z2131 u109 109),(R Z6306 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u124 Z3098 124),(R Z7358 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4647 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R Z5535 u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6512,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3422,(R Z7604 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R Z4825 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5763 u109 109),Z1712,Z1712⟩,⟨(R u120 Z2698 120),(R Z6783 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3706⟩⟩,⟨⟨⟨Z175,(R Z4048 u78 78),Z175,Z175⟩,⟨Z1113,(R Z5036 u112 112),Z1113,Z1113⟩,⟨Z1972,(R Z6098 u64 64),Z1972,Z1972⟩,⟨(R u120 Z2907 120),(R Z7141 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z384,(R Z4394 u112 112),Z384,Z384⟩,⟨(R u90 Z1315 90),Z5276,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2175,(R Z6344 u16 16),Z2175,Z2175⟩,⟨(R Z3180 u64 64),(R Z7423 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z637,Z4706,Z637,Z637⟩,⟨Z1553,(R Z5570 u112 112),Z1553,Z1553⟩,⟨(R u47 Z2414 47),(R Z6568 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3498,(R Z7672 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z913,(R (R Z4869 u78 78) u112 112),Z913,Z913⟩,⟨Z1789,(R Z5797 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R Z6855 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R (R Z4876 u78 78) u109 109) u112 112),Z941,Z941⟩,⟨Z1805,(R (R Z5817 u109 109) u112 112),Z1805,Z1805⟩,⟨(R u117 Z2742 117),(R Z6865 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4068,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,Z5056,Z1119,Z1119⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4404,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1322 90),(R (R Z5285 u109 109) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),Z6358,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3205 u122 122),(R Z7432 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4734 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),(R Z5655 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2420 47),(R Z6588 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3506,(R Z7693 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4911,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z5856,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R Z6940 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,Z4154,Z264,Z264⟩,⟨Z1146,(R Z5131 u112 112),Z1146,Z1146⟩,⟨(R Z2027 u111 111),Z6194,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7244 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4546,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1364,(R Z5453 u91 91),Z1364,Z1364⟩,⟨(R Z2237 u111 111),Z6422,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3327,(R (R Z7464 u16 16) u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4761 u78 78) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1595,Z5701,Z1595,Z1595⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3589,Z7771,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4959 u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5990,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),(R Z7018 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z315,(R Z4222 u109 109),Z315,Z315⟩,⟨Z1177,(R Z5173 u112 112),Z1177,Z1177⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u121 Z3037 121),(R Z7302 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4620,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1476,(R (R Z5486 u91 91) u109 109),Z1476,Z1476⟩,⟨(R u124 Z2271 124),Z6474,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3382,Z7568,Z3382,Z3382⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4807 u78 78) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5732 u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2658,(R Z6716 u16 16),Z2658,Z2658⟩,⟨Z3642,(R (R Z7829 u46 46) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z5014 u112 112),Z1088,Z1088⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u120 Z2896 120),(R (R Z7081 u16 16) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4342 u91 91) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1221 120),(R Z5227 u109 109),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2151,(R Z6318 u16 16),Z2151,Z2151⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7379 u46 46),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4668 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,Z5550,Z1509,Z1509⟩,⟨(R u47 Z2403 47),Z6534,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3430,Z7645,Z3430,Z3430⟩⟩,⟨⟨Z859,(R (R Z4851 u78 78) u109 109),Z859,Z859⟩,⟨Z1749,(R Z5772 u112 112),Z1749,Z1749⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z6789 u16 16) u46 46),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),(R (R Z4882 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1815,(R Z5823 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z6886 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4096 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z5091 u91 91),Z1123,Z1123⟩,⟨(R u47 Z1995 47),Z6138,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2921 57),(R Z7189 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4420,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1331 90),(R Z5293 u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2194 47),Z6382,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3244,(R (R Z7440 u16 16) u46 46),Z3244,Z3244⟩⟩,⟨⟨Z658,(R (R Z4743 u78 78) u109 109),Z658,Z658⟩,⟨(R u32 Z1562 32),(R Z5665 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6606,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3534,(R Z7701 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4919,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5915,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6961,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z277,Z4170,Z277,Z277⟩,⟨Z1158,(R Z5150 u112 112),Z1158,Z1158⟩,⟨Z2032,Z6206,Z2032,Z2032⟩,⟨(R u57 Z2951 57),Z7259,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R Z4560 u109 109),Z512,Z512⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5465 u91 91) u109 109),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2241 u111 111),(R Z6434 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3341,(R (R Z7479 u16 16) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u47 Z725 47),(R Z4773 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5716,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2608 u122 122),(R Z6672 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3595,Z7782,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z4972 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z6002,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7049 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z322,Z4234,Z322,Z322⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨(R u57 Z2097 57),(R Z6278 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 Z3085 124),(R Z7316 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4628 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R (R Z5492 u91 91) u112 112),Z1485,Z1485⟩,⟨(R u124 Z2284 124),(R Z6490 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3388,(R Z7587 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4815 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),Z5742,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6740,Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4022 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,(R Z5022 u112 112),Z1101,Z1101⟩,⟨Z1965,Z6068,Z1965,Z1965⟩,⟨(R u120 Z2900 120),(R Z7117 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5260 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2163,(R Z6326 u16 16),Z2163,Z2163⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7394 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z602,Z4686,Z602,Z602⟩,⟨(R u32 Z1516 32),(R (R Z5559 u109 109) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u47 Z2407 47),Z6544,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3451,Z7650,Z3451,Z3451⟩⟩,⟨⟨(R Z890 u26 26),(R Z4857 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1762,Z5788,Z1762,Z1762⟩,⟨(R u53 Z2724 53),(R Z6825 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z4888 u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5831 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z6913 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4120,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,(R Z5101 u91 91),Z1127,Z1127⟩,⟨Z2009,(R Z6156 u46 46),Z2009,Z2009⟩,⟨(R u57 Z2929 57),(R Z7197 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5305,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2217,(R Z6400 u64 64),Z2217,Z2217⟩,⟨(R Z3261 u111 111),(R Z7447 u16 16),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4750 u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1566,Z5679,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7737 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4929 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z5966,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R Z6978 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z290,Z4188,Z290,Z290⟩,⟨Z1163,(R Z5158 u112 112),Z1163,Z1163⟩,⟨(R Z2056 u56 56),(R Z6218 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3011 57),(R (R Z7289 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z518,Z4586,Z518,Z518⟩,⟨Z1450,(R (R Z5473 u91 91) u109 109),Z1450,Z1450⟩,⟨Z2255,Z6450,Z2255,Z2255⟩,⟨Z3355,Z7492,Z3355,Z3355⟩⟩,⟨⟨Z736,(R Z4783 u78 78),Z736,Z736⟩,⟨(R u32 Z1607 32),Z5720,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2634,(R Z6686 u64 64),Z2634,Z2634⟩,⟨Z3615,(R Z7796 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z4994 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1945 u46 46),(R Z6016 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),(R Z7070 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z330,(R Z4314 u91 91),Z330,Z330⟩,⟨(R u32 Z1187 32),(R Z5211 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2119 121),(R Z6296 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 Z3095 124),(R Z7342 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4644 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R Z5525 u112 112),Z1497,Z1497⟩,⟨Z2391,Z6500,Z2391,Z2391⟩,⟨Z3415,Z7599,Z3415,Z3415⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4819 u78 78) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1700 65),(R Z5754 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2693 120),(R Z6775 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1107,(R Z5031 u109 109),Z1107,Z1107⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R u120 Z2904 120),(R Z7136 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4382,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5269 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2169,(R (R Z6334 u16 16) u46 46),Z2169,Z2169⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7411 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z615,Z4692,Z615,Z615⟩,⟨Z1535,(R Z5565 u109 109),Z1535,Z1535⟩,⟨(R u47 Z2411 47),Z6562,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3491,(R Z7656 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4861 u78 78) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1782,(R Z5794 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R Z6844 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4897 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5842 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z6933 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,Z4136,Z248,Z248⟩,⟨Z1134,Z5113,Z1134,Z1134⟩,⟨Z2022,(R Z6174 u16 16),Z2022,Z2022⟩,⟨(R u121 Z2938 121),(R Z7223 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z462,(R Z4522 u109 109),Z462,Z462⟩,⟨Z1347,(R (R Z5424 u91 91) u112 112),Z1347,Z1347⟩,⟨Z2225,Z6412,Z2225,Z2225⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7455 u16 16),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z717,(R Z4757 u78 78),Z717,Z717⟩,⟨Z1572,(R Z5686 u109 109),Z1572,Z1572⟩,⟨Z2560,(R Z6638 u46 46),Z2560,Z2560⟩,⟨Z3575,(R Z7758 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4954 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5981,Z1871,Z1871⟩,⟨(R u53 Z2818 53),Z7003,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z303,Z4206,Z303,Z303⟩,⟨Z1172,(R Z5167 u109 109),Z1172,Z1172⟩,⟨(R u120 Z2066 120),Z6242,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3015 57),(R Z7298 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4596 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1471,(R Z5480 u91 91),Z1471,Z1471⟩,⟨(R Z2266 u60 60),Z6460,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,(R Z7535 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z743,(R (R Z4803 u78 78) u91 91),Z743,Z743⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5726 u109 109),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2646,(R (R Z6698 u46 46) u64 64),Z2646,Z2646⟩,⟨Z3633,Z7810,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R Z5004 u109 109),Z1076,Z1076⟩,⟨Z1952,Z6030,Z1952,Z1952⟩,⟨(R u120 Z2892 120),(R Z7074 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4330 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R Z5216 u91 91),Z1211,Z1211⟩,⟨Z2136,(R Z6310 u16 16),Z2136,Z2136⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7361 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4648 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1502 32),Z5541,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6518 u46 46),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3424,Z7633,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4842 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5766 u109 109),Z1729,Z1729⟩,⟨(R u124 Z2700 124),(R Z6784 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4050,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R Z5037 u112 112),Z1114,Z1114⟩,⟨Z1973,(R Z6100 u64 64),Z1973,Z1973⟩,⟨(R u120 Z2908 120),(R Z7148 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z387,(R Z4396 u112 112),Z387,Z387⟩,⟨(R u90 Z1316 90),(R Z5277 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2177,(R (R Z6346 u16 16) u64 64),Z2177,Z2177⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7424 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z639,Z4708,Z639,Z639⟩,⟨(R u32 Z1554 32),(R Z5571 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2415 47),Z6570,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3500,(R Z7677 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z917,(R Z4870 u78 78),Z917,Z917⟩,⟨Z1790,(R Z5800 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2738 117),Z6856,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3750⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34302 ok34302)
