import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353251864620) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 131949851967532) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139655) (lf 140752723279892) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549813) (lf 990899681972748336) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476770955) (lf 6040485895) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 98964502921268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1810593) (lf 140752723574840) (lf 1810593) (lf 1810593)) (lf 3260681)) (node (node (lf 46732801122323) (lf 131948911886364) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716906541208) (lf 1035940071327088716) (lf 101716906541208) (lf 101716906541208)) (node (lf 7047258185) (lf 140752253452300) (lf 7047258185) (lf 7047258185)) (lf 3522875)) (node (node (lf 10805764239) (lf 131948912263196) (lf 10805764239) (lf 10805764239)) (node (lf 1026932878448541828) (lf 125352782102614) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194287) (lf 990910675612794906) (lf 16175194287) (lf 16175194287)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 95666437799982) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 1080959575597367342) (lf 3959775267) (lf 3959775267)) (node (lf 14027432137) (lf 1022425977399590938) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338862694456) (lf 1044956072177893432) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 112159850864772) (lf 8926511190) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466515) (lf 102260353384506) (lf 1466515) (lf 1466515)) (node (lf 17248690337) (lf 140752723689542) (lf 17248690337) (lf 17248690337)) (lf 3211543)) (node (node (lf 10256777027746147745798) (lf 98961281417244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 139100906021045) (lf 126450682986574) (lf 139100906021045) (lf 139100906021045)) (node (lf 892971) (lf 1153009475469443092) (lf 892971) (lf 892971)) (lf 3342663)) (node (node (lf 1297054836503805968) (lf 1026916379263352876) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416071) (lf 1035953267077333092) (lf 5436416071) (lf 5436416071)) (node (lf 132507191877809) (lf 990896382364074016) (lf 132507191877809) (lf 132507191877809)) (lf 3449251))) (node (node (node (lf 1368199) (lf 98964502642693) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 95665968070702) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 140752723378208) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653501) (lf 1044956073788506192) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3288604689) (lf 1135032459349426276) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1135009369000951866) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705812644037) (lf 846758103201513484) (lf 134705812644037) (lf 134705812644037)) (lf 3359011)) (node (node (lf 10268893333) (lf 102263037575196) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 1135033558256894030) (lf 4228325425) (lf 4228325425)) (node (lf 1859755) (lf 855787293226024980) (lf 1859755) (lf 1859755)) (lf 3359063)) (node (node (lf 88255274414894044227608580) (lf 112156226453548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564335817) (lf 1022413881831981068) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 846773497975144484) (lf 958547) (lf 958547)) (lf 3441023))) (node (node (node (lf 1384581) (lf 1035940073407561804) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 918833288486420532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 103365904982064) (lf 5973401673) (lf 5973401673)) (lf 17249050865)) (node (node (lf 1812127763) (lf 131949851967495) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1135019264605536332) (lf 12819161239) (lf 12819161239)) (node (lf 135805324288199) (lf 990888684440387596) (lf 135805324288199) (lf 135805324288199)) (lf 3506477)) (node (node (lf 50031738707979) (lf 8456355868) (lf 50031738707979) (lf 50031738707979)) (node (lf 1613893) (lf 1080989262411497556) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 846764701210902554) (lf 16175177933) (lf 16175177933)) (lf 3391845)) (node (node (lf 11745419427) (lf 8456405036) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 1022435872199081998) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 846777896827027504) (lf 2056419) (lf 2056419)) (lf 125353251864604)))) (node (node (node (node (lf 548899) (lf 131950321729580) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 837765194242801710) (lf 11879653541) (lf 11879653541)) (node (lf 12322920480632667160590) (lf 1022408384944848918) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974951) (lf 990910677089189936) (lf 974951) (lf 974951))) (node (node (lf 7453250302387237781643) (lf 138547391594580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1135006070466101300) (lf 1466419) (lf 1466419)) (node (lf 2105553) (lf 15235514556) (lf 2105553) (lf 2105553)) (lf 3195149)) (node (node (lf 83417800140907063963435012) (lf 837765192095219740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909018) (lf 8486529206778466173004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 132506789404901) (lf 1153009475066789902) (lf 132506789404901) (lf 132506789404901)) (lf 3375425)) (node (node (lf 1319055) (lf 1080989262411497500) (lf 1319055) (lf 1319055)) (node (lf 47834057990211) (lf 131949851967574) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856716849) (lf 846773497706709024) (lf 62129856716849) (lf 62129856716849)) (lf 3506545))) (node (node (node (lf 303109) (lf 1135002772535476270) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 95663552102446) (lf 11745452171) (lf 11745452171)) (node (lf 16174948497) (lf 1044959918455324698) (lf 16174948497) (lf 16174948497)) (node (lf 1040507) (lf 140750777450566) (lf 1040507) (lf 1040507))) (node (node (lf 9961593089371192508422) (lf 126452763508826) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579237) (lf 1080966172667134010) (lf 31339638579237) (lf 31339638579237)) (node (lf 811043) (lf 140752723771472) (lf 811043) (lf 811043)) (lf 3326231)) (node (node (lf 1237139) (lf 1026919677798285340) (lf 1237139) (lf 1237139)) (node (lf 16912982202) (lf 125351037157454) (lf 16912982202) (lf 16912982202)) (node (lf 811083) (lf 7010501419716539875348) (lf 811083) (lf 811083)) (lf 3490125)) (node (node (lf 3422855203) (lf 98961684070444) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 9298240003512342544486) (lf 5973286981) (lf 5973286981)) (node (lf 132507057660081) (lf 7674737335355692335136) (lf 132507057660081) (lf 132507057660081)) (lf 3187075))) (node (node (node (lf 204817) (lf 918836587491065914) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 8855473078959908634670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974708232082422267924) (lf 124807187562532) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664395965)) (node (node (lf 10805715087) (lf 125353386295396) (lf 10805715087) (lf 10805715087)) (node (lf 134702859460757) (lf 1080966172667232314) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003074085041039229124) (lf 990876589812301836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227941)) (node (node (lf 12416393365) (lf 112156226453532) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 6040502356) (lf 175926021652528) (lf 175926021652528)) (node (lf 7584194661) (lf 8560145015501272629268) (lf 7584194661) (lf 7584194661)) (lf 3178841)) (node (node (lf 810740302977712260) (lf 5772001324) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 7010591500505180471332) (lf 974899) (lf 974899)) (lf 95666437472263))) (node (node (node (lf 1646737) (lf 112158642372615) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 1026919677798498356) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691760790363645214744) (lf 1022431476434206768) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227907)) (node (node (lf 10403094675) (lf 138546921832455) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287270054) (lf 1026932871938080844) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076870068535266394278) (lf 855787292689154060) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 102264984453258) (lf 126450682986524) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042054213) (lf 1135033558256894036) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 990883187821690906) (lf 1957999) (lf 1957999)) (lf 3539301)) (node (node (lf 8486285992611741450374) (lf 138546787303468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124496039062568972) (lf 1022401787740766228) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1153022671488221232) (lf 2007157) (lf 2007157)) (lf 138546786828293)))) (node (node (node (node (lf 1597573) (lf 8926511148) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 918829987132964910) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434569) (lf 124809334931478) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798679) (lf 1153049059767681072) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 9060728916) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840803) (lf 1080962875072053300) (lf 3959840803) (lf 3959840803)) (node (lf 17248788697) (lf 17181728956) (lf 17248788697) (lf 17248788697)) (lf 3162383)) (node (node (lf 99516071190675) (lf 95663283355676) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559963) (lf 9298194953222417596492) (lf 105016045559963) (lf 105016045559963)) (node (lf 1080992019110461608) (lf 1153022669206519822) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)) (node (node (lf 12819062927) (lf 1135033558256893980) (lf 12819062927) (lf 12819062927)) (node (lf 98531217821732469624815622) (lf 1135032458745249882) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510992432) (lf 1153018272367902752) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424627))) (node (node (node (lf 1351813) (lf 918833288956182580) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 95665968021550) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1022413883174158368) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 140753059151976) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 8926511194) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 102260621869114) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1859747) (lf 140751984681048) (lf 1859747) (lf 1859747)) (lf 3440925)) (node (node (lf 3825410071) (lf 918836583665713180) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 8456421454) (lf 8523341883) (lf 8523341883)) (node (lf 1958125) (lf 846773496901402644) (lf 1958125) (lf 1958125)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 1080962874132037676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 1022395190134030348) (lf 7047159881) (lf 7047159881)) (node (lf 9445818464107210014928) (lf 8560226086891635212320) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3416479))) (node (node (node (lf 598057) (lf 1026922978548154426) (lf 598057) (lf 598057)) (node (lf 105015240155303) (lf 1135002772065714222) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 1044959919126413348) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513900345000124)) (node (node (lf 11879456909) (lf 1135033558861054054) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1035930177333149754) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559)) (node (node (lf 14564139161) (lf 112158642372636) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 138546787303508) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 990910675210141716) (lf 8389501029) (lf 8389501029)) (lf 3391835)) (node (node (lf 1026919682362613892) (lf 138546787237932) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107553867) (lf 140752723214348) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 1153035864822644772) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98964972404764))) (node (node (node (lf 7379454317793767374980) (lf 9060433998) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702993) (lf 98961818550324) (lf 3288702993) (lf 3288702993)) (node (lf 1558312547386998810) (lf 140749300326448) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3416479)) (node (node (lf 12013723795) (lf 102258474057756) (lf 12013723795) (lf 12013723795)) (node (lf 1107989973884518550) (lf 112158642438220) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 62129454243941) (lf 1153025967607234572) (lf 62129454243941) (lf 62129454243941)) (lf 3424565)) (node (node (lf 18143888187405) (lf 6040502300) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 138546921832532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584210991) (lf 990893083426488346) (lf 7584210991) (lf 7584210991)) (lf 3457383)) (node (node (lf 3825541159) (lf 131948912263212) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 124807187431444) (lf 121510062301325) (lf 121510062301325)) (node (lf 958517) (lf 936852088397889584) (lf 958517) (lf 958517)) (lf 95666437472300)))) (node (node (node (node (lf 1597579) (lf 837765197128482862) (lf 1597579) (lf 1597579)) (node (lf 3020251171) (lf 918829989951537198) (lf 3020251171) (lf 3020251171)) (node (lf 12396576851988690042896) (lf 1022407285701640218) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986683961) (lf 7969849224932702535736) (lf 7986683961) (lf 7986683961))) (node (node (lf 112709673787531) (lf 125353251864662) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550840499) (lf 918836584605384762) (lf 12550840499) (lf 12550840499)) (node (lf 17248788641) (lf 1022431477910601798) (lf 17248788641) (lf 17248788641)) (lf 3195157)) (node (node (lf 98966046916740) (lf 1080959575597105180) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 1135019264740130892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992018976014504) (lf 990876590349172756) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227973)) (node (node (lf 1564815) (lf 138546921832476) (lf 1564815) (lf 1564815)) (node (lf 126457260597382) (lf 126452293746778) (lf 126457260597382) (lf 126457260597382)) (node (lf 13577312604388730732592) (lf 972880884343177248) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3252619))) (node (node (node (lf 319495) (lf 1026919680013271092) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 95665968037934) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14161559698) (lf 1022431475360464928) (lf 14161559698) (lf 14161559698)) (node (lf 208915598884980) (lf 8560181070686570725444) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5435957263) (lf 1035953267681312868) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 102263037788218) (lf 101716973740197) (lf 101716973740197)) (node (lf 107598678076773038304280612) (lf 140753059471464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178785)) (node (node (lf 5972893717) (lf 102260621656092) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 138546787336270) (lf 12819325103) (lf 12819325103)) (node (lf 1958115) (lf 7010591491709087449108) (lf 1958115) (lf 1958115)) (lf 3424597)) (node (node (lf 55528894308389) (lf 102263037575212) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 1022401787203895308) (lf 15638012103) (lf 15638012103)) (node (lf 9445818464106941382832) (lf 1153040262600785952) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3539325))) (node (node (node (lf 1384583) (lf 102263037575175) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 918833285265195060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713690646) (lf 124809335062566) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 126452293746695) (lf 14027202705) (lf 14027202705)) (node (lf 12819308711) (lf 112155823816780) (lf 12819308711) (lf 12819308711)) (node (lf 108203214782563847118798918) (lf 846766899294666764) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405)) (node (node (lf 32437539397643) (lf 125351037091868) (lf 32437539397643) (lf 32437539397643)) (node (lf 13624729795) (lf 131948912263252) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 990876590483390486) (lf 8389500973) (lf 8389500973)) (lf 3539291)) (node (node (lf 10847144904496058220550) (lf 125351037141036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 1022407284896333838) (lf 13758980235) (lf 13758980235)) (node (lf 2007251) (lf 846773498109362214) (lf 2007251) (lf 2007251)) (lf 5637373957))) (node (node (node (lf 1812062219) (lf 8456355847) (lf 1812062219) (lf 1812062219)) (node (lf 132503030849705) (lf 98964502904884) (lf 132503030849705) (lf 132503030849705)) (node (lf 16913244364) (lf 1022431476971077688) (lf 16913244364) (lf 16913244364)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 5771722780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 1080976068271849548) (lf 466985) (lf 466985)) (node (lf 7047274569) (lf 1153035863212032012) (lf 7047274569) (lf 7047274569)) (lf 3391803)) (node (node (lf 1279039888305586188) (lf 138546787303452) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840344261) (lf 138546787336278) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735119) (lf 990899680496353306) (lf 8523735119) (lf 8523735119)) (lf 3457387)) (node (node (lf 7046766629) (lf 1135032458745249836) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 120956211978260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 140750106263600) (lf 7852564565) (lf 7852564565)) (lf 8926167084))))) (node (node (node (node (node (lf 90119) (lf 125351036813319) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 138546921832492) (lf 11879653543) (lf 11879653543)) (node (lf 44535523139599) (lf 1022401787874983958) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443547829) (lf 1153029268558086192) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624254603) (lf 125353251864660) (lf 13624254603) (lf 13624254603)) (node (lf 131953275027600) (lf 1026919677798596660) (lf 131953275027600) (lf 131953275027600)) (node (lf 1777873) (lf 124807724630084) (lf 1777873) (lf 1777873)) (lf 3293449)) (node (node (lf 46731190542357) (lf 138546786959388) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1080976068271882316) (lf 1531963) (lf 1531963)) (node (lf 7047258153) (lf 1153049057351761932) (lf 7047258153) (lf 7047258153)) (lf 3244351)) (node (node (lf 12819112087) (lf 138546787336220) (lf 12819112087) (lf 12819112087)) (node (lf 1026932878649892996) (lf 1080990361923141718) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911023) (lf 1044956070164627482) (lf 16040911023) (lf 16040911023)) (lf 3441009))) (node (node (node (lf 1089541) (lf 95666437832750) (lf 1089541) (lf 1089541)) (node (lf 3959775243) (lf 1135002771931119662) (lf 3959775243) (lf 3959775243)) (node (lf 16174948557) (lf 1022431474957811738) (lf 16174948557) (lf 16174948557)) (node (lf 13872483031964266987576) (lf 140752253812792) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1171471) (lf 8456421383) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 102260621819962) (lf 12550824099) (lf 12550824099)) (node (lf 1153042465383121056) (lf 1022435876628267088) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3227927)) (node (node (lf 1252047977019793414) (lf 98961684070428) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12685099188) (lf 131948912214094) (lf 12685099188) (lf 12685099188)) (node (lf 909411) (lf 6493992585651732906004) (lf 909411) (lf 909411)) (lf 3375437)) (node (node (lf 1319065) (lf 1080959575597105196) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 9298240002412830916708) (lf 5973286983) (lf 5973286983)) (node (lf 141303419347177) (lf 8560145022098342395936) (lf 141303419347177) (lf 141303419347177)) (lf 3473785))) (node (node (node (lf 1630343) (lf 98964973010996) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 8486529190285791756334) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327403610133) (lf 1022408385884373028) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304224522429) (lf 140752254009424) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5436088337) (lf 125352782102533) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 102263037804602) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705812644005) (lf 990873291277369356) (lf 134705812644005) (lf 134705812644005)) (lf 3424547)) (node (node (lf 10805780631) (lf 112155421147164) (lf 10805780631) (lf 10805780631)) (node (lf 4228325409) (lf 126452293746766) (lf 4228325409) (lf 4228325409)) (node (lf 1663147) (lf 120958896734228) (lf 1663147) (lf 1663147)) (lf 3424599)) (node (node (lf 125905424130211) (lf 1080976068271767596) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638077641) (lf 1022418279878557708) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 990888686051000356) (lf 958515) (lf 958515)) (lf 3473791))) (node (node (node (lf 1646725) (lf 1135019265209892940) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 98961684283444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 124807187660848) (lf 5973401625) (lf 5973401625)) (lf 17249042672)) (node (node (lf 5570224147) (lf 131950456062064) (lf 5570224147) (lf 5570224147)) (node (lf 16577454247) (lf 112158642389068) (lf 16577454247) (lf 16577454247)) (node (lf 135805324288167) (lf 1153018271025725452) (lf 135805324288167) (lf 135805324288167)) (lf 3522861)) (node (node (lf 10404368996933625331722) (lf 5772050460) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 46734412128323) (lf 1135032458745249876) (lf 46734412128323) (lf 46734412128323)) (node (lf 16980484325) (lf 990879889286758426) (lf 16980484325) (lf 16980484325)) (lf 3424613)) (node (node (lf 127005338427555) (lf 6040502316) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 124809334865934) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7969822198936891752496) (lf 1859795) (lf 1859795)) (lf 131948911755269)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911886343) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 8855274920576303972398) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 1022425977131155478) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 1153040263674527792) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 8456404997) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 98964502954036) (lf 3959857203) (lf 3959857203)) (node (lf 1712289) (lf 16846127292) (lf 1712289) (lf 1712289)) (lf 3244301)) (node (node (lf 83418980732527781374738436) (lf 918829986595848220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 8855464088253328293964) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 128108608659625) (lf 1153012773601722382) (lf 128108608659625) (lf 128108608659625)) (lf 3408193)) (node (node (lf 10403111055) (lf 1135032458745249820) (lf 10403111055) (lf 10403111055)) (node (lf 56630687948871) (lf 138546921832534) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722695761) (lf 7674638256163890004000) (lf 62129722695761) (lf 62129722695761)) (lf 3539313))) (node (node (node (lf 565253) (lf 95666438127662) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 1026916379263664174) (lf 12550758563) (lf 12550758563)) (node (lf 1080978823225868432) (lf 140752723329050) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1007707) (lf 140751985410136) (lf 1007707) (lf 1007707))) (node (node (lf 96216999387275) (lf 138547391594586) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579221) (lf 1135009369000886330) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876195) (lf 120960775381080) (lf 1876195) (lf 1876195)) (lf 3162395)) (node (node (lf 1253401) (lf 1035926877187244060) (lf 1253401) (lf 1253401)) (node (lf 16912982196) (lf 126450683002958) (lf 16912982196) (lf 16912982196)) (node (lf 811051) (lf 990882087907393556) (lf 811051) (lf 811051)) (lf 3457359)) (node (node (lf 87650737709102135901454371) (lf 98961818288172) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047028805) (lf 1080990362862747750) (lf 7047028805) (lf 7047028805)) (node (lf 141303419314353) (lf 7969885240535582031904) (lf 141303419314353) (lf 141303419314353)) (lf 3219847))) (node (node (node (lf 335889) (lf 102259816349701) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 9298194936729743179822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308434414017740820) (lf 1022425978070679588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 139104127525053)) (node (node (lf 11879456911) (lf 1080990363332509798) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1135009369000984634) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003074085041039229092) (lf 1153006176397639692) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260709)) (node (node (lf 14563877013) (lf 1026932871938015260) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652512) (lf 125351037157460) (lf 175926021652512) (lf 175926021652512)) (node (lf 8389533805) (lf 990899680093700116) (lf 8389533805) (lf 8389533805)) (lf 3277145)) (node (node (lf 1026913085091496068) (lf 6040436780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 990893084097576996) (lf 811091) (lf 811091)) (lf 2953019399))) (node (node (node (lf 1384601) (lf 5772001285) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 1080962874132250676) (lf 3288719377) (lf 3288719377)) (node (lf 14564262040) (lf 120958091026480) (lf 14564262040) (lf 14564262040)) (lf 3260675)) (node (node (lf 12013707411) (lf 138547525828732) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270038) (lf 1035940071327039564) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076843046387410583718) (lf 120958896668684) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309875)) (node (node (lf 18143888236565) (lf 131948912214044) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 126452293746772) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 846773497304055834) (lf 7584211047) (lf 7584211047)) (lf 3359079)) (node (node (lf 1384489) (lf 8456421420) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 1022405086275698708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1024117) (lf 855787295105073200) (lf 1024117) (lf 1024117)) (lf 138547391594524)))) (node (node (node (node (lf 1204359) (lf 8456077319) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 918829987267182638) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434513) (lf 1044959918186889238) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023655) (lf 855787295641944120) (lf 2023655) (lf 2023655))) (node (node (lf 81000833945388945089052676) (lf 6040502277) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 1135006070600597556) (lf 3959840787) (lf 3959840787)) (node (lf 14832836769) (lf 124809335308356) (lf 14832836769) (lf 14832836769)) (lf 3244303)) (node (node (lf 810731505810817156) (lf 95663551791132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 1035940072937799756) (lf 103916399648923) (lf 103916399648923)) (node (lf 8855486620552901755048) (lf 1153025967741452302) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567)) (node (node (lf 1269903) (lf 126452293746716) (lf 1269903) (lf 1269903)) (node (lf 109964519030918) (lf 125352782102618) (lf 109964519030918) (lf 109964519030918)) (node (lf 111225344864161882050265136) (lf 7969822190140798730272) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3473779))) (node (node (node (lf 1613957) (lf 98961281417223) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 95663552118830) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1022418281220735008) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 990899682912272446) (lf 2072701) (lf 2072701))) (node (node (lf 1140973581) (lf 8456454151) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 1026922976333430842) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1876069) (lf 140752723837016) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 5972893719) (lf 102259816349724) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 125351037190222) (lf 8523341871) (lf 8523341871)) (node (lf 1941731) (lf 990888684977258516) (lf 1941731) (lf 1941731)) (lf 3342673)) (node (node (lf 1351717) (lf 98964502642732) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 666609717308719116) (lf 13490512069) (lf 13490512069)) (node (lf 9445818464107210014896) (lf 1153035864554209312) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3441021))) (node (node (node (lf 79791760605869320014184452) (lf 1080966174076698682) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 837768491972378676) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788998) (lf 140752723410980) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 9445872513899808129212)) (node (node (lf 14026940557) (lf 1135033558256893959) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9298239979323086733370) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892455) (lf 990879888347234316) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 1269787) (lf 5637783580) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8456421460) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 1153040261795479572) (lf 7315693645) (lf 7315693645)) (lf 3440987)) (node (node (lf 1368103) (lf 8456355884) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 1022398488803180558) (lf 6107521091) (lf 6107521091)) (node (lf 2023669) (lf 1044956070835716132) (lf 2023669) (lf 2023669)) (lf 98965106622492))) (node (node (node (lf 1006739467) (lf 125353251864654) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 98962086985780) (lf 7583703085) (lf 7583703085)) (node (lf 12765696388194831515674) (lf 140752723509296) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3449251)) (node (node (lf 14161207443) (lf 112155286667292) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 112156226535500) (lf 1515577) (lf 1515577)) (node (lf 7047274597) (lf 990899679556829196) (lf 7047274597) (lf 7047274597)) (lf 3473717)) (node (node (lf 1279039888305635348) (lf 125351037157404) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115943860034904068) (lf 125351037190230) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8523735143) (lf 120958896783386) (lf 8523735143) (lf 8523735143)) (lf 3342697)) (node (node (lf 7046766631) (lf 138546787336236) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1022425976996937748) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566565) (lf 972880885416919088) (lf 8389566565) (lf 8389566565)) (lf 98964972404780)))) (node (node (node (node (lf 1335443) (lf 918829990421299246) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 95663149400110) (lf 3959791659) (lf 3959791659)) (node (lf 101553901283135817486237712) (lf 1022413882771505178) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7047159865) (lf 990896383974686776) (lf 7047159865) (lf 7047159865))) (node (node (lf 79174300680324) (lf 131950455947350) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170899) (lf 9298077849736501100602) (lf 12148170899) (lf 12148170899)) (node (lf 17248755921) (lf 1022435875957178438) (lf 17248755921) (lf 17248755921)) (lf 3277077)) (node (node (lf 98966248267908) (lf 1135002771930857500) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150619963546) (lf 5772050510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909421) (lf 1153006176934510612) (lf 909421) (lf 909421)) (lf 3260741)) (node (node (lf 855771900466610318) (lf 95662746484780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 126457193447558) (lf 1135039055815114842) (lf 126457193447558) (lf 126457193447558)) (node (lf 141303419363561) (lf 120958896832544) (lf 141303419363561) (lf 141303419363561)) (lf 3375481))) (node (node (node (lf 581639) (lf 1035926879268028468) (lf 581639) (lf 581639)) (node (lf 11068532859376786292748) (lf 1026916379263713326) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972369477) (lf 1022435873407041568) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598884972) (lf 1044956072983199812) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2214731789) (lf 1080989263820882020) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 102260621885498) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678058756990325784612) (lf 5903624713299868942348) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211553)) (node (node (lf 3825475609) (lf 1026922976333217820) (lf 3825475609) (lf 3825475609)) (node (lf 1564859) (lf 8456454222) (lf 1564859) (lf 1564859)) (node (lf 1958091) (lf 7969822183543728963604) (lf 1958091) (lf 1958091)) (lf 3473749)) (node (node (lf 55528894341157) (lf 112155421147180) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 1022405085738827788) (lf 14027399365) (lf 14027399365)) (node (lf 9445818463007429755056) (lf 1044956070567280672) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3359103))) (node (node (node (lf 1646727) (lf 102263642112058) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 918833285667848244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 1044959919260631078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1720444884832141374)) (node (node (lf 1204243) (lf 1135039056419192944) (lf 1204243) (lf 1204243)) (node (lf 12416508055) (lf 112155958034508) (lf 12416508055) (lf 12416508055)) (node (lf 108203214782563847118798886) (lf 7231862344203410636812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391789)) (node (node (lf 50029725442059) (lf 126450682937372) (lf 50029725442059) (lf 50029725442059)) (node (lf 14161600707) (lf 138546787336276) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 846773497035620374) (lf 7315497005) (lf 7315497005)) (lf 3318163)) (node (node (lf 10847144907794660253702) (lf 126450682986540) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679437) (lf 1022413881966198798) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 990888686185218086) (lf 2007219) (lf 2007219)) (lf 8926167068))) (node (node (node (lf 5033287691) (lf 9060728910) (lf 5033287691) (lf 5033287691)) (node (lf 132503030849681) (lf 98962087002164) (lf 132503030849681) (lf 132503030849681)) (node (lf 1810649) (lf 1022435875017654328) (lf 1810649) (lf 1810649)) (lf 3178761)) (node (node (lf 1220629) (lf 6040158236) (lf 1220629) (lf 1220629)) (node (lf 466969) (lf 1135019264605601868) (lf 466969) (lf 466969)) (node (lf 7047274537) (lf 990910674673270796) (lf 7047274537) (lf 7047274537)) (lf 3440955)) (node (node (lf 10805797015) (lf 8456421404) (lf 10805797015) (lf 10805797015)) (node (lf 918844288368394372) (lf 8456454230) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 1153029267081691162) (lf 8523735087) (lf 8523735087)) (lf 3539307)) (node (node (lf 3825606697) (lf 125352782102572) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 124809334915092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 7969849220534656024624) (lf 7852564533) (lf 7852564533)) (lf 5637505031))))) (node (node (node (node (node (lf 155659) (lf 126452763508780) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 810743596478529582) (lf 12416524455) (lf 12416524455)) (node (lf 44535523106831) (lf 1022405086409916438) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 990906279042613296) (lf 2023543) (lf 2023543))) (node (node (lf 10403045515) (lf 126452763508820) (lf 10403045515) (lf 10403045515)) (node (lf 1080961229026295952) (lf 1035926877187555380) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2105561) (lf 124808529936464) (lf 2105561) (lf 2105561)) (lf 3326217)) (node (node (lf 46732801155093) (lf 8456077340) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 1135019264605634636) (lf 34638576115739) (lf 34638576115739)) (node (lf 7584161833) (lf 5903633721598635327502) (lf 7584161833) (lf 7584161833)) (lf 3277119)) (node (node (lf 1319063) (lf 8456454172) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1135033558256894038) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 140752253567002) (lf 131957436235950) (lf 131957436235950)) (lf 3457393))) (node (node (node (lf 106501) (lf 1026916381478387758) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 95665967972398) (lf 11745452195) (lf 11745452195)) (node (lf 14027432081) (lf 1022435873004388378) (lf 14027432081) (lf 14027432081)) (node (lf 1693417238545760312) (lf 120959031279678) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 43433863553039) (lf 125353251864666) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824083) (lf 1026922976333381690) (lf 12550824083) (lf 12550824083)) (node (lf 827491) (lf 124809335406672) (lf 827491) (lf 827491)) (lf 3277079)) (node (node (lf 1252047976952643590) (lf 98961818288156) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 138551150198964) (lf 8456405070) (lf 138551150198964) (lf 138551150198964)) (node (lf 909387) (lf 6789140490831622602772) (lf 909387) (lf 909387)) (lf 3440973)) (node (node (lf 1319057) (lf 95665967710252) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 1080989263351119972) (lf 7047028807) (lf 7047028807)) (node (lf 132507057856689) (lf 990899680899006496) (lf 132507057856689) (lf 132507057856689)) (lf 3506553))) (node (node (node (lf 139271) (lf 98964502642695) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 8855464071760653877294) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623812) (lf 1022413883442593828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664527069) (lf 1044956074325377112) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5436219409) (lf 125353252077668) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1026922976333479994) (lf 134702591025301) (lf 134702591025301)) (node (lf 128108474179749) (lf 1153002877862707212) (lf 128108474179749) (lf 128108474179749)) (lf 3178789)) (node (node (lf 14563877015) (lf 112155823800348) (lf 14563877015) (lf 14563877015)) (node (lf 4228259873) (lf 131949851967566) (lf 4228259873) (lf 4228259873)) (node (lf 9224444023323630321834) (lf 140750106034196) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473751)) (node (node (lf 125906229436579) (lf 112158642372652) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 124807187365900) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 1153018272636338212) (lf 974947) (lf 974947)) (lf 3506559))) (node (node (node (lf 1253521) (lf 112158642372613) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 98961818501172) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 103365905178672) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 3422773267) (lf 138546921832453) (lf 3422773267) (lf 3422773267)) (node (lf 16577257623) (lf 112155958083660) (lf 16577257623) (lf 16577257623)) (node (lf 128108608413863) (lf 990893082486964236) (lf 128108608413863) (lf 128108608413863)) (lf 3359023)) (node (node (lf 12550627475) (lf 6040485916) (lf 12550627475) (lf 12550627475)) (node (lf 55530505150531) (lf 125352782102612) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 1153009475872096282) (lf 15906676941) (lf 15906676941)) (lf 3457381)) (node (node (lf 15503515811) (lf 125351037157420) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386436) (lf 1044959917650018318) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 990893084902883376) (lf 1859763) (lf 1859763)) (lf 131950321729564)))) (node (node (node (node (lf 1138821) (lf 138547391594540) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 9297996778346138517550) (lf 15637749925) (lf 15637749925)) (node (lf 44535523156041) (lf 1022431474689376278) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800679) (lf 1044956071641022512) (lf 8523800679) (lf 8523800679))) (node (node (lf 24740957921293) (lf 8926511188) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187619) (lf 1026919679543509044) (lf 3557187619) (lf 3557187619)) (node (lf 2105505) (lf 127558584074344) (lf 2105505) (lf 2105505)) (lf 3260685)) (node (node (lf 83418980840614172431630340) (lf 95662746484764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104749883086422042) (lf 1026932873683042380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 132506789388489) (lf 846773496498749454) (lf 132506789388489) (lf 132506789388489)) (lf 3440961)) (node (node (lf 12819062935) (lf 125352782102556) (lf 12819062935) (lf 12819062935)) (node (lf 98530627489893313900199942) (lf 1035953265466703962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454063665) (lf 7969786161343779700768) (lf 62129454063665) (lf 62129454063665)) (lf 3359091))) (node (node (node (lf 1155205) (lf 95666572345390) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 1080959575597416494) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1022407286104293408) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 127558114312296) (lf 1007675) (lf 1007675))) (node (node (lf 11745239183) (lf 138547525812314) (lf 11745239183) (lf 11745239183)) (node (lf 29140480991253) (lf 102263037739066) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892579) (lf 124809335472216) (lf 1892579) (lf 1892579)) (lf 3375389)) (node (node (lf 1677910037) (lf 1080962874132037660) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 131948912230478) (lf 1564735) (lf 1564735)) (node (lf 614443) (lf 1153011674492731412) (lf 614443) (lf 614443)) (lf 3178833)) (node (node (lf 11208532131) (lf 98962086723628) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1135033558391292006) (lf 5973352521) (lf 5973352521)) (node (lf 132506789224625) (lf 7969930276531855818784) (lf 132506789224625) (lf 132506789224625)) (lf 3375485))) (node (node (node (lf 598033) (lf 102259816349703) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 9298239972726016966702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486509076) (lf 1022435873675477028) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 9445872513900345131228)) (node (node (lf 14026940559) (lf 1080990363466727526) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 102263037837370) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707908163813707907236) (lf 6493974566855176880140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309861)) (node (node (lf 12416458905) (lf 1035940071326973980) (lf 12416458905) (lf 12416458905)) (node (lf 175926021586976) (lf 126450683002964) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584194637) (lf 1153029266679037972) (lf 7584194637) (lf 7584194637)) (lf 3342681)) (node (node (lf 8412526037914533249156) (lf 125351037091884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 124809334849548) (lf 6107537483) (lf 6107537483)) (node (lf 811059) (lf 8560118002699601379364) (lf 811059) (lf 811059)) (lf 95666437472284))) (node (node (node (lf 1646745) (lf 5772001287) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 1135006070466002996) (lf 7583703087) (lf 7583703087)) (node (lf 1558312547387064394) (lf 124809335144496) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3293443)) (node (node (lf 14161191059) (lf 95660598984732) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675349635222) (lf 1080976068271833164) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076870067985174806694) (lf 140750105968652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 18143888236557) (lf 138546787287068) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 1135039055815114836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523751535) (lf 990888685379911706) (lf 8523751535) (lf 8523751535)) (lf 3408231)) (node (node (lf 2751782949) (lf 125351037190188) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 1022407285298987028) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 882808892869345328) (lf 958565) (lf 958565)) (lf 138546786828295)))) (node (node (node (node (lf 1204363) (lf 9060728876) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 918829987535618094) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 140752723296278) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986815065) (lf 120958897029176) (lf 7986815065) (lf 7986815065))) (node (node (lf 81000834017446539126980612) (lf 6040502279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289668610479358230546) (lf 918836583800078394) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 17248788689) (lf 140752723673156) (lf 17248788689) (lf 17248788689)) (lf 3260687)) (node (node (lf 83572884127876) (lf 1026916379263352860) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 9298239989218691383372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1049465172316979368) (lf 140752253468686) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178821)) (node (node (lf 1237135) (lf 1135039055815114780) (lf 1237135) (lf 1237135)) (node (lf 1035937878814244998) (lf 1080990361923141722) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510795824) (lf 990893083829141536) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506547))) (node (node (node (lf 122887) (lf 98964972666932) (lf 122887) (lf 122887)) (node (lf 59926403915789) (lf 1080959575597432878) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107586627) (lf 124807187529760) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 1153040264614051902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214731791) (lf 9060728922) (lf 2214731791) (lf 2214731791)) (node (lf 11363716796102272647188) (lf 1080966172667183162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 57731139018789) (lf 127558584336488) (lf 57731139018789) (lf 57731139018789)) (lf 3490077)) (node (node (lf 2214797333) (lf 102260219002908) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 126450683035726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941707) (lf 1153018271562596372) (lf 1941707) (lf 1941707)) (lf 3375445)) (node (node (lf 55528357404707) (lf 1026922976333217836) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027399367) (lf 1022398488668962828) (lf 14027399367) (lf 14027399367)) (node (lf 8892402629997261095088) (lf 990910676015448096) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3473789))) (node (node (node (lf 1106053) (lf 1135009369605242938) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 837768492375031860) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104419557713788950) (lf 1022424878693253158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9335178535360133824700)) (node (node (lf 11879587985) (lf 126452293746693) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1080966173606936634) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65427989127207) (lf 1153009474932572172) (lf 65427989127207) (lf 65427989127207)) (lf 3260711)) (node (node (lf 32437539397651) (lf 5772001308) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 125351037190228) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 1044956069761974292) (lf 7315693613) (lf 7315693613)) (lf 3473755)) (node (node (lf 10846892702916925472774) (lf 5772050476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521035) (lf 1022399588314824718) (lf 6107521035) (lf 6107521035)) (node (lf 2056437) (lf 140752253648932) (lf 2056437) (lf 2056437)) (lf 102263507337244))) (node (node (node (lf 1812045835) (lf 8456355845) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 1026919677798547508) (lf 7583703081) (lf 7583703081)) (node (lf 12765696388194831515674) (lf 124807187726392) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3514795)) (node (node (lf 12013756563) (lf 5234851868) (lf 12013756563) (lf 12013756563)) (node (lf 466997) (lf 1026932871938097228) (lf 466997) (lf 466997)) (node (lf 7584161895) (lf 1153029266142167052) (lf 7584161895) (lf 7584161895)) (lf 3522869)) (node (node (lf 1279039888305635340) (lf 126450683002908) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571876035) (lf 126450683035734) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449927759) (lf 140750106083354) (lf 7449927759) (lf 7449927759)) (lf 3359083)) (node (node (lf 3288670245) (lf 8456454188) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 1022431474555158548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566549) (lf 120958896963632) (lf 8389566549) (lf 8389566549)) (lf 102263507337260)))) (node (node (node (node (lf 1597587) (lf 95666437734446) (lf 1597587) (lf 1597587)) (node (lf 3020251147) (lf 95663283617838) (lf 3020251147) (lf 3020251147)) (node (lf 12396716465226540187664) (lf 1022418280818081818) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693418338862825560) (lf 990899682509619256) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 918813498284261508) (lf 138547391594582) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 918836587021303866) (lf 1532083) (lf 1532083)) (node (lf 14564335777) (lf 124809335324742) (lf 14564335777) (lf 14564335777)) (lf 3326229)) (node (node (lf 1237015) (lf 95665967710236) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 6040485966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 893027) (lf 846764700808249364) (lf 893027) (lf 893027)) (lf 3342661)) (node (node (lf 2214830105) (lf 95663283355692) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 131949851967578) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 140750106132512) (lf 132507192074417) (lf 132507192074417)) (lf 3408249))) (node (node (node (lf 1171591) (lf 1080962875541815348) (lf 1171591) (lf 1171591)) (node (lf 11068532857727317475340) (lf 1080959575597465646) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972369429) (lf 124809335013408) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711436586065756268) (lf 140752253911108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288473613) (lf 1080989262411497479) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1035930175722405946) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678076771388835266596) (lf 6493920523659648335884) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 5972959257) (lf 1080966172666970140) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 1135032458745249870) (lf 12819325103) (lf 12819325103)) (node (lf 1958059) (lf 990893083023835156) (lf 1958059) (lf 1958059)) (lf 3490133)) (node (node (lf 88253503491431971867082756) (lf 112155823800364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 1022407284762116108) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 140752253616160) (lf 974965) (lf 974965)) (lf 3383707))) (node (node (node (lf 1187973) (lf 112159112200268) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 918833285802065972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 140752723427366) (lf 1777753) (lf 1777753)) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 131949851967493) (lf 1543675923) (lf 1543675923)) (node (lf 16577405095) (lf 112156226469964) (lf 16577405095) (lf 16577405095)) (node (lf 108203214782563297027211302) (lf 846773496364531724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440941)) (node (node (lf 50031738724379) (lf 131948912164892) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 8456454228) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 990888685111476246) (lf 16175177957) (lf 16175177957)) (lf 3514795)) (node (node (lf 11745435815) (lf 131948912214060) (lf 11745435815) (lf 11745435815)) (node (lf 44535388921925) (lf 1022418280012775438) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 8560081975002093977638) (lf 2023651) (lf 2023651)) (lf 5637373959))) (node (node (node (lf 9597722763) (lf 8926183508) (lf 9597722763) (lf 9597722763)) (node (lf 97318457376912) (lf 1080962874132316212) (lf 97318457376912) (lf 97318457376912)) (node (lf 1810641) (lf 124809335210040) (lf 1810641) (lf 1810641)) (lf 3211529)) (node (node (lf 29139004465171) (lf 125351036813340) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622761) (lf 112158642454604) (lf 12416622761) (lf 12416622761)) (node (lf 7584161893) (lf 1153040261258608652) (lf 7584161893) (lf 7584161893)) (lf 3473723)) (node (node (lf 12819112091) (lf 125351037190172) (lf 12819112091) (lf 12819112091)) (node (lf 8412634141899923931268) (lf 1035953265466703958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449731119) (lf 990906277566218266) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 7046832169) (lf 1080990361923141676) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1044959918052671508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 990896383437815856) (lf 7852433461) (lf 7852433461)) (lf 8926216236))))) (node (node (node (node (node (lf 548875) (lf 131948911886341) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 810743598894448686) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551622) (lf 1022407285433204758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1040503) (lf 1153035865627951152) (lf 1040503) (lf 1040503))) (node (node (lf 13624369291) (lf 131950321729620) (lf 13624369291) (lf 13624369291)) (node (lf 131953274978448) (lf 1080962874132348980) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777825) (lf 124809066807384) (lf 1777825) (lf 1777825)) (lf 3178765)) (node (node (lf 46732801187861) (lf 810743593928343580) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 112158642487372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108807456308923179341512744) (lf 1153003977508569102) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 12819112079) (lf 1035953265466703900) (lf 12819112079) (lf 12819112079)) (node (lf 56630151028807) (lf 126452293746774) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 1153049058291286042) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 172037) (lf 1080959577006932014) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 95663283666990) (lf 12550791339) (lf 12550791339)) (node (lf 16174948553) (lf 124809334964250) (lf 16174948553) (lf 16174948553)) (node (lf 1024123) (lf 140750240579646) (lf 1024123) (lf 1024123))) (node (node (lf 9961448974183116652550) (lf 125353386082394) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 1035930175722340410) (lf 1482805) (lf 1482805)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (lf 3293463)) (node (node (lf 10268893331) (lf 98962086723612) (lf 10268893331) (lf 10268893331)) (node (lf 138551150198964) (lf 6040502350) (lf 138551150198964) (lf 138551150198964)) (node (lf 909355) (lf 846766899831537684) (lf 909355) (lf 909355)) (lf 3457357)) (node (node (lf 2617548835) (lf 98961281417260) (lf 2617548835) (lf 2617548835)) (node (lf 5436416069) (lf 1135032458879664228) (lf 5436416069) (lf 5436416069)) (node (lf 141303419347121) (lf 1153029267484344352) (lf 141303419347121) (lf 141303419347121)) (lf 3539321))) (node (node (node (lf 204807) (lf 98965107228724) (lf 204807) (lf 204807)) (node (lf 91276186993368266130636814) (lf 1026916381008625710) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308436063486623764) (lf 1022418281489170468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664527037) (lf 140752254074968) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9731956877) (lf 125352782102535) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1035930175722438714) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705543946405) (lf 846761401736445964) (lf 134705543946405) (lf 134705543946405)) (lf 3195173)) (node (node (lf 10805780629) (lf 112155958018076) (lf 10805780629) (lf 10805780629)) (node (lf 3825606689) (lf 138546921832526) (lf 3825606689) (lf 3825606689)) (node (lf 1941613) (lf 990896381558767636) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 125906229469349) (lf 5637783596) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 1022425976460066828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 974931) (lf 846777896021721124) (lf 974931) (lf 974931)) (lf 3539327))) (node (node (node (lf 1384593) (lf 112159112544332) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 98962086936628) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 138001327194160) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 10134659219) (lf 138547391611004) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 112156226519116) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076870068535266394310) (lf 1153022669072302092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327)) (node (node (lf 12550627467) (lf 125351037141020) (lf 12550627467) (lf 12550627467)) (node (lf 55531042021443) (lf 1080990361923141716) (lf 55531042021443) (lf 55531042021443)) (node (lf 16980484301) (lf 990882088310046746) (lf 16980484301) (lf 16980484301)) (lf 3506533)) (node (node (lf 15503581351) (lf 131948912230444) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531386380) (lf 140752723230734) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224480056518695862450) (lf 8560118009296671146032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131948911755271)))) (node (node (node (node (lf 1204357) (lf 8456077317) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 918829986730311726) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434573) (lf 1022435872735952918) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 140752253747248) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217707533) (lf 8456404999) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 1035926878798266420) (lf 3557187603) (lf 3557187603)) (node (lf 14832836817) (lf 17181409379) (lf 14832836817) (lf 14832836817)) (lf 3293453)) (node (node (lf 83418980840616371656237060) (lf 95663149137948) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124557991190806554) (lf 8855473095452583051340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1080992019110461640) (lf 990888684574605326) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473729)) (node (node (lf 1269911) (lf 1080990361923141660) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 1080989262411497562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312605488510992464) (lf 990888685782564896) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391859))) (node (node (node (lf 1220741) (lf 837768495663366196) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 1135002771931168814) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1022408385615937568) (lf 5839167571) (lf 5839167571)) (node (lf 2072827) (lf 17181671612) (lf 2072827) (lf 2072827))) (node (node (lf 783705509597364358) (lf 8456454149) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 102260353433658) (lf 31339638464533) (lf 31339638464533)) (node (lf 1859779) (lf 1044959922616074328) (lf 1859779) (lf 1859779)) (lf 3391773)) (node (node (lf 2214797335) (lf 98964502642716) (lf 2214797335) (lf 2214797335)) (node (lf 4228341807) (lf 138546787303502) (lf 4228341807) (lf 4228341807)) (node (lf 109412288176133264657432618) (lf 6789194534027151147028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211601)) (node (node (lf 12013838499) (lf 1026919677798285356) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 1135039055949430896) (lf 7047094345) (lf 7047094345)) (node (lf 141303419117745) (lf 990906277968871456) (lf 141303419117745) (lf 141303419117745)) (lf 3391869))) (node (node (node (lf 335897) (lf 102263507550266) (lf 335897) (lf 335897)) (node (lf 97318524510351) (lf 1080959576537169966) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587207) (lf 124809335046180) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345131196)) (node (node (lf 10805715085) (lf 1135033558256893957) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1026922978078392378) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003056068993060733092) (lf 846764700271378444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407)) (node (node (lf 14563942553) (lf 1080976068271767580) (lf 14563942553) (lf 14563942553)) (node (lf 175925618933792) (lf 131948912230484) (lf 175925618933792) (lf 175925618933792)) (node (lf 7584194605) (lf 990906277163565076) (lf 7584194605) (lf 7584194605)) (lf 3359067)) (node (node (lf 1026919682161262724) (lf 131948912164908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214723) (lf 1044959917515800588) (lf 5302214723) (lf 5302214723)) (node (lf 679987) (lf 1153022670682914852) (lf 679987) (lf 679987)) (lf 95666571690012))) (node (node (node (lf 1646761) (lf 9060401230) (lf 1646761) (lf 1646761)) (node (lf 3288703017) (lf 98964502855732) (lf 3288703017) (lf 3288703017)) (node (lf 1558312547387064346) (lf 1044959919931719728) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3326211)) (node (node (lf 10403111059) (lf 98959536521244) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974287171734) (lf 1135019264605585484) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1908841) (lf 990896381021896716) (lf 1908841) (lf 1908841)) (lf 3391797)) (node (node (lf 15944730714125) (lf 8456405020) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 131949851967572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211023) (lf 1153018271965249562) (lf 7584211023) (lf 7584211023)) (lf 3424615)) (node (node (lf 3288670247) (lf 126450683035692) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 1022418280415428628) (lf 114912724033677) (lf 114912724033677)) (node (lf 958549) (lf 891816092124102704) (lf 958549) (lf 958549)) (lf 8926511132)))) (node (node (node (node (lf 1335435) (lf 810743599364210734) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 9298077843139431333934) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418129) (lf 1022405086678351898) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986815033) (lf 140750106329144) (lf 7986815033) (lf 7986815033))) (node (node (lf 81000834017453136398098436) (lf 9060434006) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1482931) (lf 918836584202731578) (lf 1482931) (lf 1482931)) (node (lf 14832771233) (lf 140750642700356) (lf 14832771233) (lf 14832771233)) (lf 3178773)) (node (node (lf 810731505810817156) (lf 1035923578652311580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 1080976069211586636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1080992019110232232) (lf 846761402273316884) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195205)) (node (node (lf 1564823) (lf 131949851967516) (lf 1564823) (lf 1564823)) (node (lf 1035937878814244998) (lf 1135033558256894042) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488242360368) (lf 936852087324147744) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3539315))) (node (node (node (lf 188423) (lf 98964972716084) (lf 188423) (lf 188423)) (node (lf 11068262641749675245580) (lf 1135002771931185198) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107586579) (lf 1022425977802244128) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 1044956072580546622) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3288473615) (lf 1035953267547095140) (lf 3288473615) (lf 3288473615)) (node (lf 11363716797751741415444) (lf 1135009369000935482) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 107598678076773038304280644) (lf 17181728988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522845)) (node (node (lf 3825410069) (lf 102260353220636) (lf 3825410069) (lf 3825410069)) (node (lf 1432213954964701230) (lf 131948912263246) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1941675) (lf 846777894947979284) (lf 1941675) (lf 1941675)) (lf 3391829)) (node (node (lf 55528357437477) (lf 1080966172666970156) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 1022399588180606988) (lf 14564270279) (lf 14564270279)) (node (lf 9445818464107209818288) (lf 8560262115688654241824) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3506557))) (node (node (node (lf 1187975) (lf 102263507894330) (lf 1187975) (lf 1187975)) (node (lf 105015240155279) (lf 837768495193604148) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511405016791359471638) (lf 1022425978204897318) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884832141422)) (node (node (lf 14027071633) (lf 126452763705446) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1135009369135480890) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 57731273252903) (lf 6493992581253686394892) (lf 57731273252903) (lf 57731273252903)) (lf 3309863)) (node (node (lf 50029725442067) (lf 6040436764) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 126450683035732) (lf 14161584323) (lf 14161584323)) (node (lf 8389501005) (lf 140752253517844) (lf 8389501005) (lf 8389501005)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 6040485932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 1022405085873045518) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 6789194543922755797030) (lf 2007267) (lf 2007267)) (lf 112159112134684))) (node (node (node (lf 5033271307) (lf 8926511182) (lf 5033271307) (lf 5033271307)) (node (lf 91882494582086001678942224) (lf 1080962874132299828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16980353229) (lf 1022425979412856888) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 14161240211) (lf 5637505052) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 1035940071327055948) (lf 3825639465) (lf 3825639465)) (node (lf 62129454243881) (lf 990906276626694156) (lf 62129454243881) (lf 62129454243881)) (lf 3359035)) (node (node (lf 1279038238836817932) (lf 131948912230428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 131948912263254) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927727) (lf 1153025968546758682) (lf 7449927727) (lf 7449927727)) (lf 3391851)) (node (node (lf 3825541157) (lf 1080989262411497516) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 1022435872601735188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 1044938479454978096) (lf 8389566517) (lf 8389566517)) (lf 8926117932)))) (node (node (node (node (lf 1597603) (lf 95666437783598) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 95663552053294) (lf 3959808043) (lf 3959808043)) (node (lf 12396716465226405969936) (lf 124807187480602) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1693418338862825528) (lf 1153040264211398712) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 112159649513604) (lf 8456421381) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466531) (lf 102260219166778) (lf 1466531) (lf 1466531)) (node (lf 17248755873) (lf 1044959921408114758) (lf 17248755873) (lf 17248755873)) (lf 3162391)) (node (node (lf 1252013892092182534) (lf 918833285130780700) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227823600260169882) (lf 125351037141070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893003) (lf 990879888884105236) (lf 893003) (lf 893003)) (lf 3162439)) (node (node (lf 2214830097) (lf 95663551791148) (lf 2214830097) (lf 2214830097)) (node (lf 4899528773) (lf 138546921832538) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363505) (lf 7969849211738563002400) (lf 141303419363505) (lf 141303419363505)) (lf 3424633))) (node (node (node (lf 1237127) (lf 1135006071070359604) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786243596) (lf 1135002771931217966) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 46734814781461) (lf 1044959918857977888) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224719037) (lf 140752253927494) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5435957261) (lf 1080989263955099748) (lf 5435957261) (lf 5435957261)) (node (lf 134702859493557) (lf 1080966172667199546) (lf 134702859493557) (lf 134702859493557)) (node (lf 130307766132901) (lf 6789068428839538032652) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 5973155865) (lf 1135009369000722460) (lf 5973155865) (lf 5973155865)) (node (lf 1564847) (lf 125352782102606) (lf 1564847) (lf 1564847)) (node (lf 1859787) (lf 1153022669609173012) (lf 1859787) (lf 1859787)) (lf 3539285)) (node (node (lf 88255274414891845003001860) (lf 112155958018092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 1022408384273760268) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 1153049058693939232) (lf 958563) (lf 958563)) (lf 3408255))) (node (node (node (lf 1253509) (lf 1026932874152804428) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 918833286070501428) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401685) (lf 1022418282294476848) (lf 5973401685) (lf 5973401685)) (lf 14093884496544902529086)) (node (node (lf 1812111379) (lf 131950321844336) (lf 1812111379) (lf 1812111379)) (node (lf 16577405079) (lf 1080976068271784012) (lf 16577405079) (lf 16577405079)) (node (lf 131407277777063) (lf 7674638245168773726220) (lf 131407277777063) (lf 131407277777063)) (lf 3457325)) (node (node (lf 50031738707987) (lf 138546787237916) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1035953265466703956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980517101) (lf 1044956069896192022) (lf 16980517101) (lf 16980517101)) (lf 3375461)) (node (node (lf 15503532199) (lf 138546787287084) (lf 15503532199) (lf 15503532199)) (node (lf 44535388921869) (lf 1022431474152505358) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 8560118003799113007142) (lf 2023603) (lf 2023603)) (lf 8926216220))) (node (node (node (lf 10403029131) (lf 8926216276) (lf 10403029131) (lf 10403029131)) (node (lf 131953275027624) (lf 1135006070466068532) (lf 131953275027624) (lf 131953275027624)) (node (lf 2105565) (lf 1044959920468590648) (lf 2105565) (lf 2105565)) (lf 3227913)) (node (node (lf 46731190509587) (lf 126450682658844) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622745) (lf 1026932871938129996) (lf 12416622745) (lf 12416622745)) (node (lf 62129454227529) (lf 1044956069225103372) (lf 62129454227529) (lf 62129454227529)) (lf 3506491)) (node (node (lf 1319067) (lf 126450683035676) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 1135032458745249878) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 1153035864151556122) (lf 16175194343) (lf 16175194343)) (lf 3375473)) (node (node (lf 7046897705) (lf 126452293746732) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 140747421278228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 1153025970023153712) (lf 16980549861) (lf 16980549861)) (lf 125351036813317))))))
set_option maxRecDepth 524288 in
private def p27796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1caa667c33306622062663ccc7199e05bc6b04cc782d605c46634e9b9d361bda7bbc7b90cee0d227b7c1bb1edd3dd614582b09ee70ac43b2c7650f0e1bca7b8c32905a93dbe2fd84a50aaa099c10b84b904721d8c3d086dc9ecb099c7b24e8b9d161742372c7bd0dc93d760f68c5a849f093c12b831e812f014c7ae80969edb1604113833904c53dae02e806104f9349e0178031020e0cac6934f698afe13a27b3ce890e113d9610b82489ec71e1c3b2467f8f3219fc029441d883a3d167a280529ec31d8c3d087b284a309440f44f5f8e921a7e3d4869e9e9b05347a6478f8f621e3c2e84f5383423d4c35146998f561a627aecf510cf93a9e06e81208d133a9c3444f5b885201c27acc03f00820bc27abc5fb0f231e843c885d08ddf1ec43774f558d721a463d486909ea71e6435e47458c22114c3a284d89ea31eac3444f4f832e0bb27a6c0d500e13d2e06b8070914f229c45280709e931cd4223468180a61a043a54f4780a6107c7a2c67f0f321cc27a1c03d04c51b263cc86c89193231446480709d0b054403847578c1e10cc23787570eba1bfc3e28e8506153d06098813f08a93a5672985f51d2911d61858ed308e93cfe2ac863a9da71c0438987588e871e843a147758a5e163c76987749e7b15b43078f029d2718b40ae8e929e771c4c38047718f0e1dc279cc26704951eee3dd86f70cb318a432c85c9060d3cde74487ac9e6b1644132825a9e6701bc14344dd894e1372798c60d0ae6195a797c38b09b13b9674b8ee49e5b1444795c20f06013ca60488f2786d60fa2792c26706993c8e1df80708d571ea43554f218d02014a78fc43308a93c7627285148cf319e436c4f1b82da08ea3d7c56d0cad1de63bc852e8ce319c43d74f19881e1652774c2271dd13c5e0a98e5c9da318ac1e685571da13c5611385449e273bcc2a24f0b9e161d0a3a7c7bd0e9d3b96315847108de1494772465d8c521972788c7af0f621c2a74bc6270f761efc33c86710f5a1d4474b4e678c62399a787c22d02ce3c3619d8ee09cbb18c414e833b06310a0e1998e5c84ff0a0c033827e9e171e843e046358c5218d47648f098c5218342b986589e0f081c10084ca9e0b12b425881e89e07396432b4f018cf21dd4297463d8c7a3bfe29787ad0f7a1dd277ec7290eba1b8233ac6750ead3ba614e81530c623ba277dc5571df318a477b86350e231eb433c874f0f761c4277bc3d10af218a42de85c10cae3a1c2364ef58f621d42760c631053a3b02779c3d907ae0082778c6571d0f3a1c3a84eef8bce3bb6043835d01ee0082775c2730b213ba619e831e9dcf1dbc3e04ee58b8e195a771c4af09620082770c631053a0c7a76fc60f0cad1c9e3c387269dbb11dc2b386529db7153c20783cb01220f9a76cc5911daf1ebc3d887809dab39343bf4ec58a9e3b142c886e51da71ef43bf4ed18f7e19c43a887bb0cf21eb431a85c108d93b3e2b68ecd8c521962765c4ab0bfe158c2654ec99d621eea32fc6290cbd1dbe3d0876e9d8f087c1244ec5842e09a412447778eee14ba26ec38b09b91d163b887870e893abe20585948cbf085c19982670cbe3abc1244ec38a5e1d543c387789d830cec18b4e7f9cfe197a75fc42f08a53af629c85311d79195e31486569d7b17fc2654ebb88da0f9c75bceb70e9d3ae63dd8eb78f7a1c8a75ac15106013ace3a78eb18f7a1eb2373c7870dcd0936314821f066a093432f8eaf8dce1e1c3e146818efa1a02756c2a10bce03cc1754eab86a60e5216bc031040206b40e642cd859a176c16b4ea98d323a9e3d586ba9d4b03b407585e69c930a6418b409b8b02028404d8561010608a42a24db7852e0baa6d6c6131c9136ae246848b0b6d36a66d48dab074236b26d8cdb11b6e0ebc6d64db187620eb46d84da987460eb46d44ea3835a072c0e4860305a13a860d681ca86b3010c1ac83928003001c000844106d93a7e020820500e1044e0748149022536fe02183b900e136ce6df858d1b653a76016809a8d8f1eac3634003800e000c0008053071a19ec38fc7a90e3d108621080709d3719e43d6863c9d33189c37b86ff0cf219d43d687571d2f11bc23885c11d2b147c31e4e93861a173c2394e91837619ca747c62f0ac617fc3274e8d878601c228ec51d0c7a1eb433c86f70f1a0c1c29585d08a3b147429085d1060e3a2e3c887a10df51c9607381188ce70dac2fc8091094a12f43b186730dba1c94735852d07d13a263de86f69d0f19c43df4e858a4e1962741c3291c4d39ae2ad8e6a9d0318a419a857b043e197473fce6d0615399625285fb0aaa399273ec29905a9132625584c89cf71a8c3cc86929cf306cc13282388e2318a42bc83d10cae171c23646778cee1c4273bc29d0bcd39d631d8521060d39ce1bb80209ce317dc2ac86369cdf18c414e83169cc70c242e18e629cdb1efc37cc7b10df139ae048823c9cd30a2c1834e67853a089c18b4e65837612f2731c30b0a4218da730c3bf0a2d397e314874f0ea219e433887ad0f7e18d428d86569cbb18a432d87bf0ce21d441e6855b1cb6172c2364e5b8c5215ec10b86591cb314bc3df87778f621dda72bc5eb0aae18da72ac5f105ea1882729c62b086211b2728c2670af60ccc1a486591c9f1c24726c7bd0f75392e04881749c9312b42c181e709d91446032806b050d143e287806f0a21) (q (ReplayFast.packedGroup 6 0x1eb27fec67f0d253fee2198431169d3fe627784ca9fef01a41be4ff59d6611c27e2c42f1f893fce2fa8f9b1d66349a7f8c3210ca93fbe10d830a85571ce43ad8791088e0aac3104f45875e07fc20dcf4508353fb630385eb1fc53fae0408e9c9fd310c43cf4fe78bce3f961ab837a9fc7397c236851f0a4a3f7e31b8ec90cad1e7e2fa879f1cbe11b43df8fde9fc339342368fdf8a4a195a7eec5f9085e111439d87351ec61c6c25b84531fb713bc1c284e69fb319d42374fd79d9218da7eac35307253f4e393873a9fa317cc2a88f969f7317b4219845f1f713f3e23b8fa0815708a4055825e9f9b19d43e28f309f973bd42364fc98bea3e6a7e3c36d0e0e014a7e2c45f08a53f0e2b185ff0c993f063c6861d1f7f1d043cd4fbd8aca0de42644fbb85e60b3a7d1c5631f453ee61b58eb09f6f19c43ce463d879618f27dac5ed09e6187a7d9c2130a2d3ec63ad87529f5f114c3a187529f5b089c18b4fab89e63a8e2a98ea29d633ac46934fa98f7e3bd46934fa78ab218da3cfcef50ce21e7a7d2c1210d3e19ba7d1c5ff09913e862b3864c9f3f11147cec73d0ecd3e6e2ab86369f333acc31c4f979d6618da7c7cf3706153d3639587549e7f3bd42374f3d88663cbe1e6846c8c7b189c10f863c9d8b08240e845138422144a75dc3d108d93ac62228ea78e721d4a751c36b096d3a5610f830e9d27132426686031ceb08240e44e638422145a729c2170ee53946332866e9acb117c30e4d27879a394a04bc025012d1ef61538d2688eb18b423a47b18c523cf23d5c62b1d751476313851c8f53189c73a4745894e1d123d0c3cd1d251d5e31687568f3f189c74a479984d23b1204dc02d01351e5e0188ea28f2b189c73147938c5239423c6c6111e5d197e2bd865e849b15ec12646738ab619ca3c3c4a71f1d093e318824e8f0b18b46b2477d806e3a9a128c04104a11dee1078f4c8ef318a4758476b8c4e3cfa000c3a900011d860688286861718b418544b7894a12da084c0270211136625384d8837f00a40df41bd805206f21b7c02b06dd0db6015836c86e300ac1b84095804a0252049c0250125048601b8120824b00dc0924123806e048a08fc037023d0436013810c814f00d405340a9806a02a20ebc03903ad076601c81d883ab00e40ea410f804e043a1b9c02b06e5070601481c083b700e40ed410b804e042a1c7c03b071d0e4601d8390871b00ec1c6465b8c52196a26dc4a709b51b6e3d886da8d5f1ec435747378f621cda3aec7b10ec11a163de86848d071ef434147418f7a1daa38dc7bd0e8119ae3be866a8e331df438d46d58efa1b52365c77d0d951a363be868c8d2b1df434a46698f3219a2389c7990e311b4e3cc86d28d471e6435146f58e261bd2371c7130dc51ade38986b68e8f1d743a3473d8eba1cf2394c75d0e511ad63ae86b48ee71e1c3bc47638f0e1e120d5c7a103551d6e3d0879e8de31e8437847398f421ce238ec7a10ec51c1e383871c8e9b1c1c3b947338e0e1d32390c7070e651c5e3838720852b1d6c14a46e98eb61ba236bc75b0dad1b363ad86cc8ccf1eac33346eb8f561c5a332c7a90cc91b3e3d486ce8ba31e5c2e846c38f2a1742360c7930ba11a163c685d08a5f1dec29742958dd60a520d5c6c303551a0e36081aa80a71a14029467d8d06014a33dc67d00a519be33d8052801719bc005466b8cd6002a336c66d001519a6334800a8ccf199c0054e7f866a15ec314815d043e39fa380c7010e261f1c76647518f7e1ec43a88472860f18b4183430f8c5a0c3a184c62d06110c36316830c8c77189c31d4e578c4e395a238c62b08e111b6315846c88df18ac23744738c5611ca25cc4a5097112ee25284ba897b129425e4e918ab63a421afc4af06bd3da62568f689ef715847bd4f9581a23a72783c4ab1e0d3aae0218eaa9dbb18bc76e4f938af23b7a724c6311c913a861008ea0822700bc08941e9808207a21cdc04307350e5602183948727010c1c9439980860e620e5c03103950c7e318831e8ca318bc328409f805a027a0d8c4b1036104660178118822b00bc08a40af807a02ba276c4ad09d91c960178724813b00b404e40a1805a028208bc02f022d046e017811a899712ac26544cf8956133a275c4ad09d513a625684e889cf12b427341c9806207220e8c03103a1073601881cc839f00c40e7437d80660df21bdc03306f50e06019838086ff00cc1bf438380660e0a18bc631062d0c663188318863718c418d431d8c620c72738c6271ce1133625584cc89a312ac26846558c5e1952329c62f0ca5193e317864e8c9b18bc3264f898c4e3e22782c0411e091996332800a9f23014c08486990cf90e5e1cb84af06b6179a07cc5e701f202262a0853f01123b8a7a7cf4f05d1385e6ce8e17068e37e27c7c57309b53e3601e804104b93e2e2aa81bb04713e263158629173d3e1e306860f17093e162bd85731495351e6778d4702e236821afc3b7077a0d7a7c1c16b02e233226a5c17f094533ce1b58d4b1af205bc6794e9b8c4e3a6a7c0ce4d0ebd358619a857b0def189c6b046798cf21bda7bfc5f30aa218de31386369efb1bcc36fc7870dbd3dee016803308460ffa7bcc3d11ca539a60b78c168c73189c31c4d65843e39a2690c1d304ca092266acd2119aa05bc6b24eb1886611ba6b0c6370f773ac43dd472b8f0e) (ReplayFast.packedGroup 6 0x77c76e890b06d6154c87e84a521c619144898431079a1a143af84b709fa1b0448c44bb885a1804483828b0bfe245448781df1dba242c1b590fd094a438c329855f11da24640dd84fd0c8e1d7c25d46478c5a438c34284311225077e216863f21fa191c32485ff122a1804483890f0ba60bd4883890911da15547f38919122a23b40dd855521c61f340ef87a31ec612e427784f3122e37547508f6883bf438c30f8fb509de245c7b4857f03be16cc2d880d904f9441e87e828b220e1bec3e0891d066244267668527060d441e145862d05ea43f425290e322031bc43ad8791056610f4310442d885a244a87dc61f21cb1d6c3c150cf84e608e26f4c2f51ee924363b190fa885b433c2778de9123a198448c890d1212439427e89150956440414e862f09ea245c30985e7065a23b4139854f099606cc2b68607085a1efc32b442d885a0a7477a86db04720854296831f220b054c23951019bd2198448c88ed04e62474486890921ca15b43038ecd0f7e1f1c77a867722021954190834905ea241a880c477121e349c48550cf9bd2247433089190ada433c87dceeb11d943de77a90f39e2e11ca775c54f1dd5433e30390cea1cb15b430390e30a6e151c2b1864111da245413984fd0b221e0c3bf871d1c9a12e476681bb065a3924483490da1ca0f4448650e59bd22474330891921ca43b42a788ec9bd337a448c855f21e613bc7e7890b0c9a244c1e6890f086243da360c4ef21c612942a9836b09e61b0448b87270afe0f9420585b0a1ef11f423685b10cea15fc3e290f7122d43ce7e7890b1bd224642af864d12260f3448784310c9e43f487190f3122a11f423687550ea61d6c87a891721f62424190890705ea187a87dc4a7079a18ac476855b04361dcc2b9891ca1ef3cc448e50f58a1215fc2d850f3879a10c4871855306d643ca6f4cfcf1216438c2a68de91d1e245427e890f12260dac21883cd21e712dc3af874f08d937a66f4864b11da161c13f82731c1d3f9e27e90e3064243d4483878303761c7425c4de98b0e3f3c317891321ee43ec27e84f5122a245c25584c9099606cc47690f312120c84483827f05ea09cc6f4820b0602184c14e806d1fcd43ce47690f312160f34315854d04364402881c61b08894406476858704fe09cc11c8c7121ff3c0436c50fd8c16244287dd0f711da161c13f82731c2143e63b986c0a1ef3f3c4858913079a243c21890f70eaa11b287bc4ef1f9e242c47687630a9a43d6139859121e715b448e50f19ec61d523b3c3e90e521d9a877c6611f9d43b62b68331210143ae198821b20f943a675d86750f6e18ea7b3cf6706911e263948788a1cf086c18350e5843623b2871c5ef121d438630985e6a1bf0d841fe4fbb8f861f047b1875b0972187c0d98fbaa1a343443e150dd853239f4167814902291d763ae8780a1b741c43e050d989fa435e25c90d30c3d435627e84b6a1a71d743ce50d18ec61642867ced50cad43362fa8636a19703cc07885e6a193160c12d50c7a17e19ba1ffc44101ba04321fbc3ff0a6a0fda383c39f06a2042c383836ca18b051c08a50c389ae075a860c0c30d7a068285fc69f023d42f601280bf0cdd13862708394a17714dc2a183fa8003000404950b983720dc285bc491091e16da85ac60309a10e36028804f080a0e3409186a98e2e1aa2374c44106a20db213bc67d0dd209da859c5310a760fea383c7070d3942c6384834aa15f1b3c0ea50ad81ce0452855c3a50cfd42a62a59008a14f184c2c181e709d1177e1a785910ec61c3a177c1f7005200dc0988f2085cf0bbc2ef82e6a053084c81450a582720374851c4510241428607a85e6a13f0a5c2f341af835e0732165c20d00363a94165909d8986073284dc4c50a3142660748114a12f1b343475095898a0dfa849c3ed06f5424603f809ca11f042c34b877d8d3e1df2846c6cf0d89422e34f8120a1130a840105069a0d21a4a843c4c106fd19667268e890cb1421638587090df2393432c50838bca177417650818c5a41fc3b986fd0f86196283fc5c50b9a41f6766907b9cda0c1a83cc0d301393b6676c8636a0ef082c0e55075834e06fc0ec84b309a61452791c0331e4541ce39b879ca0e31d6c30f47478e8e1e92837c5c9060d41b60a482bd060141ae03c80a8a0d31a8c08f506783de076a832c3ad194d418e0d381d8a0c31b3433e505f80ce0194180505d886610bc5ae505b8bde17c453c5059843e092a755c3b31d55415e3ad87c0837b069c0de425784ae032c13e5055870a116a829c14b023541465b78b1715222e947488a00a09f3b2431d504d853a40da825cec90c71412606780a0a08f06cc7355045818e0282821c57b1d99410630083210532193c29b831ca07f041c159503d8bd618e281dc5f51f4d40562a99014a0730a2c18450378672089c18f5035879a0fa2819c74f0d5940c6303865aa05f079c178502d83660ada815c065022940a61e28518a04f041c4cb5025837617ec25c50238862181c3cf50218bea18e280fc6010c9d40763048790a037078477950198c06179a80bc43108dd40561b584bc86270c4c2f350138c6e3b2432d50118e6e1efa807c60309914036294846ca01701f4010475782ba1d5a804c5f70c6d401e22f8454a00b117c22250038ab208e274bce970cb5394e2be8e52a00317dc31c4fff8d0a))) (q (q (ReplayFast.packedGroup 6 0x3d4415c8dc103da376416e81f91bee0a8425d8ea51bda0d4475a8051009e0ffc22090b89d4b012c00e8c6318ce0efc1bf837b09820f6c75285e71a6203dc6b58df507e633748b6c16f232d12ee15c8dc103da376416e81f91bee03c46ad804f003a318c63382a70976180c1628d3107fe37b4160c3bf06fd0ae60788d5b009e036c00e82b90c260b746ec81f31bee0b7c6f984c71bde114409086a10d321bac8b682a7058234c41ff916fa12a37b28b6c05103d6006c0e684b3098a37b41a8837108823ad68898d30898f0ee41ca42b998ce318c15091ad0bce07ac15c80f11ab6013c06d8eb51be6047c00d81eb039a131c6f684b322da37d435086eb00a245bc698844106e60f6c23c51ad81e2356c02781eb01b6006c07680f71a6235ac08f86a10d3246b46f981c9054e04240b591911b1146b602780f11ab6036c08f86a10d3200548d682a707fe04246f6816b1b1242fc6fa51ad83d6006c0e450bf82de42fc66e51ab99ba37d485fc0cf05cb0fcc04e42df82a20b5e1e2846a81e742fc34b40f183d6318c63380f11bc20b6c16f8dd903e607b46fb80f31b8103c60788c6318ce07c40fb81ff1bb237046fb82e505ad3d2e009800f07763d2a8d1c16b1b110b5e16b90ca81e307ac07391a3059a006c07882d12353180c0e551a5868636228d1d1a51bee468c0f58c6318ce0b6c3098dd901e607b46e051a7819e3a728d1d1a31bee46960f981ff1bb20b6c6f051a3854e039c6988051009e07ac06d801518c6319c8d290cb0c06468c28a51a581ce03c42e982df05a1468e03483b907860f141df8def1be237cc6f68441021a1a6c38c86e923430f6c1f1919f813a3372079c0f30036432c15c909ca33b11048cdc37b1bd9406614b901886a70d4c1d9837aa33302fc1f18092a32f01d40494f53825e3d4c0905195816a0664686514b81ba452c08682a720be385a8a5c6970d3e452a8c9c1a500e1464624f8df8a31f084c180518d80fe3a72855c03b2155462e007801300e10b0e752811485730b0c15c85e69f8f0fcc1bd408380760d447e340818102020c2a25095877e4252122c245014d06b610081ac815310140545155804e45528c4c02702720eb48aa518786a2135c1c75185818e3a728c1c02d019e01c28c0c32f0f0945fe305842f0bde18843cd871b08ad45f6198821b0cb1426e1ce80690e2a1ba41ed809c847f037c1578108812b08cc04a4237846e148411f44c3877e426a16bc4c305ad45ee09780e11ea6047a8bcc1ed034e06fa8bbc2130416132a8bac1a11d52042a746c0d91d1945ce01583a91e41424e1dd9092a2e301e4053516f858a444a8b6c6010bfe07328b5c451182545a60428ee2a2cf02d45ef51658b1a30e2888c4412221458e0a08c04a2c32fac09c8c3aa2bf13d45af515d8d2a02a28adc12d2297037408f41878bba17940c3818105e13d768a58f5d18a145662d5850ea2af04f409a8bf6a2ab3c8434d810aa2a731d41a38c62a15b04541684141828242b28a8cbf1055e31228a7c3f10139453625584af2281452e0fc81f31885307e5f8816b183d45260a49098a28f12ac2578380a28b02ec0618bc8a287005408a514187e60e0289fc2c121e544f603e80aea2773c8435f81a0a27301b489c5121895612b4890513980de0c0289bc4a1092e193289ac14702352bae57584f315d13d7e0908f5f08d14486890898789ea13f44c3513381d20462344c689034144c61dd87d2a25f12ac25682130a2a01b418050f3895612c4879512d9d121bb2895c015013944a60978120a24f1c643525125807600dc6055123995a186c63e4cb3997232cc30d8c80a24312ac256911f931e13cc4c4511d861a14b4239511b992a110465947d3895612bc1bf47d18fa21f4c03847cf8f9a1f3c038511987da0eec1be51178bba179425684b105d60bb419f81e8a22b31445fe82af18fd444e0a4811aa22312ac256896b12d213c44b3510f8f7e1be4184510d979a05c45fd510b98fe0d1c6375107895612bc1de837ea1fb30f463e834718d943ce10581cca1c73104640834718e503f607e828f05653c761e884709a2717fc32a4d118ada1972683c3b91a210b8601b82e11a0d1a0634084689a23081c78e4d0b86a60dfa684c7190e950ede0a283b708d50b8617081851a110b8601c8d0b05c20b6c68983431a21435e35d8699021106b60d681c8a1ab0a7430982ea862f0a8c1158316a03f134410684c89fcf15941bb84d09f8317b486a45a981a203641fc45a18b5216842a24e7782a6375621984729223053418041d1841607423cfc79f1221246e2af89138642407a3cfc91d0f3e244a48cc4730cea1f147c9479f83be1e7c48d45bb886624322dcc5bb0a6216e23cfc4330c1e1e7a48bc561084616c23c6c4a70f1924567598472921f3bd475d490d8c6e3acc75d490b9f4e3b5c77549099d6611b2483c56f094e13d47e047418e821eb23cfc79f121d23b627e861c8ddf18c473b46c18f5a393479846478aaa0bd40dd90d68c8b13c42b58eea89770a6c75282d4885b1bbc3ce41dfa1c610b42ff8601122a241c0ef8661123a2464303856d05ea13f430f890d0f45077e25d8909085a17fc48a890f03be3b74485836b0aa6180448390e3122610c41e68645097a1d7c3a790f28c8b06ec47644bb897610b43008907051618b42ff8915121e) (ReplayFast.packedGroup 6 0x376426981d8828734c402882d700ee0074041912b009e036c05880d3231237c2041c4411bda37d41df8fc680ef34c402882d719ba01dc04182311be604e411a80db009e00740a1915507461cca11ac04f01b60e741e1837122a908c606d801d078a421c6f682311ab604b408586970d3e04b41ca4231878a0b5c02780db0026003c0a28071016208c48aa839f076e37ba118c1371d49020e69890d719ba020c0a1c0bb01663624093c1891a19020e698805119ba01dc04183db05ae036c0279155073a042c34b869f003a466c1ce801d18c6319c1cf8def09c2432c1ca8d5a81070b5c06d804f22aa0e74085869b0d1a004c007801d18c6319c049807500e635ac68680ef01ee03d46ad85e7010637cc2708def074237c425f80cd1b1201c40a88de1068606446f5408381b6013c8aa839d0216007417b84e11bdd01de16b805101e237046988027009e036c00e8c6518c2318c63380831be604e42208443087a37b46fa83bf06fe0dec26083db07da37c405f83ad1e4219ec33f80970d363d4439882350462042404982ad00ea01dc6b580f701ea179c30290f9083e15bc20c408380a203c46e08d31078a020c6ad814508d5020e09680db0106042415382af09763782041c4df0d2d01460788dc11a62020c0818107024e124c66e816f1ad637d407780f701ea356c0a18051006e009c027801d18c6319c220919d1bda0fb41bf8df10966130405f83ad0bce3c8433d86a50d8e45e46ec84e3214a4272249c0150026033c04e82cb1be611046f682e387e637d2165c3c5216d049e00e8d8902d605c46b58cdd1bea03bc6ad805101ae37cc16f84911c2d04460698e9c81af11048ce83f31bd9020e0788dc11a62005404181111ab6035c6c4816b02e235ac66e8df5024e37cc0a782cb075a0ea46f88ded07da41e2165c12d006e009c027869c829f02c4061909107e237c2093c12d01b6049c1ca81510d42378434c82af0219049e096918b0922452a06bcd31010604446ad80f11b8237d4093918b01ae050e2498df281af035c6f880b1025a00dc013804f01b60eb4790869b021a0a9c15789111bc1049e69880f1010604446ad812719ba37d409680371b82009c02780db029e05346f98de1055e043434d86cb028607040de84b31bb20bdc6838dee8287013c0468f21075a125c6f84127802a469a088c01301de35ac0b5816f1b1233740a19182810701a41ce83b907860f141df8def1be237cc6f6813900a2356c0778083234635aa028c3c51be604e41dc8def073a036c17180508107009c027801501de35ac0b78cdd0302027468683db010503c66988027009e005400980f11ab603bc6b582cb024e36240a190d7212a04440b78cdd1bea460c0678181013a0fc485f83b91a1a0f6c6f88ded1bde020e05c8082a12b007484a8ded08821c1e8c88df2822334c40788d5b21ae0b5c0938d8902860b2c02780db002a004c007811122aa37b405880711b7e0f0c6f78df10e0e02fc1ed919ea1af04e409b8df31d4b0b7c6f042d7803a00ec01c8def1d4a3762093c01d22de03c46ad8013001e438416b8df10786049c03842d781e2356c0778d6b1a62435c6f9814505ad435e061816b026a036c86b50e19a6203c46ad80ef1ad605ac09a80db00d20194058846b1be6435e2209174a173110484dcdf3091e37d2165c01d073a0b2c399c3931bdd12fe0a780d7231503c607884bf1bdd1a7633784df8d3e0e5225fc01d07190e5606d811e871b0ee41c94371817e37c21b7c12d01b6006c1a8844105ee0ffc15381cd09660dc4171871485ef036c34b82e38d3e428a078c0f105970e7c0888dec81e334c40788df3057311ec6fa429b87e237d2088c01d212903c600d801d22de42943508699025a13941ff84b3054e0732028c12d006e013c00a83c3077e37c46f690bd21363372027c01b03d601440788d5b057237840fb81ff1b8237dc02783b9078a0efc6f78df31bda0444698869d054e073425984e4822303c46ad82b91bc207fc6fb804f077237bc1e28df308a20efc6f68351078637c40fb8dc103e237646318c6705960b8c6f5838d1a1a06248d2404f857237840ff8df703ee37040f88dd901e2356c028804f009607ac06d801b003a318c633829b01d203b41658d6b0ba6138c15082410a2a0e5425984c51bde37b41a8811f0d421a94375869506de45c41ed8d0d208a33741f181c91be20444066918a85370ae46f081ff1bee07dc6e081f11bb207ac00d801d1a6242546f6829b039a12cc25f82f72172137c3998516a1730ae46f081ff1bee03c46ad8051003a37cc272909d898e37ba272c44106a24294893837085ef007415c8de103ee37040ff8df7212a37b469881f11bb203c46ad84e51bde42746f982f70d39427615c8de103ee37040ff8df703e2376400d81eb0536138c84e8d3101e2356c0258c6318ce11ac0a78d8921ae179c07b90b8a1af03c46ad804b01ea42e66b5816b22f542de0a7918285370ae46f081f71b8207c46ec81eb05361e5a399d0b71be90a8600d81e90542438226fc4df03d2160428b469d88a2014402783ff08821a7439984689d6b005474e4d099a1211a216ed0d703410ae600e82b91b8207b40fc8dd91bee0b74752c4e5098d12ee0a8918e85bb0ae46e081f91bee0b7c6f78df301b603c46ad804f08a2048435086eb0d32)) (q (ReplayFast.packedGroup 6 0x65e2ab83cd07c90546684836c829f0f2c1f2414584e63e9c098ced70b29049e1368590824b098429e8258824315c41254111894e15ac780410b8ac6344a07bce490c0203d629b8654819b184422f890680a317ac7ef404f9d3a0fda009ce4d1f2500261c584f30e89001e0048def000e01bc0a24009800e01ac0378009074603d2004c0f7019a356c0738d3101de35ac0038015001237641038df7009e05ac0b78d8919ba04440098df0809f03346ad80e71a62009c027803b01ee001c0048dd9040237041028de101de35ac11f869b00a23c82004c0091a1a03340ca8d5a801303346ad8009019a356c0778d6b00f200ec07b80e71a62009c027867f0d2609140cb8dea81ef03346ad80e71a62001c035806f027203d2066c00700de01ac06680f588d637ca075c0f721410336066800700de0074228873281af01cc07a40cd81d6033406b8d8881eb02cc04940eb9be203ac0968d31026237840668d8901ea036c09240f5800e084c6fb820b1b8208146ec806f003a1a9c36680f51bda12d48bc82a7226903d689a837b06fe0b14078c565099503ae01b800700ce013c06d8015003a03c469880eb01da053c090869f217a3a7466e40f1804e00dc003804f003a03c436580f502863c846f683af1bee081c10682131bb237046f081a7055e06fc25982c081eb02fc66e800700ce3ad2078c6a501b60482066c037009e036c00e812f019a35ac07b80f501d234c401380f11be2030c0a78fa481e303346b580e91a6204bc06d801501e244a43508699021642e411840cd81b644a435386d7019a34340a88126846308c46f64151800e019c0278015015e09048ca8deb06863784102820b1bb237040a5c1a703a9049e01b812f01b644a435281271ea5050e01583a71e41049e0038067009e005400e816b02da34c466e8df501d603b40a8809d1bda0fc40158df10186049a066c0db22521a940978037000e019c0278015003a02d4066816b02da34c466e8df501d603b40a8809d1bda0fc40158df1024f053c79040cd816a036c7a94007828637c484d814b003a1ccc0938d89019a343405a800701ce356c0978037009e036c85186a522e608d46f6414b824e36240668d0d016a050c6f8800701ce356c0978037009e036c1da83c1077637bc6f98ded214645cc35240cd828637c4066814b19ba0a6c822414b800e039c6ad81271b1204bc0748d6b017605b40d082351bda00ac00380e71ab6049c6c4812f006e013c35e86bf0cfe45cc1ce8df30296462a11ac1431be208c600e90931be9050e0938d89000e039c6ad80ed01d6013c06d8015003a053c0798cdd028600ac6f68231018e0542118c007024e362406180e71ab604bc0748d6b01b634341188def20d20732118c143005637b400e83b306f6050c0158ded01b6013c00380e71ab6049c6c4801d01d603b40a780f305c633720a1c01d000e03ac076814f024e362406180e71ab604bc0a141cd80f202a20a7c39d075e0e846fb814f1bdd03ce01280c3025e03ca0a7cc6318ce0e9c6f6908709c2179a093cdf5093237e206bc4971be903263448092800f04a40034051832a3434004c0b5030a3622003c0091bee0ae46f983b100a234c402780db003a356c01b814f000e37b42209155211e11446f78393076a049c6f84007829e356c0048df7057237cc0288d3101b607340648d89211e0ec406b81cd006e001c11840d7839a00dc013804f01b60eec6f880c31f49001e6fa83b1004e013c00e919d01ae0f6c1f68cdd1be202ec85e90ab0e3e1a2c3988093083e001c27a8390846337d41d881cd006e013c06d801d1bde0ecc1a980d707da337411a8df0839b00742288def07660e4a064c015019246aa0a8c2e51be903260e68def0766053c6ad8037001237dc15c8df3076201446988027009e036c00e861b1bc205348c580b1019219ec8aa8d0d1ea205420e6c14f1ab600dc0048df7057237cc1d880511a62013c06d8015003a073485286a10d3e1a640858df505ca337485e8df107760fb48ce41cd8762009c02780db003a01a405880cf019242ac8aa8cdd1a1a1a2c0a8d19d00e60f6c049414f9ab600dc0048df7057237cc1d880511a62009c02780db039a37bc228814f1b1208c46f6815101623e92118c2b91be600246fb83b11a620dbc6e084b509c905460048df7057237cc1188df102a23d2a118c0091bee0ae46f98051046234c211ad08b217908c601b83b1009e00546fa82e519ba1df485e414f9bee37cc1d8801502e203c40a78cdd1bea0f1c03482e4839b356c00a814500d20ed41d98df11bda46840e681278186049c6c441cd857237cc6988441006e00246fb83b100a2009c027801b1e4219ec34d86eb07fe0dcc15384b3096a07346e041278172049a0a7c027009e00740b581711ad633746fa814f01ae1a020a8c14d0c3637820a2c01d0725050e02780db01e700dc86340f182e233746fa808381a6453a03bc16b0341004e0778d6b004e013c00981811a1a02e4855869320d50146698813502721c1c6c44013880a065468640099a62004c03b8009026a04e46c482cb1be5002602880f11b8234c40048df3078a11ac0a281511ab6378415780db01e60422004c07700a234c402780db003a020c08586970d361b3c38c814307b60b8c6f683a90dd20dcc1b68def096600241dc8d070a2a) (ReplayFast.packedGroup 6 0x79c8644d938686363a6a8c5111bc611aa422c211050d210654889971712041c22f8d508e0709cc1338a4e8b2f0a7482d832d091a1214244870305e6417c8898841062a063c0b2918d0b2e1bbc79690690c1209547ad46ef8c2640ba2cbd05b1dde182c22f86210f461e7436f87631dea165c5488a01174a318452745979dde182c13f863104aa12b430986ef06ba15141fd85690b2e13f45c98d27161921068268f0d1dde08b482e860b08be02bc310819b0f36047438d84548e070a7482d832d0606364c120904d066e063c899870305d6435417386050a1e074c0ee8f5b04aa3ccc14382f505f20bec1a180b1108221146d8867e9eb72a445008ba5175613cc3234f33a0322a3c4ff8ba109fa191a6c9c27f1dde117c6c6cd9306820d0c6c64eef97122e0454089eb147213f47b74ebd87c605c44a84e7589ea2e82043c08700fe0fea6f1c0691e65364e6f183451b2510e633184390b0b11fc085450b886211ca271d0730c3910e62b185ff065a18c432183210b0a089c14e8f0d1e0e054c0b28167015a181408c81c308720956834905b09ea3e9412a8a8112f644e47d981071aa910e65a28b9d07a23d6a12acfa515023f944f541c38ac617fc7ca82551f9606b473a81c31f8109562b185ff1d7a095414d801f0362407c1bd81c320ed078e06c8286815b12ac2c185451f1a10e4143805d00ae02b413184e303c63bba21cc50b0412132a1aec35d08713e3625585830a8a3e3412d81ad09c6078c26885e700663bb2813d0271521165e7758597138a41e620789d28b0b0c8432185630bfe0cb43188ead1e1a054c78386050c261612834cbab132627fc547810704e634ca2c2c4ab0b0a15141e48f5ba0b641e4834905d1f4a2a444cb8b45173a3d6c7bc506995022dec834897aa0f32e644c98a8f20d310c47ad84729e0f3c340b2829d064217fc25586310dde41a400f84389d5b12ac2a1822b062a08b47a9904b1d5a18143098f068b2f3bac2cb907584da26927f2c27305ea37927d2c56b09ea117c066861d1f4a274a783cf071ea60d84019904b20b612342448fe506ee41d408e82e70336417c0575075a0f241fc58b8b9d20ea2e2283fc4f520fe2dec4f5897b15fa2cc421890878a9e02442078744a0ff117c82e84550e8e187283ccb99170e2c4c83ac45f0dd53f9683a83fb097e3a740cd805702520082756c22d0c621bbc1ab8fe508723ab482f8e9d091242ea83bc28701b242ca271c1ad09c6132a75ec5ff0ac6412c7318e751d7941d61bd901fa03e145c26450698ac617fc7a984ab0bce03ac1ab8438a0973d4c03783bf20953c1e78381e8a097072426550198c1215ac27a84db1f7e187a807c54f04753fd61fb83fb00663bca7d8cfb108e53f5678384cb1cc213427e5c4cb09a20efc731470787161c1a7e3d0e50c393f061318fb581960a1a066c5ef01993e968728eea9eb7041c2fe87530eb21ce437886b7089605cc1b08343205a1342739c1c51ce53d4e268901f03913d2e2208e008a5f0f3429787731e761d543d04f359dbe10cc7e587be9e3733b46ba8ed780fe027a75aceeb1e021dfa165c47705953ac627e85491ec61b7c3b1851b04760f8c2cc4e7d853239f2752c601062e0a6418c8e7d9d4a03a473e907705a13a9614c90dd039601ac10590ac9d43084c746c3b90a3134862bf85b51a423da2742c1e70c26429c17484ef05e6187a72cc4ef0b2137c61138e4898cf09b46334def89fa049a112c22503c206c26f4c2650b7137662a885f3097135ae2aa8d129ab705b41a64d1384ce3c6c79241278ae2049a686c1e50361342e1e68ff51efd108621284209a13436c6884d07a2723366109851898cf15b42a48d1109fa4342632c1bb0f0e44b41f64c6184ce244610b8f8a920f160c85381e709de3cd21e0c7ad0a4e0f021c6cdad071a429a187c6290af6087c19a87730dfa1d5418787ab8b9e11ca3ccd0fb0b211e5e0488cd88f1b3f5c7664427884e3d6a3c3c28b21cd1df627e915e8ec307b483a44438c52110a0a8c3a902a1191e2fd8646872f010c1cb4745879a1eaa130c3b104c105162a58144824f152c093473381c23d4a150cf0505411c66303805081e70384079470788be45fa03bc12f00ed148e291907e8dd710c475846e98ae21e62365c2010f2d073605c81cc812b02f404a40a9817202a2353c3ab230d1a7625590188d1b04cc851468983e6430a254c6091f6906ae25481aa8d0712a4341452181a20bda07bc32101ed130e10684c2837b07b40de451b8a923f02286c5750f1913962ae90f489c308240e544df8c1a1e1a128c20304a113061078760897f01f48c24147828e4262170c03505c10ece1d98d0a818f031c89e44bb87663f52249c0311d41110e2538e591e1110f613683c687ff1bfc33a847287db17c46f443c7865e3d9c8c043c19d120c1a1dbc50d1f790eb6169814105d90e7e8258ecc873b0cc40ae870106150e5686d865686e73a1c76643718a36148483e436f866615ec10f86590f5a3b343df86f9060e170c31c4353841e3a1217bc209050d0b8e1e185ad0422146216bc3ad018a19ba069c0d301410b2e2b38654858b00dc099867e8573072480781ca853701bc034827d0b020a1a130c1ff04b304fc33f424b81a24632122c0d307e2424211fc2111d1908d62b0854484630a2c8c0912d0565)))) (q (q (ReplayFast.packedGroup 6 0x11fc6be50339a62241c6604eaf9cde40cc0bb4d7d9bea241c675475d8ade13f42a4836b081e146c3ae858e9a8738548898d429ab309cc10d854f0b0e10c40ae9073068641d4045808d20fe08e40d98d59061a1bf437f87630cea3aba6acc28905260b4c07d814120ee05cc6ac8d630d62047c25087390d4a35f40a1844aa0ff1b64371874f0f163abe23983c90a4a3abc1fd5077a132051c2888d8ea0eb08ec0ba86b50dc141ce0ae843104e6086c7f786fd0df61bfc74486df0e7219d4384900f08e60d3404583c902e20ff41b0844aa03709cc10d83490e1e1c2c36f86f9201e0c2c0b78d329ae305ac6b8500788e614a43c84fcb928226e454e809119ca241c6f24f8982de112a7b7c1d305e60ba27b3c21f04da3d9c1834f2788be111a752c5ef22013a4e1de837a9ce710c480c4e678ae2167a6f0c3d108e90f7e1ef85948b4f42d42d384ca8e6f182c80345a7877e0dea2cfc36b1a51109e2e68772815b02b43308427067a167c1958e668b3f02b433088eb11ce109c19e8b9f08621604113863105320c7c501815302ce0594771859f04ca169c2d5824b0a8a0f2423987530eb61cdc7798de11be70bcc0f08f6d03160b9a6f0cdeb0bde37843104deb8c1234de8538bac8e6f2e7c4cc8153086211cc3ac86b70eaa1b7c39388e511d22c6423c8e930122156c10e821902ea05dc1f383e9046e33fc0cf819d01fe0ebc1b181f91ca1167e4758227067a0a6418f816711ce05947718b9f02a610c42c0863104be096c5a384bf07a211cc3ac86b70b3e151480d899914062c6423c8deb012205d41a28cee8b3f2e7c21884730eaa1c9c50185470ac215742cf8b191bd62e9c1198f268b3f15842ae8f6f1631109e056866114a2109c54982f51406099c4cc832b020e39748998d311a6e09f47954427815a198452882991332109c501859f0b4e16ac2d7873716320cec18f822d1f2a11fc85d4737842e099c048855b08721b84394833b063e08ac5cf8e732069167e05686611406099c2f7859f0846158419d831f0a7a150c5cf85b5086213bc5c5860b08be18743ce8737088a0d8423f83f48b3f0cec18f822d1bd510e6048855b0475109e05686611332109c52888eb11ce18c40a9843904ca169c2cf85af1406092c10b8df3062a3a4c58c816702ca2e7c77184310a8a0f2423987530e7211fc2f783f706c237842224e9382a602442ad823b0db21d3c7378b9e9be702b43308a51084e10e413e90990532337419d831684fb01ac032827c887311fc21c4de188be2e2a21cc0ad0cc237845018267087237941a1848d1b1d37ae5018df31331378605686611406099c6f08fcb068637aa739c36106d63a4c5d34cdd859a0b4410491a8884f0a64056866114a20cec213831f063214dc2a1822d057e0aec66e85ab0b5e3e542658ba7173e11fc1fd8b8b1f722c6266ec29906320af405686611406099c23f86611332123412a4427815a1984501899914a223ac473863102a6452421385a70b3e16ac125820f04fa03540b381651f122e7c771843119ba0c5415f82bb0a8a132c1e48ba708e612942aa87551ca62d1a66ec47f0b37350c67581711b35109e8a48153015a1984501899904ce0bcc14c85ef11d6239c3188cdd062a0afc15d816702ca2e7c21882ff05fa109c2cd8df3963211e4752459b91d6239c7718b4707a211cc3a9875b1be615fc2cd8bad1ce612a45d34df38ac223ac47385450b6a3bcc2778d0d0c3e18245d64cdd815a19844cc8d311f9605c46fa8cdd092211e46f983f3088237b26c4ccdd1b1205c469850698ab61dca825c20f04f940be0c782eaa0330f442394f198ade3c627f2c4f50b213f2e6c484991be93f063018e7297472e8c2798ba89f6b1bb45d684a70d093dbe5d38d078bf20dac6838e6f886234e26e4c54921b135260348cd89a730f342394d298a9213f428d875d0b21341e87884bc815b02b4331490781a2028221cc3111bf90816298853b07e9074619c8906815b02b410281d108723c1c13f435586aa0e0221cc47f03a237d478381c281eb03d418e41d18c860c840e885111e56046c21c83111a0e34a44c6892f1cde06ec7628dc89a53144408d81671f2a05fc6a34439a09a09fa0e8cf6f062244cc68384391522265c5d2810703760bd469481d11a71341e4fd8a011366241427e810705ea35246838d389f4b15c42c84f6f867641340e18dfc815b08140568585175e3dbc13f8fa513320cf46f891331526041c6a04fa584fe089c19e831a9ce715942648e7309953e360e280209edf280c1398deb867637aa783c3391ccd3bbe7a9904b06f537c619e8df0815b02b419086629d5b014c39084189d4b027c0488ce09cdf0bd4497484185ea2982381c97b0b2f182c22f862084ab363c699816b1ad9070e3819075140102b619586310bfe158c3218597044e0cf414e904d015a059c89981c304a9165e32185630bfe09fc19d8ead1e0e3c34309913304a910e61398dfc840b165c21c8663065a399c102474789fa39d2102c32d1cde0a7418c8ea5040a44cc13f825588fe121483488410c120952102c32d0c2614f482d818f05d60bc41799139040a146427383851dde4174305845f0c421d1c2294f5b8926096c13182091f69165e2cb86629e6705041694de38a9213c4322875d2049165e21c83210c86190431f85969b63) (q (ReplayFast.packedGroup 6 0x19dc6ad830a8c4b0284824809f00ca005403f811504a906de277861b036e132c7048019003a0b1c24f816904a90d5e10d854f18d618b44a8891d0ae20d5c75a83cb12c10d5e27784f5036e13244c9835720e90da62c3827f18d618b44e289a5120a153410f85710a5e27d20dbc4ef0c3613247498e08836b359c300862f0b0e18943a38e371dda086c0da898d161a10e436c874f1d121e845c941b58e8e0a5c2c385ef1cce06d40db8ea1036600a4288890705a6332408a90992126050417d801d01b61c141c0850f1c76360c6af836b06d20d9c03a803712a2199c046867a9c6f0bf415e8e1d0a1e38346aa84c1050e33fc03480d901aa0e0c7208dbb1d7a38ea382c61303ce0bb2312cd670c0218b431785870bde09fc3128eed18d6153c10d8705065e15c471b8ea1161a14bc5c94ea1852e161c27e8e671a9206cc1694e3785e60af480d47058a9e286452380910e09359e14b86010b0e042c71b82cf1ace1d1c6fa82091c5a0a1c03485189ccf13f48474e378216161c6b387471c6738742878e2c9c3b429c7508dac9af3191487284a89acf161c13f8df490271d3c744911c8e8f13bc85387468c4b254448e8e67131909d62c386630c02050c31780ad04ca09cc13a826d03863dcc70e84770ace0b2c6b388130c4a0d041a38d79120a0a5c2f789f50862057471984c3067e38da719c2d3212a03ec39f86b702e535e648290b513a60b1c4fa83d10862057423987530eb21d6c35b8f3b1af1189648282971c4218941b084c505a603ec4fa85ef0862057422587350e7a3a243d28e330c3d189648290b513a60b1c4fa83d10c4a10c40ae8fb09027161c331860108ee09cc0e18f7304ea0a5c31789fb1ad20bec1a3880f8a921294482880f102618b44e989f50ade0f44218815d08e61d543ac8f630ec61dcc35b851b0b1e0884111817502e60d9c1b490bd01fe19926b4cf730b0e388463e850f0c2636b42f3835b0719359e4828811102a0994153858705e60bf417f82bb084241e484d8379096612ac265851713ea134c30981e702ba03ac6b38d690382423483340eb810e03aa84dc36113f60ecc28d8dad1ec627fc3d184a8a0f30fd41fb85430a7612fc12e82d904bd387613981430b0e070c7b98265052e198c30085ef138a3874321890513ea057473787530eb21d6c35b8f3b1c66187c179834705a203ec0b94f7389de13d485389fe9c6717243048309061a27fc19682151b61387613981430b0e198c300862f1ee61904776837504e624144e2854d052e17bc4fa8431079a057473787550ea61d6439387390eb61adc79d9095058e35e41b0907907c935e62f784c909de18941a08347061205cc2e4861d088235e4719817d1b4918962f78e1d0c4a110469e5095a16a0b4c1b080fb08953bb677689c49ee727140858eed93f61d744e94d6582ba39ba271c5ef09960b4c27780fb09c526e63058d64828702b47b98143064508fe26884c90a4208fc1fb485b865a0d2242cc5c905650b7e0618732828702b40a18acc838b12241fd4143815a161c3318f730c7e190432181c5137209cc2a785ef0862050c16f8eed10b603ec16390b509960d84277844b0e761d8c42c485b8116250414b885b10ae161c16981c71f9609fc288828701aa10841fb84c3214e2b4427a8d551fcf05c46dd4fcb811634cc0b88d8f09420fdc0d281a306f201c2776c2971372153c2f78eed216a132c169836109de03ec225873b0dbe1d8c3b3900e9ddb26e42a785ef036608dc36e86e30e721e2c77684c906c2111422f8ac29ddb13bc42ccfcb0b21177e2f784c91c1a0d8488142df85763f9c85a84cb06f23ecc56182df071a117c13f8e0885c7026413f84c10ef6089466183fb19a63bb47c1409999c2460c04c825501d703ac0b441438b0e198c4a082970c86190431f89b904e618bc56784fd211e06cc0db85df05a605046a4827f0a22426408a801d002a036c7ca9093011a332417d814305c60b041fb414389fa21646c18d5f214e05b4568811f1b7615ac35284a11a52050c7204cc998fa33247105093979a33fc664ccc9058535266368e0d0a1e184c161806d00d61462422cce51bca388406888448bbf26e4139858705fa0af42ef8d331aaa3524143508f8a9e12e43b4871d0dc61e0c11c87678a4e16422efc941052e26e4139854f10b6215c17982fd05fe10843b381710bbe3f2e2b78aac8ecf0bcc139854f0b0e3f2c3b3816b069e177c387852721171b7c11d4fcb810e05a40778fcb04fe1304143833f0dde33fc03485129f9731b470680eb1993184c28747679ada130466441c58c5e071456647058b3e14943b341c5928226e454e8091052e09cc2a788590b0e0f343b38acf06ea3f2c17c81c5066e0b1c2d38019003a027c08a851119c10cde6998907198507161e6809104e6153c07d810305a606cc0e281c7046e1b6437086df0dc61d3c394870f0f1639bc1f483e702d60d8420b8143069a0ae438284ef1f4a0cda1bac2bb0b4e42d4265837506ae3ecc83ac6130d391d9e1b587670a35138e2718448a06713f430e87a31ec61d8c28d859906c2102c1fa4f73815a26e413985870cc617bc83a8a5705ea372456785ff05962a744a08107012240cc08d81190a22001a6e4c54f037613f46e484b90b923dca83ac0ad137209cc2c386630c020b2c54e89410122) (ReplayFast.packedGroup 6 0x3d4a271c1b7150113163b18eeb0ade29ba25dc5ef1371113619f8847108617bc2e985db044a0bac54081290c16117c779903287db086c11c8f7d07d910967e38eea884306b430984bb09d5038e04c85870cc602b421084250646042c3a380e2884b08fc04c80ad14c224bc4d98323012235f2210c23f0132050c2c386630bde02b421082f5051610f450c81df020e0acc376874f1aca2902210ca0714c215c42cf8415951a0c8c085423f8132050c2c38663015a09cc136823f13663dcc1bcc3230216038a1abd0a717310cde27784f5214e2a3a177cef50df20b8e23982c38a5a0c2a13ac15d1dea1be4357847302ea14b41a2830a847f17bc50381df05ea0a2c0e0c10705661bd43d38a39036f17bc2cb41b5885e4012088c74f1a4d03fe145903e81d70dac28d40e385ea38cc70a409988fe050c13a85870cc61804316862f015a03fc2b382cb013206d4071854f04360d5c0db81c10a2203ac01881b3038e148411c82870db2015c212823f07f613141e490a702222e64218815d20fd03ae85a837901d507060db821b095617bc6f2841505f2383422684b304820a5c15390b505a6370c0a087051cc207746ed9179034e42bc36241b789560a5c17e82ff05760af485a84cb00660de473086131b5a1a740218dbf08420b8c045835907f5038e0a1827501fe02640da85870cc6159c30082cb0c5e02b440a88111ee624140db80e30a2208fc1bc80eb058e071c29084c3050e07046aa40eb89560a5c26582d31cc6184c16140e3815a161c331862f0286180413a80ff0ace0b2c04c81b5036e24147b984ab052e383407182c7098634cc70089f5088205747048d6d09360f140758613203d038e6f282fb05f212cc07141b7920a204440a84ab052e0bf417f82bb057a108485a84cb13ea0de47918e6102ba184c34e80eb05c635b468c81710ef6358a0dac5870cc6159c30082cb0c5a18bc2f78747036a086c19b81b70a22166417785210412072c143801f00d2109427142ef8a220a5c16981411992045438282fb002a036c2878f951ba6357c849808d023e35443528e4508ca0bba2ccc54f0e8e0a5c4c684a51cce06cc1698141022a1c1400a89931f2a15ac75a8d290792437a19bc7470b0e0bf415e8e1d066e143c7068d5509820a1c0e0ccff01aa3f9a0dac7470b0e198c2b38601052e18bc40a8811036a35a417c82fb036e14440e082d30a4208240e582870842007c03484e386fe0fda0e0c9fb120a1d1c2c38141022a426438280150a1e3e546c18cff02da203a0dbc2971a923834169850f041a3a346d641b5902220542c382f305fa0bfc84d842120f213041fb40998b0e198c30080ff0596159c1ed814304ea0a9c31785ef015a09fc63681b70a9e086c0e084b3082a38340da8099089b06cc16384c3047234cc70086dd08821d6c704861d0936127c30280eb04a9026613a8587028609fc05685ef01fe06dc0e086630c02159c165854f082a02646f282fb05f20a9c1ed84b3036a0a5c85a82d306c203ec0a08d5d006e35642f78a410ae23bac3c18739089a117c5bd4099854e0f6c2c386630ace180416584b3036a3834636862f05e60bf417f82bb057a166485a882d10560de47308f231f96184c04c4415843613bc26581b3057608e46f286dd0db2186c39c8e891c12177c24f85cf1b1e0d0c18341c1836e161c0a1827504fe198c30080ff0ace18bc2f781c11a92383469984150206138c6f28ea105f2231c6ac8b9289c7336481483bf1e96382220ac98d123a3a841798598838306dc2c381430cc603fc2b385ef09fa2634523832f20e62e4a0dbc2750b0e050c13f8c6b0cc6180407f82cb0ace0a5c31685ef134a2414197821f0ae210544fd84e31c1a166417982f905f6038c16384c31a6627d4700843f02ba37844e940e3854e370c16981c102821b146ae869f023e048c071860b08be06da2ccc32f1ece0d242e490710e19138e4d2821f065e17bc27784cb09920aec1b08de513ea186c218815d088a0c2c7448734882b152427e85910f021ddc4e983d113e90da60f382e886af086c2a78357082a138c0d982390dc61e2c1b48eea89c70a5c2c390b509960b4c1bc81410e0a145c0ee833f05cd105627784f5214e264a1abc2f30576132c277835706d315bc4b043578bde3bac3c1875b0e050cde4c6858705e638746bc8992836f42d41b084e2836b086c2a7891d065e15c43748eeb0f021dfc36d86e5047608e409080d7212e45e207fc14304ea0a5c2c386630c0218bc2f780ad1ace19040da8375036e0d5c2a7821b0c4a0da407f8415066e3baa20ac7830f021ce436d8239036642542188b06866f15bc57140ff8436153c14b85870bde024421c88450dba1b6437086e305f20bec3ad8e890e521e2c77585990a4a15ac20b841507d20d840158363216a06cc163833701fe110430e85c90c0a0c341838159065a0ba40e981e70d06236472843698a9e0a5c2f787a11dd615ac1b489928f431e0c3c087390db608e40d9909508622612312c21b0a9e13bc27a84cb214e06cc4c98b1304721b643a78d6517310d5e2c38375138a3dcc482854d0c4a0d5c2c84625852e15ac4ff83698c26079c19f82e886af1e0477a8d6513e906de2c386630c5e1804320837504fe37941b4854f04360d5c0db862519c2024450c832f0ae216443c0878b0df2))) (q (q (ReplayFast.packedGroup 6 0x48c58347058ab225442fa86390f7219dc3da86df0246054c385904d1431048e2fa81230c7105d600385f50c721edc35a87ad0e9e1ecc3ad87b50dbe18cc23c8729159a26144fa80910ef6290482681530e0a05d41a181b716f51dee10b826708711d1e0488c8b19d6020404f470d8f5a1d3c73784310f661ce43da87270e191ca67f98006811f085c047470d9f1240d2385c2171a251c160a98ed71cde26144fa809119d60c4467746e9800e18cc3314427884e0c32372c52b0b9a0c1a343c6650d0d0c6e18f831b05320caa370c2dd1bc91b567bc8aac8d9705bc66946c586d6053a35fc10710851abe277836109911a7e0a98f0c8c7b155c2be863c883715f43b9408f8bea18e43dc86770f661ce43da86df1e4a099c1a4823b05f20bec064808f0835038e835813b01c51a7636a86be8c4b057473945998c3a10ec28d4597843609cc7f78d5b201d1486744874f0862057417144c382d6111a24dc4bb092313bc853446783aa1b5435244658ad63f9220dc1a101be1afc223917308950f1e17a81b6866f27c41338a3c85df0dac22542dd9b2637f2166c54b219909c62b584f50c12136a064c075017605b4064426f86820d1c6d040df81be04d416e42259d5206820e0c0270056112a0a6c4f50c12187a0a1c5650999048e3d6874f202d038e1d78ffc81ab0d0c0b940ad9dea39ba055c6d70cd9026e14f822481333e7425e40078132001c33080ad01c609bc19681230156265c04d8143029a0a5c23b8601173a05740e082f306862e2422f82711aa236046da824b20ee128406a90b321760b4c14381c71eb509c6704849f1b1d070604c80070cc2265c05681c101c509be04c80ad01c6001c330899704de2802091c099015a038c05580070cc2265c04d8143029a0a5c23b8a010c02159c527827f065e0b3417982fb066e2e74277843102ba09c41778dfd1ada3fbc0cf879d031a064437f84bb1aba343c33a812308e61a941ea83d122b90cde04c80ad01c602ac003866108ee265c04d8143029a293c166832f04fe280446e88e107b62e7417d82f90bde10c40ae82ef1c1a3fbc385861b0df61bfc1a68e090e7219d40cf849b088a11cc70283ab07a2106a166c32f132e0d243858b9d0df209d60ae8604813717bc17a828b020e0acc37a87a70135053604c80070cc2265c05680e3029a0d040e0cb9d086205745c481b71e7e1e720a6c099015a038c05580070cc211dc2b38601059607044cb8a01052e05341798347173a09c6218815d1fde1bfc33a86b508e605cc0ba83c901f6022c1fe84c305a507064cb8a0103820d04137cb9d086205747f786ff0cea11cc1e88b448383070c4cb8a01214e2eac46f88e3029a0d145ce843103822e9419b84a91c421e7415d82750466374a0e0c4cb1f7a071c15d8d950346464a0a6c997173a10c40ae82ef0f3a026e0db8b88810f05ac1a54007815a0264071862d0bde198c043814305ea0a2c04d83c714a226640038b9f020e16ac21882b31bd6429c7da409b8132021c0a180ab0cc6108c05680e3059a124424c809b173d021e23f80868137266447288e907b6166404d834514060ca4138826f1b32365c23284671e8d026e290821b0b2d021e0558663084602b404c80e3029a16ac194862504f60a5c4cc856111d6239c5cf815d1c5a32246458d730382026c0438169174e006c07485df0b361dec66e46259332294413e832f173e05747128d7302fa092c84c859a86eb1494239414d829a02b41ba4605865e087c18545df8c060eda0a6c0ab0cc6158421188eb015a026407182651406099c52885810b6a0ca42ef83450682366c70a814d034a0bf479190788bbf2664501821b0b2e2e7a2cfc555096d14862b0826514a216042da84ef02ba10c447288e90a4210c40ae82ef0f3a17bc184830b0b9214b430f861d08e60be417d834708ca1d6413b86b7017a05d22ccc21f065e165e218815d061614867ec86fe89c70bd407f44c5843610e40488fef068a05d2003c3271332001c08381191a6102ae23f80aa845319ac35240ab815a026407180ab098a198458b8a010436265c21c82290db1131658c80ab015a02640718999173e35943aa86df1406086c21c444d865e087c1f64375865237d2055c0ad0132038c2f780ab02860bd414583750cc22c5c4cb8107056608a43764375815a02640558143059b0bd41938999020e350a12ec4a70aea1dca055c0ad0132038c055862f0cc218044cb8b17038628042ad829704ba2e942b1810b06ea2e74048821b02ba3594757875501f61b7c82382d284bb17bc1b58337096e1d7c114c74f1aca2e72055c265015a198c58c8999052e1134528858114060ca40488c8b191233ac04d84bf013e019400a82290156045412e82d90d960b32226c0ad0132038c4cc8b19065e087c5cf83ed82ba35941bcced306150cde27784f3214e2eaa11fc5751e01070627784f31a6d050e54986611521038e56b866115a9026623f8143047e02b42c386630132038c0e0833707da0de220ac98d02ba2e4a1f6c5670e8e17fc1f64337866e159c2f7832313660b2c085854f098a2a343d18e6709c606cc179844c8383050c2c386630bde105417a828b087a07040ef4415813208fc2c38663015a281c2b884150a9213f42c887830eb612ec54043ed89de3dcc265854f03660fb2275c01f06ee) (ReplayFast.packedGroup 6 0x21147194e518bda154c25c4e499e761f1c37f867508660dd47664e4589ea1432720c15d1a7138ee0ae90069c6f15e45354e338af23b32716c57b0af2288a711c57f122d0dde2b28ef306ee0082710c38508ad387607584fd09762bf270cd01102450dde1bb83f48d5f17bc35742ff8aba180c17f4e1586e21e32704cec91efd35ce2bf8d729c0b15fc6ad41238bde048a6fec54b0c6d02b605687be9be712947ff8f7e9bd71e6c0db4d738aba35ca6f4c21f0d85376e1908e490a6e244a6e9c62d04360f2c8344dc98bde3eaa3d7c6070f5d36fe3bc8db59d0e3b7a6d0c56d1dbd247631586570f8224743df44278436153c2134d9b9cda34426ccc4ad0a1e32e2357c42f0d5d1d960dd90250eca0ad26cbc28b043606ec186912d05690fae048836b0aaa3d8c39386df1d460fac21c84ef081637a26c1c60b1b05364e19a857b043e41f26c1c5ef085e117c3428f488b3313f42a486070bde1f0c3e085991ec61d6c154c4b90552187a6c0c75308d935f62238ea708d9166627e84a50c0e18a42f787c30f823d8c3ad85990f2135e605182629ae714242d946c38afa0f2c780441b87a2106a294c431020e17bc145815d0d8611cc29685291d160c32264c55d099135a67268e892211359e1958f0689bf13cc26f423f894e08fa6b0c21b0ab235826afc7b7200135767c786388d870a2c2f787530eb219d439c86f11e76111c159830d0c3214ac3614d5b8c16117c21787430eb6114c7ed84ba9ab30a2c7ff90089aa31ecc7bf429f853e42226a4c0d3120e16da6a1ced71a0134ee8be86d89a53156c1988d289a6f0bd430387929a53086c66e4d139b1a386217fc30505fd343e72686d89a1b181c66c4cef806200bc16a4cdd8af20f2c8404cd98666410a664cfa90cb5322e04f8ed7045a3c32635ced7209927de30389b99de2349a386c36b0e1924763c88ef52019174631485d0921f387c1398f2d1c151c2e31686f90e1523a63ad8e8491cb1f047c948e3867e3a12470c56d0a961e3246ecd2d0c8634aa43dc6431a65216619886070c520bd414585231d4a1bee37d88588ba3148c2e887911e7621663e091088a4714ac29148479fae3442422c90f0f7d20b62b68718902b010431885610b02413411381e102ca1ca478947a58c0e0e7e2bd8333073d1e862c08f148f1f15643c6474788be34ea39ec2f5020e388c8898d568e6f057423a46e9885e117c374470b8dca1e3a381c11d0e051ba62f782f5020e111c39f873d0dea1e94374470385e636da374c8590c41177e3aa87590dbe1adc79d84c48b4f1b8c3ac45a393ee13cc4fe44e385ea372221ec26d1f4910962b584f50c1210921abc26d06ad105617a843c86af15c42ca4305806600c426842ff9f1a169a0bac5ef06d63e7c075411181d604443af4123885e3c9a06fc16b01bd01c62178736808f15647d38267042e422c3da40078dd2001c2fa8123082a108c02389850c721ed43d986df0de21d6c2718a8b02ea29044fa821b0ab201c413d4175800e17d409186390f7219dc3d68e890f6a1b7c0238985065e18140ba89f484f712ec5bd40718b0213bc1ab8b930c061e82023c0070bea048c31c87ad0e9e1ecc3ad86f1008e01c427182f50e0501c649786250e15011e00385f5024618e43d987b90cee1eb43a7875b0dd2105421183030c4e18cc194804700e212ec2d140718b020a5c39c84310ac213bc85385b504ca09e413d881509e61e8c3a385df0c06132401983610896111407d861b05a20d2417f830500e239cc43d4815968618944c94047854e17d431c87ad0e9e0f6c40a891d008e24123a3c98d0c4a2cfa2d1c97b0c4a2cc2047c4a70aea0f443b940478ab2086c2fa86390f7219dc3d68e890f6a1b7c218832f0c0a099c792808f0476011c06444158dd2105458380070bea048c31c87b51ec60c0c3198479130a21145208581105a2e4c25585a313ea0ca43a34845930a17d431c87b50dbe1dec4fa48419d460dac881482d9d460d5e27784f306ad168e2d1855d214e2e4c7d58b988dab184c1744415800e17d409186e90c721eb43a787b51ec61ecc181863308f20ca436a841512a220560ae9016882b10c42fa86271aca39bc19f8e25060a18543d18415101e264a36ac6d5000d203e28490a68f47129c80e47a18aba16d4382ce7909951abe22f84bb0d5e111236ac5f50c721eb47f98a1912a20cbc29046158e7217d431384a51d460dac3c886150889048e23f86e90daa048c2118561159a001c4fa85f51f4e1ed43d9875b0c6222c445a833b0e0a29042c08227209a1ca40b28b7b0a8a3bcc6f981b68e0b1b7c2ac829d116222d4313821704ce08ec801808b036642ec1fd8f0d07922cec0b28e531de6129c6868b988dab1c1400385f50c721eb43a786d48d3f1a7c73947298bba0a7419d8f0d02ce3d640b28ee28e1729bc17a81b716611c1609180070bea18e43da87b30f5a1b7c39c875b0e9e1c1478682151ef241343748561000e10c42fa8a2513a62cc4133845f0976400c22284ef096a06cc1b084cd167d1c1600385f50c721eb43a78153202d05d62ac870a8247001c319812302ea2984420847912a2041c1958d428247001c2fa82970c721ed43d986df0e7205d454e8b0712a210c44e285590e0a0cb40918153209a0c7c50c821504ce08ec0b7844708be2bf2091c00702ea)) (q (ReplayFast.packedGroup 6 0x277a570cb5b073a25b20f3c5210c02176c2e981e69537148430186010bd2176c2e98b6316da1ebc7d08c670f860bcc517877103cf0cfc0f382e8942f1d3c7f04a099ef23a1c5bf4283953628243038601142e2bbc5ad833b09be277c5b48369050628ba50bca9b1412181c300833b09be2c545828b1108620da450b8333108a2b8258ac60115360cec26f8a090c0e14842e9855306d62c5422f8fb91c622e5c5cd857f1fb92c562a98b7913d225e469383cd1d6e3ca254dca090a42180472f8b1515362b2c7dc8ac0962b397c50486070a4218042e983310cb61f043ad8cc9162a2c4427984bb15f52c563008a090ba6148472f83310c0e3bec19f8cc9142e319c58a865b0f82381457d4cc98c0e196c3e18f630f8203ac6e48cc9173639e47028e829df7181c32d87c1141218043818afb1d0733245bc4e79962233245cb4e5f9412181c29084a50c0217a42ed8aef156e2d6c2a983cd0662196c3e187c11cf21d6c517833f09be3a145b44a099df63a0c50485210aa2181c2f485db2026397c7f18ee5066610cc0a99037144d3bee7418a090c0e17a419d84df16ae0e7c1b48a289d07282430385210bd23cdc7f48e8316020da41cf8a149d07181c7f485e90a423cdc2a88fc920261ecc19683330e0628cc1b48b749413148474185510c0e17a42ed8efb1e6e3fa45538a991f92404c3d9832d06661d6c7428a089df72ac477d8a969d07181c7414efb8c0e3bec8098331153d19b62aa8e52852b0a543364f379c123cc226fcf310f821d6c3b785210bb6174c26f8f6f09511c0e22f842f0e053a0e7bf87ad1c9a3e920f3c1d303ce137c5b44e318c0e1ebc82b88ec949b15fc2c18a4c96bf0cc432e865b0a4e41ba59ec5210aa217a431a4761843e106a177c43105dd1b3636b86cd0ec12ace40a82e89457024467a490d8c1e3fa227fc26d0ae2189c2a484a5065e087c7bf87b50f5a1ee437387630ee63a2433b8ec720b20d5c21e860506920d340f980b9080613fc835813b1ff918d6218890c8a4314843018b650a42180c31a8fbd145523a63028f370c7518d629086030c6a2d9226dc7b30eb61ed43b886090bd2176c2e984db1ede187a31ac33f0a42180c4ec8b3d0a42180c7188ab30662181c2f485db0ab23e9c31a87b311d22d7a718c603167a14841b48b5f0ae627642ac87188a433eac3d68e4d1c6214843038b3d0c063fa47414fa58662196a741ccd914750da619c8f07057e0da2737c75b06723a12718cb3d1c6214847d486070bd2176c3d985a58eb6238a1dcc3b9041a1462290c5a50c060cec5678b3d0c06169419685e90a412ffe7378eb31f910da62ed85d306d116962d28603159e38c459e90210f661d6c5ff8a470c02001c1978e8297ff17a42ed8e850c162e022d2cb3d0c0617a42ed89fb1f4e1eb43a780071f4a0b245ff85a5206d2ffe4fd8fa70f5a1d3c3da85590c4e291c023898d13f6291c10b8b93167e39cc20d816f17fd3e9618c85a582a6405c5c945458b4a1512718ce311f4a3ef63038b3d0bd20e7a3ddc57b043e0cd43dd90209f4b38c459e86030bd23e94567832f0a43263431c87ad0a422e4a7d2c6031f4a117c5c04fa58c062e4c2f486031742182459e86390f6610c419d8703170138c63018fbd148e38c42c08fd69c633ef4003860317420cfc59e8ba50a1e13d42f485db0ba63e9471881d31fb30afc1744fd78c060cfc7de8007167a18042f486390f661d6c7eb83291fb63f6448b4fdb88f238ba7ecc4ef09762e027ebc5d30bb618041138fad06360afc8174fcb8ac21e827dec607167a180c7de8fe917193ef63038b3d0c0617a47de8fe90c721eb47268f9316e53f1e1a1817707d211043104fbd8ae6181c3018b3d0bd227342ac8fde9f770cc47dacecd1f633b248104fab967a3ea62f486389f4b152c13887410c6d1c0e2f485d30e861d6c22a87030c412dfe2bc865686e70dcc3bc4b3d8c0618045d38b91167a2dfc7c6c3d11f19004e009879a9f43181c86d87ae96cf15bc2b88a2496c32d842798b6696c72db427e8b629f3b1ed43b181268b3316643d74f8f9a4e43c47ad4ad184da3a92563ced51ee52af617a85f10c3d2a9e5638abd07a22a9a55ecabd15a22a9c7c6c5791e693e262b68f348e8b156c04887449ee709cc7524f558c0e195a1dec26d069901ce03980a686a70ef4019803d01960d4a03bc0b500ee3d548b8469b9c1634d42208e02821b1a6c08647a7800e3f3a18ec6f50f4e06da116c09f1dae08b418e4f61802a019408b4d7388663aea159cdd91ec23dfa043c08705651c162ae8d730a121c1278dc5611e353d9e1e687729b3312ac6cc47a18c621e82275c56509d5319e1998c669ebf183c7194f5b8bf24052394c5410e513a8e2fc8ea29eb315548124f538072431a7a5c5ed1f750aae2f882aa9e9313bc27984e717593d1e27784f309ce2eaa79fc0670a313c9e2aa84f3204a3c8e86984a887af108c1fd83f721660f5c16089169e37108c2db452b8ea61d643c88f3b0a560c3278cc40b07f53c563008fa09e2718047e74ef1807600dc22b4eed886210bc5bd4ebd8ac60c1275ac50909993aa61b084ef1f453a9e10f83069d4b153478c4ea18ada163a749c1331ebd3a3620984069d17108c2724e798c5a15ec10f87728ca3180432848ed8bda23b2731c75b0df539860a98f1a908b) (ReplayFast.packedGroup 6 0x27840cb860116e214847bf87b51ec637640d9876302b62bc4448888d0bb6175c2ea85d31e0e0da4826809b0672089c15f8b6b05d6191426d80ef16de15a47798234852b079c300824716e225bc4f081970bd214847bf87b30eb61eb4744874f0aa2176c55c821b02ba0c2c186835f065a173c2e48e8508e62dac29284da8353154431384a51f4e1ed420d8b2482b7079c300824716e217a40ad83590f39056e12381e708921eb42518a310a4218045b88551094a056c55c82c91649056e0f38601048e2dc44b785210aa2065c2f484490f6a3d8c25b83651ca21eb43a78b530c16189c447888b054e0c0c5ae905d1be634e40d480e502b60a52251c1e7048e2d4c22487b50ee2065c30581e7048e2a6c5b5850d164911260f38601048e2dc42f48f9a86b319c47cd4355894a19b2164c62d1bd109ee25c822f0b21091e0f38601048e2e7c30081e7048e2e2c0f382470c022d1c6b987530eb6065c25d424784f6079c0cb85210aa2091c31384a50bd2176c31c87b50f661eb43ad874f09762cc431283d11ce62b0c0a9903713d6394c51c427b83ce065c2f486390f661d6c13d424783ce26140f38b3d12c1065e290835505920d642f481e7032e091c7f9844920ba2d4a224cf7f079a24220cbc50309e614041538b1311b223545b5836b086215447e48bff0f6a1ecc3868f630e4e1ce430a8197206a0bbc22280e5017e04e47c842c98a4213cc0f38b9908920d541ac824703ce0b2459d444986aa079c1ac824709de17a44f08fa70f6a1b7c4b7877b09450d66224852106aa154431384fd09de079c25286030ba60d645b78b9d000e3dfc3da84e71e8e13a41d98493214e09fc0e1845689cf160c5a28a4f07a2394c50044579c0612d46e243598892079c277857f122e001c5ae86030ba6139c1d984230ac216d41aa85210aa2189c25285db1efe1ed43d6874f16a641741ac84ff07922c94882845689ff175c2ea83f901023a721acc06906b216a222bc3d108ae2ae43b084a3a14e28c222bd03713c2394c518444986aa148427981e717322dac2188fd11d762d0a205c60b1f890d7e55c88e914610d560f386010a4213f45d784f3175a15fc2778b71000e245c58c85d308162d1c301835507660d7a205c52103ce180427e8baf08462c642a98b470816180c2e98355076613bc2798bad16e2129422486c50e46115c8538a51042e1b0a22bc36b192d11260f3860114050d7e29084fd09de0dac1ed81e70c020b245d789990b72280c4838a2a86ab13cc27e8baf175a15fc7a442c98a4215447bf87b50e4e1b14205836b03ce180400383db0c06176423c8e3d07660d541c083831c7e0d7c20284a303123452123c1e715e20b2454e886510d2180458c85210ba63dfc3da87b30f5a1ee437387430eb63a2433b8449065a0cfc50c821f09fe0c1c58b85cf0b920a4c2bf8afd08be12ec0db84ef0a02140c17d84e909ce074c1c28457023e1a94790826b069a02d412344498a42079c578860116323dfc2e98afd085e182c22f87b50f663d8c3a1875b1c3a12ec0db8b1709de0bcc2bf84e7089236da164c1e70c022c6419d81e715e214845838f7f0f5a1d3c16481531ce62b8a164c5db0a42079c4e28f7f0f6a1b7c2a88601206e0c7c18c8a19042a0b2423c895104ce001c6ab8d8502de08ea469d0a7154d233e198878c8e070cb426d44df8ada181c3da87b30f5a1d8c3ad8e4d0b22187c1a08d1088930474710424da14e25a20f3c6070a4217a40f38551049a3dfc7ef87b30ae615e42bd875b14362a6c5904283847a02f411c424d8c0e079c126865b065a195c2bc8fe90a4235443818b26849b148470481e783ce181c29086010ba60a0c19890310f821d6c26f8a9b089215ec10f824d08be277c5bc424d8ba6180429081e705060cc481887c10c0e1d6c54d84490af61ce43e186e70bd2176c30e86210a02140c17982fb049a074c7a74449946e117c6ad8e3114990936198824d1d8e00d41358e811b26039403c85cf0522233c013802b0891233e33d866706ce111226fc4df0c022e1430084df119e234c141833120621f043ad87430f861b9c0f386070c52148425285e90bb6174c21784bb0e0606dc03887911e821404281833f05e604741498a4b1f0a0bb408f821f03a61a94124826b1e41137e141833120621f043ad81e70c0e148430084f30ae6137c25d833f146e2de410f89df873a25e2141c1e70a4218045178283154e13cc79887c10eb612ec5604283850618042ed85d30676137c4688ab30f3639343d789df175220547ec8df09567180419d84df11a2079c14186070a42180c2ed85d3170a117c25d8703036e38c45d187c105e62acc4ef4a2f83ce181c30085db0ba628bc81887c10eb62a6c570833b0e0628dc4f4865f1ede1e4a570c607145e40c43e0875b1536079c29086010ba628346338ad31c0a2b0254dc5e90bb6238a517c1e70c0e18042f485db065a0ccc5178a0d1d0a36b43cd83850e363f145604a2f865a0ccc0f386070c020da44ef87c10e0628da4efc6071c5a195a0f3c6070c02079c32d8cd91e620cc45178b6906d22ada0f3ca9b0c0e148430085d303ce13bc2798b691ed2074c85389df145d079e3e0875b0f86181c2f4861f0c021dc417981e7145e2c4419d8ab7043e15ec3038ae09623180430385db0ba60ba40e989df8cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca0c0c18d0a7212ac29984ad00d2019c28a8181095603740c68069095a019c28a85330a72036433085b0830310a42da40dd83061e0c0c080dd197106060c18181031a12ac25682130a2a0b541e282fd22b20c9442d8b70864b41b464842fd84261c3429c85330f0616da0c1c181031a03740c182f3095612b419282130e1a41b446285390a660bf42db43258a7214cc192820f0b6a12242d94325a0da323216ac4ab095a084c448418385aa231c0c1818105e6063419280d1049616ae825904d06510c9629c853305fa16ca16ac183005a1ca419482d485fb12ac25680070b550b560c080dd031a084c17985390bca12ac29984ad0962175c897870d05aa06cc27085b7000e2d943808b6a8307060425584b103060c9417e81cb1185231e06e8c8c918706040c1832505fa037425584ad118641b464685150e1a0efc29f853307f212ac2568c49178a320c64283e3138a08cc63188c5a2b23242461c183064a17942eb8f7091230efc28a45ab96ca2dac2d58f7e89f314fc29983f919522f4464a84f910b7446c600432583020374897832519191c067918dd88307060c0c082f3162e1ca425688e711ae17cc7d385ab9f6e12a227cc3e315e10df65dd8c31046630b20c1c8110e5106060c0818321c611fc87e4207800e2d720c1c0dd031a060c10342799cd22faa0c1c64506fa17942eb8f330655060625684b1030219140c1820303d209e4194817b209909e60c6818101ba081e64685ab1921060e0c086450bba17940c14181831a12b4258890904f2081c0c043ef80d2019c1dc437d81ba063425584b1145608348858c3f04f314e429985b3094216d20c0c18103d1056e1f7837c825b310c25a8c5481bb13bc0c680dd149614cc29c812c81bb22442558a4b0bd612b45d084fb09f203742ee85e504ca27ec7d387b90cee09e4101815b05d2186c42d427981ba12ac52588c50962072c38087290651056e13284ad09562e8430485eb118e230c0c685dd0bca09e410189fb148e0ba42ac8fa7008e085c2bb832d0f6a1ecc0ad86df0dce1d6c05d82391eca188472a917905f64182380c5e5095612b42eb82cf0e020bd463a4a4b949612ac25884e11622312419484ad149a1ca2588c4ad149a1ca406e8a4b0c8a0ca40d984ad0bca12ac2eb82cf18ea1c0439291509497292c0c64a4d89e6235a525c4ef0a6614e458a85b281bb13bc0c685390a6612b406e85b3162213bc299818d0a720374096ca4d0b65037652580dd031a13bc29985390b6228ac62984b52262325206ec18d09de14cc29c8a4b0b62083c1328891095612b425888c3118e2e8427c84fb0bd60ed465084d718ba0b6c0f48253182a2f9c4fd8fa70f7219dc1798c9120da300406e812d023e1a9479080b5069d0ed62ee85e50bc212b42eb83b5072d292e2558b1514952c5e25588c50e512c562568b11800e2b862798b6a945f3ddc7bf4891895612b45d384f3175919162ee85e5095a12c4175825121050abe1578c4c8ad715ac2b78b42831b22442558645000e2d944488645000e28bc0c682f3095a15242f683ad16d615ac3048798831b12ac256850f03192ace6298c7304662f4254dcc5319020abc6004a4f895612bc1604783800e2dc20c6c891031a19165178d98875b09cc4f0418d800e2784256800716d6001c448818d0bae29342ee85e5095612b432287830ede09c437b81d3075929362558a4b800e2d920c1c18305d128be27e84ab095a39d2100c58d18e5063625884ab039e12ac25884e1031a24241008a2e831b06348a98c34831b0634515c4ab096213820c6c18d1456438c4848a2f9e0a060629c8541067e445c0c0825e921317742f28908945708042ee85e505da0ba40c190e2831b0b1c2ee85e5095612b425886630c86072c249820905d20bb40c1818d067e30f488586fb038609524efcc3f22ca30c2448c9df11d212ac5d284ad11222eaa4efc4ab095a143a484c2e903060bb2474c00716dd236629f84ab0a6612bc1dd83fb87f60e0246ac0ef22d122462798cb88d7f1afc3f7488fa04e2dba386c3c307711c0654684f3151d1bee4c684f313251bde53c8b6b13c22dbc6f18b648d87041c0dd8d2c8cf3381c6e8823319f119b62198fec8c2b15e47aa460387a23cd226fc54b0bd6137c31d4601842e3ce22ecc5590666413c82145d581360ca416845c983a635e22e3c3310f0d16a68c0867918c10dd62bd8374888715cc10d855b0885160e219860f108915a62fe903e831b0ba40c682ec8a430f446b98f4d081113fe0b88ce889db10cc80c44e78de21bea1b2c61106c913763e18f9289b71e1c7368f5e85870cc4307843302ba11cc72482c2894712942a88eff1efd112674d830c8783172c2df85c50b9a14721dcc4ad095614521c7c21b06620dd637b83750b8641ea1bacecd0b7a1bda151c6750f8a1d6479d8b5e841b08340e5422b854608ac18f408181023e521b8ce4d0e9e10cc1ba8ede86d3183c2198a170f5a1daa1b2c57509b90d7e3208ff90b210d6603f8020857f173c2e383350e023a5214ac5cf0b8e1704123c33106e238541e08636846b026c018802f05a5079e24984ed077213a20d4c4531e3e0e3c354811e801315d4004419789e614320adcfa71e223c9204dc24703ce2d740f3824713c218045b885210bd20a5404d8a31042e06a204dc1e7048e) (q (ReplayFast.packedGroup 6 0x10665fa8be9080a064c5e942bd839a008409e82f302b6014c39082bc86b3453446342e58266231c27c85b3000a00ec1fd8003039a008409e84ab095e009c029867f0e421af406b9141057b231c27c8bc9178e107c20285870b1a2ec45e080cb041e0a1a06bc02102e20682001c1cd004204f417988c709f200cc25584af0fa60e0402d806d07e645140ad867b00a63d44390841919322f2412c82af184605c404980d700062f7c22888d5181909660b6919682b7009c014802502b62ed20e6c49905b64492074c0b105aa451403e82e48077231c25583b30042231c09984f9194e030c09e85b3193e00ec0748bcf004a025c89d40e9918e45340994005918e04cc25584af01d200140e69141179d0736463813301d2001425584af07020fcc5e5861b178503a625584b103d603a40ff81f90396311a074cc7f03f607dc6378a2b18a10016463813309f216cc0028caf194e31fc01080bb004a231c25584af0fa60e041d9806900de0f6c64f803b04b21cc4885841f0b0e0a1a04bc021118e05c40b68bfd01d230a2002c021118e001404b817102da2fbc0748c1c812f231c09984f9000a31e401080bb004a0d642d981cd18ee00ec8558731095612bc3e9838100d201bc1ed8097083e09cc2c3828718bd001601080bb004a0d6446384ab095e001430d8bf70fa60e041d9806d07b6326c84c90ab184a1a2c0b682bc855f2fd484c8c22800b00841ac88c7026613e42d981cd0c36326c0ff802102e202ec01288c7007642ac34580250cf61a6425584b1095e1f4c1c0806f07b6024c002810903960aba1fdc1cd118d04ce463913102650af604980d700ea2f843868c2484c344fc7ae8c4b08a20b6c603415b977a44fc5e14133918e12ac2578533026614fc1fd41338042231c0ad813301863292099c133196a235c25588c7076632741308c2701de1a8c52542618956231c15e83b3193a00ec5fd8027195a056c65288d70042455c4fe90c1215609840f98c7d05b63162525c4ab095a25d4279897293fb3044351873291af231c15e87d300d200848c686c9984e05ac5fd42bd8d92046c46b82bd1911277e01f89fc91af04cc8918cb48d932c444634513818202ec5e04499807600e462b43bb879a0cc4221437d8d4632721acc13d027631ea16fc1eb1e0a3d7216ac0c322cd06f66148ca718260b7c054ccaf22d6327a010c021031202a20c3c203030d02a605482d5004212645f14133949e231a04ac0e11d25008605488c7095612bc5eb82c1226230fc1dd8c2d03f200a401e803318720ebc0109107187604cc6188359018a025436482c5180a039c771807d06fa0b6c61788d7037902563868c170d1630f425584af22820e045dd83db00ea0252099c4af187204cc05f8bbb0956450461e435386622a9a099c3bb040600846178039187e30e41d78c2d03f200a4099867d0dae30bc61f81f909560ecc21490628267441c61d813322c5008661f8c39075e2fac2898bbb017e277c0108137027230cc1a98c3a80430eec6168203185e00e461f81f9005200cc25584af0cf63d440108c1711b245b2010c203185e00f425884af010a23540108c0501b63d4a4efc513187e0eec29c84ab0a6612b44ef85b506fa168a46cc3db07011cb610185dd0bca0bc22d6c19105e1144e82283f318790eee61f83bb1866441c30d8c3a877743cc15d8c3485ab02a4620818917cd061629c84ab0a6612b428782d50b6d02a64638539095612b425780a9030a3aac28987d307020b041dd85ad091a245c89045ad994e101464f4513895a3aac61b84050b5906160548185095612bc46382c1039a327c25584ad12b613cc4ac43a3895612b42894259874609622d6d1311871144e2d68512830b02a40c288c7095612bc16084ad12b612ac4ac84f3187d0616054848112aa061424386a3995a1144608468d885e112a054c8c7149602a4346914d18791a3625584af177609e48838c351876084c16083599866186c61f40a981520d62100ccb9040232a21acc8c709020d620e6c4ab076502a646384ad1d56231c46c8a4b118e121c526914707b62c5405c83a1030a1064398872d0d461a440e680a9184a300c002868c962301b43e94a4d82b629345884b1582b60fcc6524b11891a32a2526c4ad1d56101446cd14707e632720adc4ab095e0eec0ad435991b21f4a03fc4ab095e01fc1f98ff705c903be01f80ef06b1292e0bf8c3d08fe310208ac4a1196d03a607487d300da0452463c8c71925291e01e900a93fb039c77149098a66175c109864e91af0a9c392470d807a1c32463c47f19290d6625884af005a0d62101c20304a63c12462c07d1f29230e05a80c117b522462b6857313f906060c080410a72150419e8f43030317940c04729846a210a386c02f096212bc04280e900411c066048c1309ae302a214c429186d16ce2d983b1075e328a2d9d065195d13e625584af223110a661784d7187d0c9665c8c5d09ae32820c0c181206d078e10781e284270af4889418d9972325425a8c52830305940b38ee281bb03740c685330bae1984326847d031a037410985330bae198425784ab21de0e040c080a10c9e14e42d8821105aa0f1427c906d0282191213cc27905fb05c40b68be88427198429c85330bae084c89b85b6842714e429985b30b6e438c109870c85ab08441dc41838cc2) (ReplayFast.packedGroup 6 0x12c23b8f7b0a320a1c41e819104e6383204bc02d006611dc789848907ed020e025816900fa217c30380971072012419087e110a20a5c19882350cb60bcc3df87c70df219dc7f7834b069205ac23b8082812f012c03e888300be0184153885905ea0c044288f0700960174017802d006200cc03087e1020e32fc6928d3f0466190c697809707ed06f627790a710c105a60de8169039902de2f6807d0c0e187c25484ef016d07363ed804b1106154c03e887f079a07344278f07209a0c840a9887d0ff220d41b88f35012206ec36c85270479073643f87db079a057423887550eb21b7c35b8f3b098a1fe20b4c04b00fa18a40b486070bde073403e81690096075c41b88a51d221ff20ebc04b1a4e1d4c39c81d71072041c091889883af349c3a987390eaa3d8c2f7836b0aa6372425b82ef09de041c853883a839b017c02e806100c61f843ef87d1094a0dac2188d271f1e1d4c39c8791055a112a0b4c0490642003c00681690096017c02e806100c607340eb88a71002214421883cd02ba086c198847483af00bc016803306d633cc321802f005a00cc6a68cf502de35ea0e6c7df0faa072e1518d26837b072c0de880c839722240e5845f1139072e0e5805f005a018c2358cfa839700b423d847f19f906f604887ea834f0cac3cb4191907213f441e4189879a3cd2058c2f30161061e4688805107606ec159415b8aba13420a4c4a51ead04ce21990e88213347c3658d6281d305746cb4083805e00b40188cc3046634aa03ec083111a038403982a701d20bcc08488e700fa4082084c8110fde215c016800f001a3c4c43388b102d202440ae8cca81e7330468e816d1a2d03a642182970e510386003888c81b70ca402440d790a2012c42a40b7a14e2212059c2f305ea20d4058c2970469025e2d7828681073c1c14e888d00e60c8411a881111ce0bcc81d807d8f661d6c0db88a080e7223402f802f00c2018c42183010d7e0bd4450846b0e8d01be2528f010db23e2a026c36b1cc9012e2ff8ebc8093026c14b8cee807b010401e85430a76098a022c165054a40da010c0811e35002e0058021008a303405c84bf17a90116002800b180a008402283f120910116608800b801601fc00580210902000c1b0853f0a660fd48228ca501722f8a005c021000a0134002807d182e03840398005182e008425584b100922f5c05b8079186213840378c2d008a0ed400540458962012425682510335002e0018005186e0d4461f8045009600ac6178429034e002c33387170da21a9c05281d680fb0014010808300fa30e2041c005017203145eb8c3103221cb203ec245187901ce0028021002a020c61e404d987202e425f8bd6809300b425884af148d008601080050092013424e848f1879013605f80051872127c65440498042001403e8073009a025c0248c05092e304204bcc3b092e32b2026c00306c214fc29983fd092e12546204049817a02cc0028049009a000c25584ad00fe2f5c6188c3700de080c1a8845108520e4457b8b7d0e3e0dac3a4846880ff128424b8cb680e7008405e80b3017e0014039407d804202f405980bf000a0ed4039cc3917be061c6344021800a2eec0108189176100860028bbb0172122c5e44005809a000c05d80b5000a00848a28bb100de080c5e78bbf076a2f1c1a884d700e62edc0c98bb901c201f41c886a9225101f61da8bc708a2120c5e54073804202ec05a8195176100860028021118a0b52010c0b50042120c002806f00e62f9c2d781e280e72f845f2861b17b9008601085dd01de00142f282030b59008601e802d00fa3b8c002820300de12c425584e1008a02c42f28021015e0904127807f076a04a406d8003095a300c6038c0918161c040d383510d122a9c03986d080ff001403e80b1015e0904010803d005a3b8c06d820300de12c425584e10092012c6098c5b185231444ef8bfd02d632e42d7807f02121a5c367814a80ff12c425584e109824452039c003005612ac25681a7096a199c0b08b8c80df0f0c1d14021800a01f401e802d1dc612c425584e101b6020c00282030092012c0588c4f18b2069c057824108ce047a002c0c10186230c2898c6900fa020c6364003918e441c46384ab095e0b044638133095612bc8a0800300ee01bc001802103f200140f581fd00fe012c16d807280ff12ac25881cb188901ce25684b103d20904101807f17da2ef46038bd900e639ec8ad407f895612c40e5407783d612ac25881cb1eb900860378003000a04cc5fe802121e60aec6464021809600844638f5d05be314412081f505b631bc609820322b62f9435280770d2a30a4039807f179d01be0018005118e04cc27c8021095612bc8a0913f02920ecc7ae909905b601bc06b8bcf012e06f206bd13f1eba0b6c02581f9177a09846038c1902da1cca037ccaf03f23132001c005118e04cc27c85b3004212ac2578003194601bc8a081491796426461280f30282303a037c00307f6326c01088c7026613e465180c3195e12ac257915717ee009c85586bd07020fcc06b8bca807719ec7a882588007231c25584af11b2231c09984f9004203a409988c709f216cc002803b07f6000c0e68021027a0bcc172835902b60af433d80531ea21c8412c806f17e64524610406f89f210640a487d3055e4264034806f083e161c2c682871835))) (q (q (ReplayFast.packedGroup 6 0x85c458806f10ce05fc46484a50be618dc3da841b10ed01be00687ef0046204403e882b0ef61b7c3da8e5680ab17ac2ac85ba8047008c00688e680973e74854404984d22442011c04b001a017c02e806100c62324011807d001a20aa011c07d1ed6008a023c00d00e500ce315852e8047008c133800d1021008e011847700660034433836b111900ce02380331c05008e023804b00be00cc03080490abe008c326809b060238046f282f510620dac41a4049801a0184031851911be13f47084047801a0382018c55500dd00b619a821f0e6d008e23b8f7a801b00c4025802d0046181c0eb87c30f7e1f1c36f86f90cee0ccc00688bb008e214c10f88091fde35ac3f24047801a00b40188023101234dc023883c801b00c40258023001a319c02480d7100234dc02388388093008c63383330c0e075c3e386770f7e1be43e186df0062012c40085970fc1011e19080488063003401688db004609b4006880d0c0e003401688db004615ec6338d3719b2230441f87c301361d8c0188033060a133c2a38e58805f0a2c6c9402d808e008c00680550c0e00b441f80b10f2500b601183330af6011c3038cd90f861b9c30087c70cee1efc37c805500fa3dac133800d005e00b4025807b1072012419087e101ae0d3406d8fef016a037c65e407b80460ccc2bd80470c0e33643e186e70c0212942aa8e5b00f6157c10b826704921f1c33b86df00aa01f47b5805f00ba00bc0308063069a08ec11c80b5016634c402481710fa102ce01780310066018403180db0166380c22b83e11c22024c366868e81670f2401680330c860ff43eb83e10165036e0b8887b1a6901560238d370045011e02a800d00462034024855f00fa061c3f985ed0c0e3dac0234055801a2034011807d1ed600340c380550fe617ec2af8607008f0bd466c87c10eb6011a02ac55f004615ec006807d06423dac0c38ccf0fea087c32c879b052e08d417986070bda011e30f84a909de20142bf8182804701f401180490fe2011c03e81e2808f01f40118607001a20a4190881904360174031806100be1f3c1ce8822804701f40118827102e0034414802f008e207c33081431a89011e03e8817001a20a402f805d00c2018c3f887cf103e01f40258825037600bc01881908047161c03e8817001a20a4025882500ba00c403082850fe206ec1398dc51b82190c6e1400d80fa00342b6804701b6015440f81bd0046205a0a1c1070f99008e03e87f11ce21ed43b186df1ec61f2402e858700c20a042a58633005e00b4011803104e6242c0a281a709de087410c8143104a06ec73287bd19ae348c1b3919902021a1a0dec07d0fe2026c0bf882509fa242a0a1c0310066050a098c1311bf9069e03e8031006616447c584ef0286209206dc5e90bea17cc0bf8882808f011c02ac3330bd600342a58846808f003403e881b0b0e18cc02f805d005a018403182850fe21f3c13980910cc6338a008c1070245003e19a8244801b07d41198557039a01f40188033001a093c007855d099a06f441a881f0ff2134427788851ce2181c2bd87030f19003e006823300fa003c40b87f1104a06ec03e87f10c6600b401881a70f99003e0e687f9001a073444182170af608cc314805f00ba01840318f7f09461ed47b1800f01220f8473287d0801f3dfc3da86df0466085c2ab81cd047a06ec41a400d84660f6c00680470c66036a006c055001e003400882fe808f073403e881f053208d4179823304a220043f08793012216f4023425186660a6411a82f3039a28bc13387f8849f17dc41a4233846607343fc4245843e0dd2119c1cd0466026c42e817f110617cc03e881f04ce0ccc6b08a2f109e0bcc14c8234846715640e6807d103e20d42bd85f706661e34307887c83eb073444341eb8bea18d20f1c5791039075e03e8cd903ae20720e6c1cd00fa20747d881d780fa3e4c41041cda0421eb47268d0c837b00c40198eb4830f2034025880082ff00c4019856509a105a62b68590816f089c19c8db0816700cc70086431bd9025e2b68eea8107156c794407d80fa05a40bf87b30eb602cc05b407d82d201f404186071e6e3fa404b84ef214e22a204bc07d0106181c0bf87ad1c9a196c19687b30eb61ed47b181690bd63cdc25280970c6618a42cf861f0c3a0bcc21d879105123a1411a818682ff020c3b5809682d3025c03e80830bd6181c319805d005e00cc0308fa70f661eb43ad8e4d0f5e3cc4818861502d213bc30f861d05ea0d04059845d10e605fc33182870d3505fe2ae80310066203c85a883a82d300c401990a7119622dc2ae84cc812f1fe403e80830c0e3fa43fe408380fa181c04187f900fa1ff450487f6810701f40418889012e215442c80db107d025e03e8083111200b40198097107e0a6482682350fd60bcc0b481cd037a33d40b8817f1b4d05a60b488630cc611fc7bd41bd887e06f20e6c88900be00bc031846b113a117c6a941bd8c0e17bc22086210f36285c455409781060a9c6b3408382d2020c030805f012e0a9c18081bb006206f417a8dc6837b00c417a8dcf0c86372a0c8c10711b9025e04b804903223c1c417419180fa181c02f805d00c2018c198865b0f7e1be47f7883702ba1f4204bc5ed00fa181c04b88310642212419882970cb608d43e082f30eb6187c25481bc812f025c031805d00c2) (ReplayFast.packedGroup 6 0x10cc33dc3d1123118e60348f3e872b181c1ca46358bda187a2f9c56d0c1e26e22f3c56d1b6a11ca2e0c28b0e1516ee42c8a7a8b672bcc1af89e2878718b41e14187a31a417c0c3438f8a9615b41c745af8ab20e3a2d6cfd30d19167e1e887511c650bf625285490f61061e0c382fd1b29061629c8533030a16c22c4c60706620a2c7318e5485fb061c17e86e083bb07741734571886235f21b6c15d06d915ae7688f308acb2c041b58b8c8a7f0cbc753452f9dee1c4431c44f986620ccc50543df81be06ba058c0b106550c9619288b8811f18ac04741818bfa06021afc54d07bd033e06784f88353173c0d440bb8bfe0d7a01dc0bb007510f62eb843c862718c418945299d9e3b540b4429f853e1b52289c26d04e6267222cc60f0cae3c2c22c450b9b5e353c0b88cf68a0f15242a780fc89ff36f4680816d1b0913e689590c489c313846dd406180c23672254ccd5095213e468d41318a9604c227cc171199509e66718d030b1a33e2090c26d0241042613c810889e336cc6c8425384a60b9a271c299045913866aa817119fd13462688d8e89af429c4c344d199c205c469944cf8a6614fc1fa4259852e0962235cc1f18690e86034806508d50bf61a28e1a84f33e0c68c816d1985083e2a58132813b09e45dd82fd176a05ac5dc404f809e02720d7c4fd09ea2c22061c56d0ad500de0e481af006d02f605e80c1018502f606180c5017a334203dc3a100f500de25885e6806b00dc01a8d048187083c05d80c319bd083e66680bf1b150826104820f016113362a585eb1db10896139826d133d04d6139826d1335043e09a8225021d1326299853f07f107ce26481f303fa07bc6ef41f38992375c0f98de6899307c40ff81fb1bb9130e207849881e7331c07944a982da05ac66244a388663ebc6b944998f86125e2a687630e4e0f94754858e892b026c2568613213d123e80b8eb32075119e3138d58828b0a2c2fb814488af026c7f8445586d603f2228c2a30585113e7a0834b025e04f422a444b97023a4457e42298452047a21fc15d061a3b4c3bc443d8a66193221dc56d1c6d10a601f804105cd109e048854f04360f346b2815d0eaa1d6439386df1e760f9c21c8589048d106e2b6857b134510662fc85fd1519018e6b78d7f0b1a361a014ca7913c2018c55c4025805600a40128cda87fb05746df426b8436156c01940e9820e03a207ac09b05320c8407a40fd84d626d419d80fd136a09ae47e89fb066227943ab89ec8227355c8298e4681fb03f42f585f113f226bc190811281fb03f41fe89f881fb27ec0898321135e0bd407e89a1209a054c4f289ed06e21e6c0db89d881fb044c19089af05ea27ec30388fd0ffe200c1998cd90f821f1c378875b0cee03f455e8e5506920d2c1d881fd027a09b41358f2100a61a943a6811f0a0e27644e6870713c9044e4fd8607053a3c1c18b831913420ccc66c87c70cee08d447e89af05ea384c1a5905f0226463427f8d40880717bc26143fd93f60ff44f2430b843e0cd418543fd87fa1efc338902113b10ff67c989cc87f7285c39a43f78cc2246a1f9c4f11eb10fc6305876f0eb61e8c26c844f0c390a96152816506310fae2f6871d0eb612e430f81b305e609821f0c36b1f3e3d6a1efc56d043609cc198917d06e642043bf83de87af15cc17f43c3851605221dac50909910ece1988ecd1cda40e21d1c45f1c610e461e68f888703030c310861d01ae3d1206ac569020e03521bcc7550eb23cec1234377852e09821bac33520850c262e7830886e7086c2b682731a76403a1b6c3791ce509260ae8d5c82970f3448a8f9a81730cbc05c40e39d321812055c0390156052a05cc3c1043e189c2a5857104da18ec3da87ad0f721b9c3b187731d1219dc090824906ae10f4302834d069202e420181f301c50d663158f668673027c050801520550bfe1988ecd0f7e1be433886390b861ea20c0c029004e0602177c025004e057417782ff02ed0c162868ee71f250bfe35884310e720702177c5c30b820094013815d02ee204c35642e58666160a16fc2b51efa08f20c0c7390de207042e782b4801b00340c042dd801a0dda14fc00d053d0b56006881485a700347e040f9801a03e2044c00d01110b460068ef2859f003474f42b38af60aca074c5fb01d10afe31384a2857b154c36242b38c1e0dca157c62b0ec10ab68888002850b15ec15f41b58bde06d2140c5f905dd03fe2fe80fe83db154c683414b83da052a137c56d16cd098604d82ce84b3026c16842518bf20faa127c09b1e95091e3168426848b17b44204235813639f2119c56107ad07d62f68e6683c715bc74641d78bf6365a0e6c62b0a5106f6315841a834f17c427141918a9e433a0c3c26f05b9060e3038d0882ff026c86e41458c1e091a0a1c3211e0d03863d78f810a35037e6698daf07c6369206dc3210215035e09e813b0c4102ce69390f11d4502c604d82d28077009401d407d80d2019c28b407b874e0ebc71c4073804e009465d406f827e0314340406396ca06ec2fd85550516086c0318f590eca1d7c3b48e890dc60c3411e816f12dd018e5b284ef0b5228c48538ae080c335140b88cec80bf0ea41b6405d9c1e241c68040478dfe3cec33a87b908e6147c31d40238bea3e5c285400d8046189c023809b001a01f402f805d00c2018c41588110ab2)) (q (ReplayFast.packedGroup 6 0x5741594047843e0cbc090402d817200b402380fb17162d1c5cf8ad709da1d6479d87530e861d543b8815d0866160419f860b0d622a4c14b8a0304360c342e6878304922eb42ba850d04d613bc48b8b18849336b435f86ee81f703ec12482a31555098e1c584a708663aec29086c90eaa028c10a87710d4e098a151c3d10af23cd4560424981f605742288b2f0af2078e1e8814585461eac27840fb95960cc419f832901c7389c23f8e24808f038c184804680bf001c5924047808e2dec59d8581067e081c305805f052e1a945cc80fb122e13bc4fa850d0e821daa07dc60b052e1a945cc8575094e2c1c72b87b51ba627d202fc60b15160c9c1458c8f0d2e2d72023c05f02ba0a5419880470f2a3acc171405f80be15e407d860703c503ee07d805f964e183c0a28a67067e0a5c35283d7166900b602f802d15ae2b045558acb05ca2832016c05f005a29445c58b47173e075627687591e7609d2016c0b903aa05741248b2f146e0f44142802c8493183c124825189da19d43e283311ebd092673f8a2283ab2de459c8a3f0c1e173c30783750f8e19dc3e087c30ee21b7c19a818b0492026c2ae81d5099627cc0d98267069a05b411b41d589de14240ea42499722065c5cb86131c0a2d6a0eac50d172d017e05c805f01c7038c5668ac302662ab2071c0e30cda181c7f48aae81c70754551405f8492017c0ae825101c628e2138c5cb0b8a1734295425182ba04cc0718a2480bf092459d8a410bd60cbc1e08b070846081c02f902116b9017e59d85eb065e0f04583821f16f61ed43d987ad1ec61b9c3b8875b1d12181429f918102b205541488a8b0136017c5c984e5076e2e641cc838b065238a202fcb070ac215f42f5860b116622bc2a88197057e2e641e786131a4219942778715097612dc02f861c84930944297866d143a17ac10f83350491094613880fb04a109c65938a1f0c160dba128ca330f762d22123c60f15ba39fc507422386d6094439d81b484430e2c20541f188be10bc20141ef8aba1aba0eac6151d9240f20c5c335031503ee3078246818710cc0ae8de0817302e407d81f117122e2c561889f11462cc45c380c3094e189c2a585eb09ea18246fe84cd0f6a1ecc3b887630eb609c426c858f029a18740f783870826100409f867d0ee61b5c10f822103a907c607d80b903e22cbc5c28ac11e62126c5bc41f181f602e40f88abf055e2a9a0f8c223165a2e0c2bc860d03e1088e0618222855f17ac3608dfc8447152c303869883c7078c2978fbb169107c67dd8b4e83c73eec58d40fb81720b0c07d8bad168e2ebc0668b70814f0e2c2ba8611094e10cc1e884ed0eaa1d4c39587710e86102420381e30a1a114c22d858b082213dc16282af011e1a4c11180a6826735cc33a87b7207903ee05c82c302662eac30884a70c4e2dbc217902108be1a5c3d982ab05121ce43ad8a91024606dc07d82f30ba904ce0998aad154e033455c413383e204cc16bc54b089104ce2a58133173107c62a580c30c4e2d0c43c88750c2217ac27a84cd0c6e1ed43d987710ec61d6c1f882710b1e053430e829103e2118c16b86cf04da075212dce870f5d02160f0825b010a098a123c57905fd02e605c824715862dec0ae8b3107a22e2c5c4854b08e3008c5a94247848e11c45bc449b8f7e3bd43128b5088e32b045978b51059b0a8c7bc4247848e2ddc2978b2c848f152c1238abb1df22a82123c54b001e091c85384ef09bd091e2a58a1d1df228ca05cc2c301722d1c56b8baf0ade2e7c0ae83d109da1d543ac8f3b048e280a164ce89065e1b9416440b981722b542a5860b0c761ecc39c875b1572117c09181b71caa03ec1798a570652096205cc4710b4a152c0998b5d115e22cc16680b90f6629043ad849a8b4b2e74184c5eb061111c65a28b3b0a96182c2f5815d01c618ec2388a250f660a242d242c38d9a0b0c5558ad30f5e1efc77a8acb1ef22ada161c60f0662196c15187c30f7e1f1c16186df0df219dc5cd859713e51b3636686d10a9620b2368caa9156a3ec47c946cd8662183c36685eb11c22d6459b85791f691b36307815d1d2d173e544802f147d11c63d6874f0f66189c2198e3a855310cc0ae86b109d905263ad85f10a9213f41548148889339143a0863a86133e6422442e386120b8a224c15d0892147c238446f88661b3475d44498c6e1eb43a7815d08e211bc29685cf089114ae29584728d9b19d46af46cb9ee61e2476d46c987a23b0c6b946c58af63c5c6df403d801a011419e8fcb062e00f416846bf823a415235ec4fd1eb117063c0878b0df21b6c33b85968a4f10bc2e0443f82ba10fc2938dbe8d630a2c2f8852b8c5a14aa276c15d09d91ab62198e408d53183c2a88fde8d4f074c1b246a58bd6203c742879d0ce23dfc31b855901f91a8e2a585eb0ada3f7a34dc3351b360c2a34cc5eb119d119e2fb84668d2f189c2fa842f1ffe408231ec3d10ea1045e022811687830f0431e4695865e11d22e0c5fd0b811a3e3648c3c8a7735146ce816b1ae903ce084864301e5035614580d5207113c6198910f0cb909e666c8d0f0ef5062e0c58f5e84a70cc4422418b9cda0c2a031c06309e205b413c4085810a032c0c58253015d14d629a853b0b61132600183610991194e2af86528d1b344c6c68d9f068e37ea1b8c3710f351a2627e824e8d0f) (ReplayFast.packedGroup 6 0x2d4c4f08af109da0f440c5821b0ab61d5412e8b6a81f72cc459d89d315c605742ef86ac814f026c31780fb014e1e9c09040a796ba222c5a980a703162daa07dc09b164a1e9c07d41218c5e03ec2b781030242057431283d105de0de413589ea824327d4583821b04e60352081cb5d16a627845788433210d03ee59d8b2515c6109c4e940cd810e00cc06680fb020605140aa8f130c0e04844f18d2915e505562bc866103c62dda0a2c09b0c5e2c9c59690ef03162b6c59583bb1391040e13a8b1a81f700cc04380cd0c1e03ec081842f04a615e404d83311ebe1f0c3e087bf0e721d6c37c86e5028a374c4f8855f036a1abc22a414586623d7c3e0875b0e861ce40a28f13085e026c3178b030abe17bc22f840b088a0e2c0c586af0ac90516307862f0cc23e4c3e087bf08be1d0c77a8ebf09da0e2c0c58b94820715e40818f1306623d7c3e187bf1dea1be427686e513ae374c57341038af219840f18b5881f7026c07d855f0b0219848778d4906621d5c4e58add01220cfc67840fb86620702066c087006615b407d8103019a051423b8230828b0b342d941218862094a066c62f1f261f0c3df87c70dbe3bd437c867709da0cc42cb80cd032d040e07d856d04ea3e4c19881e3024103ee2b6810301f503fe2af86610c9903560f88438810f00cc043905b01aa2cc45a98b7b15023bb40e68625020e1d4c39c86f1088e186407f40d5850a05140aa815d0c4a1d4c3ac86f10e861adc79d80d508160e141c58dad151d05561548a8a810f021c0aa82750b76189415ec6750f8a185213ac57904e9021e01980870c1e0b0c171842f05ca094c15e42e5950e0cc4330833f0646389a171ca6314e615e40f142c390b20b0a164c45f1b062fe48298caa85870a2c161843f0662136c4eb42c3887e2c7215ec45114cd021e04382bd16622d4c5bd856f02ba18941e8837913d50af614281450ade0aa4545815d0c4a0f441bc89b285530a2c17a831d0ad10a1653c8b5d05522c92138c36b0b5a0af2043c56d04e2021c13a81e30b7509d60f18b48810f15b404383fd08be1ebc71887bf0df20c8c13a810b01fa171c13c40878c1e15b404384ed0cea1f141988ecc810f15b45398331051635a43768709010d09e61d18a8284eb15b423b83fd04f226b413a8a5e84f3041c70c87ae84eb1ebc75c8eda84e315b40aa81038c1e0ff40814155963629940aa8b2684d7029c0c589fe84a32a040d38b80848f2a2c4fa81a7172508c611881e382ba078a118c56d13c616cc198821b04e6153c1b985670b8208a6876859501160f2478c40fb93922c9c10d80fa832f27bc0c5cdad071a0d6c24a41038ada272c10d917d0662421436c8ecd1cda165a05cc40f092d00ce01980b9020628945208a31018618940ae87550ea61d6436f86f10d6e3cec06a8a071e2626942628a188207040c0c582cd06620b8a0c5ca3d1466287c19886610c1e15e47af87c30f7e1be429386e5140a3c4c50a8dd3133d040e50d8a2904a2289a05cc033043e02e408180c3031611dc78a8145065e0db41148a8a828b2cc40a28b3a8317040c0cb82c3089a062c4fa4229820e17f417a8230832f0bfc571414594de182c0e64103964a2d4c5ae84ed0eb23cec13a8b5c8173087c0198335017211dc11481031f9e3c547e185d3028a0db419a85bb0c1e3d7c138802f0f861f045418771032e381454241458c0e05140ae802f14e5040e2bd8335043e198430390430f7e3bd4123862502062dda123c39d16b108a623b8335038219843298f15064507065968757166d055630381cc81730cd410f80b902aa0db40818af319ba156c4f1418b8ef6156c16486d882ab02e42bd8335043e09ac12387570cb21b643bd89ca81730cd410f80b902aa2b945a483cb02ba0a1423a4155866a183c3ab8ae704f2275a081c5ef0c0e0cd4217818b08be3d7c0ac81550f821efc39c87430e16048c0e0840b00e23bc41488103071208a2135cb2707da2b6a0a2c33506163cec3e38e3281730cd458e80b91635030e33088e8806709bc01980c3028a28e45208a310c160734503809b0f4d05162b3826b02ba09bc303839d0a5a0512135ca291466287c22f8f931c621f0451d81d58e721d6c0a7c5ff0d5d030e0a7826b03aa0cbc3d384150136030a0eacb2503aa2d4a135cb5d0f4e105404d8a8a829f09ac0a78335043e421432c86d90e6a344434d87bf0df209b41a6859702d6048c4f1426b8c0e39fc19a8d1102431f0c3df87c70dbe1be433b859713ad00ce0198121144a28e450c8a41081e41743a289a4824309bc172812104d6096c6b2426b943e1d741e5840f0c2a126451d4121943628a451383cb1e6900ce1378121006507c677e8eda82430cd410f826f04da421432c834d0e6a1dfc0f8854d19ba43b41358595163a048459341f18612053c57981f10d3509ae0ae83cd04d60c3a184cae7029f057434d40338586153413682ff081e0b243bf859309de0b24391821f029e0d847d18033089a0af45c9403396ba00cc5b242ff9676113459242e5942a0ff450942e3943a1d5c50f42a393a61dec57140c3843e0a8c54580c31501021e1988607051617c417a8087076500ce25280328587087c5718b0715fa057421983d10d290aa630582a8854710545374271947a00bc543426b8b7e09c2090c3dd036903ee303839c8173)))) (q (q (q (ReplayFast.packedGroup 6 0x22b408e8299029e089c022833d206e059c4f9814502ba2e7c4568b9b1f261f0c3b1809709de0b4c27e8b90828b27cc5cf8b3916f22c141e581570b022ce42bc8b7903162e5c0a284dc82af2e7c5cd8ac71f25053e5cf8b790c1e28fc66c87c70cee0ccc19d8f0f13e6099c32f81d30f260d346ff82f31f2a0b9c678818f02da35da08ecd67173e2de43078a3f19b21f043ad814f15110156019800900aa04740ab8177116a2dec59d8631031605745cc82d7173905de5bd8157167627d45208267042e2d7481d87b50dbe400c3d9875b0e861ce45ae809b02ee158425d81b50d5e12d45c941778ec629044fa82670ab2189c5ce827f06ae31c472984010815055e14c8b0702ae40dc76b89f5012211e4680415796762c1c1e585570c4e29042be89f50ef6085c36c86df1e021ed42df8fa682ab28e457e877b13d505161c5872b0ee210242e48364823b002402a811d02aa40f431887ad1c9a3e4c44b8145031605745ba82af16ed055658e8871164e17d4307839f143e1a8c0ae8b36823b0024019805508f2047481e87b50f5a1b7c7268f9315e6278c048877b1a0231ac519411d85322c7459385f50c1e0e7c50f80eb1a8640da02ac05515162dec5ae9021020e1ecc39c812280ab00cc02a8008807b0cac01e4055867601541958e271e0e0ccc519405580aa3e4c3df8671023a4084539411d82ae3e4a02ac32b02a900ce004803300aa04740bb8782836306c40c58bac836318ac2ba8262805b00b479741778c6205dc7c681b1146e065e0cb8b7f03163e1a0d8c57903530ccc32e81978f7e3bd47bc8b5082f30ccc7924177853218c459789d102b240dc0a9815b965e36fc2b9818b168105662198e2d14463b7c199821704ce1f0c3df87c70dbe3bd433b834d08da147c11d816d1b7d047602a811d000e017c0998b52829739dc786411d80aa002401986310a5e19b44e480a3143a198c2f5810d0ae6062c595410d853214bc33689c90ed61ed40518a1d206e054c3db86b50ab221bc435886d054e18c40c5815d16562b6c253814b17fe0d640488e4b086a10dc10c821d02ee0674335810c8147181c2ec40558066002402a878305322ce45bc88ad1f261f0c3958771023a198c0ae8b390af22c141e58b79167218c40c58b9707160d9420481d301463db208ecf930f861b9c4f9860f0af228fc1998f650f26074c179833b05ce0ba408e8613172e0c141c5861b08b101561038607001200cc14c805502b215e44f18559112e224c44a86310bb228cc81b81530cc61dac2f587b50f661edc3c787270eb61ad40c58b7502ba2bcc1e580911c963f1c0ad415d8b020a6481b8df1067a0114113800d1f960b5416881b1057602120adc3cb0122392c1f3819f033a0d0c20686210c3e13ec34041599f261efc33890210ed6275a02acb270532026c3078663139617643b585eb143e1ecc19e87390eb601542b986a9166607bc58e4055943e183c7428b34806700240ac80330f060cac0ad8a7f00aa29b20adc32b02b601544f48f071a6e28da0adc32b165e397478381531c5a36fa02ac4331f260f4487b87be80670cac004815902b600cc4d98a6f00aa2a02019c03302b714bc0ad89a706d229920add0010f5a1d3c72e81531dc900ce80087ad0e9e017c6b9803282b30cac0ac89f315122e7c69b8f07147d056610381550af205644d68a7b00a31564307805082b3055c783814482af1efc338900082ab2c9c4e5860f0bb23c1c50f414f85ea06dc5ad41459f263434519412f965a1de45a2412188be15c2075cadd0122272a038c4fd01f900ce0038b52805b169c3bd40219d222e4a004c033005a03ac0048aad15aa2b0c55c80c3159a3de43a987390e86048c0da840b020e0d841c58a57154e026c78983b5153a3ee4567400981d600cc0168009004201c4550811f857a3de207dc5ff205a056a038c02d006603ac00480211f1a18a4554884d109619842f7845f01f611dc7898fc314a608cc083808b0ae2048c16483d507a61cd439f828d051e199c38d86b70d4201c40bc812f023d03ee2af8431152a3ee47978aa503aa1d4a010c009155e3e3454f400995762a8c303862f156210bc564855f0cc203ec23b8fc3087a08cc562845f00122a9c2bf802081f710bc54c85ef08be3e4c3e087390eb6111430e836106d613bc7d18ac481d700cc01680eb155a2b0c55c842f159a3aec3a987390eb606d41b0845f0c1612ec47684ef1f462b3a075c03301d603ec5508aaf04b63de207dc4330c0e15b476f87bf1dea3aec2b68edf0f7e3bd43e0875b0e861ce42198a9f0bde117c0db840b09761de40da891d1e820e941a884f502ae06a2075c033005a03ac55d8aa30ace3e4c3e087390eb62ac422f8e31029e2b12075c02d00662a8c55d856d1f261f0c7b18a9907962ac407580b9158903362a785ed09fa09ec17e40ab8a9e09cc04b846509de234a053d0ff0ef5021e10d821f134500ce016862f0066021c06680a701863c4c07d81210156057431287550eb21b7c35b8f3b031605144f584c515f9051631287591e761adc3a987430eaa1b7c0ae8145098a08844ff414584422c4a055ceed048218b431788af16f627d4583860b04360f2c2ad85ef03162e64253857504ba08fc3bb90f90d661bf439d86d90eda0a4414981b5098a39ac1b2836302b202aa090c62d16ba) (ReplayFast.packedGroup 6 0x15b413980d300e62b6c52c8dbf020e054c69a8481120e12a2039c2730be60244532810700e5034e58d818915b1031e4e789bb138e17cc4e440a38af227c44e089e30796130c7c9409f811a023c04f8b8f150e3a44581409f84e61b2c57f8a5f0d86041c7628d34811f2d645a48ae71db63ae47c9408d93e226b44e080fd13ae278c20785fd020e09c203eca6713962cdc0758b1d020e09cc039cd35120e331202fc2731db6035439182150e9e1a7a025c10316dd012682881031dda012c02b8d730eaa421c7b186df161a29841f980491eb22c4c2488a1880af112c540404b883226cc4f589c501fa041c2078270806b108c119804b231a0e846a54017813e028406989071a92006400b806900ce16e42bf8eef0a2900ce004800d0066397423f8035034a068c0bd817d053a3b0407885370ba6195201ac33b053a3b0429b86550ba644cc2cd918d20be40ba019c48d00be0024006864300660cf482680570012003402f8033006a413489981530c8619842688f2d023a01cc30382f508762a1c5358a7d021a195a039c4890cc23cb4321808d023a0d0c0c7833d0cc23cb421480450c86190431f90d505ce07740d681e1050e3f547fa806900fa0e0c1ef84e0806b0024006805f00660cf43218265209a061c004800d00be00cc826913304ca0cf411386430c8218fc330808d06820d1408e807320be44e405b83991f6613840fe8109090a12240c781931b5202f4285803504be049485981ad059e3f54095838300a6037c390841e806700343218661001209fc019808f0622061c006866104fe190c89984d0811f00cc006866104fe190c00480c704aa12fc392833b033500ce00686610066054c079808f0666099c4f889cf0b06279a047c08f01461a1c51040f3826a144c3438224810b1854219875080670034330827f0c8618fc00480f3097e0cec787819b19163a743928129090a122482f8033010a1a341a383410c36368a08bc09f1ec20282079c0f30e4a0cec787819b015e019408d410984ca190c320863f0cc212240c981090a150436219863c821304942c681ad09c23f5428740d984fe144408b40c79b1e35b40b68ce0810b36546b88d3c80bf0024006800706760a740638085034a068c0bd80f10c26030c02f820716a62dac1e8905d1c8a1dbc6c0408580120034063833b0c86021402bc24b030d00ce02b806700d218e428b84eb00660b72042c009001a031c899831502ca0cec3308643000e19046a38109085204741a084d104fe043409080d91fea42cc042412184fe0a1c17b82111d96429c37b410d800e0432084c6611e5a134400383ad0185031e7878643000e3c3406384a1234e42ec08640c79e1a150c330904d038609fc19d8643000e0954392819b018e0424086411d9a7a36540b88ce4821b030c081805e8213190c32081c481e30bc41759139059d00864fa8a8b160e00845ae40a78ab6085c05340a38a2628d2047c2251479023608483111a8d01562ad84a7042e15dc053403d911e048a019c1e5053d008e5198a7b1a6e278a006c0090c6200cc02a800d00460cf404688eb007a280c04780a302ba2c62051c58117162d1c2ad81b0811f2ebc5a3808f171500f619e80a3175e00f41138b1914060cac18d80911cc1028e5c58b47067a023e30583d1086641340a984730eaa1d4c3b887431c8a022c5d6408d8046002402a800d011a18c40478197165d023e14c903702a610cc33d8299206e054c318815a811b008c6b3800881170a741244023801a0154019802317162d1c0458d73168e29441e884330c561d543a98743140600b41aa8b19174e108c2728bad0716102c5b8408b80462d1c5d78a510afa2e2c315826d140609fc2a7821718e21b22025c4231e1e3c3429e90bb1f2a3c6a011ce2d00462cbc0d48a36804738b430180228063041c090402382b22742006c055001200c40258023001a0a6481b8b3113d6054c1e8855908e1003614c903702a60034099887510f2274c0458b45011a19d43db903b164902362198dd51a720f247e58ae28117156421982730ed61ed43d687b70f721b7c3b1874f0d6a19dc6ea8d390a5a14940c8823b1dd616540fc808d075e3ab40ce8173026e0d3a011c0090cda14bc14c903702a618c44e485590ed61ed43d687630e9e022c09785eb021a14940118b1a8117025c0c584f51655012e0048d670063015401980090062026c025808b07a2028c51c89eb0afa099c10b85590ed60afc3da8b810dbe023c0de8b8718e21c1413f40a38266022e4e9876b144a2cc44e9821704ce156404d87b50f661eb436f87630e721d3c11d90030546022c0d980a3168a108c2b080f10792150c0a540f187f20d840da8b248147049c6f784ef01e22cfa025c66d0a5e287405189c8806301543158033023a012c0988a81166228e41e8857d13d615647388267042e1ed404780310dbe2e1c5c08e8b02a904c6098813314dd04c623782f520021ecc3ad81b71649012e004803300aa04740258a81166228e45c4854b21521ed40988215037a0cac6474131a1521eb43a7869f16a5012e0258a6f041e2a42025c46f0bee21d443c8a25168a09bc025826d026242a43dc86770f5a1d3c3d9875b075e182c17a8e550a0a0d3c231819f1e7a3ab208ec0550cda14bc5328a1d0bee1e9202ac033001218c402a8b3916f2)) (q (ReplayFast.packedGroup 6 0x2c201bc5ab007900161ed804b00b2000c1b08539095614cc25685b70a1e0804659803700e60b6c03b8005007222f40968c5a800b12b425585390a6616dc2878201000a000c01580530e42107c6544073895a12ac28784af001a0e6c89080a912ed01ae00184ab1252248c1b5891e80bf000c1b084ab095a0634192403380be000c1b084ab0065018e0018c3d194a309c5e683e3019100de2ee85e30bc212ac2eb820b057600da02fc00306c214cc258820b057100160028c39018a30c202ecc87191a0ab45f8404f80060d848a1804e80b3000c1d383a91945012e8ab9160807b179425584b1041a02c201acc27179a05bc5fd4033831a2acc07e403180b601641dc4025988230040b581711856092c5e840238b3a1512010d10d1879007e17390d503d100767658fa30392007c1bd40179d960dfa00ac5671dad004e27a84fd148500460068033002a3b740048e8f0022005c01040118066005476e8e8f00120044009855f0c9e176c116801d0046299452e8a710af227da011cf8d14b2298c7dc8a68803b00746764013801200cc00a80111dba10ec0468013004629f453286cb14b9008e79a818907a22962008c033002a3b7474780090062157c32785db045a004c008802319da024456d811f15c9008e579803d0045004630780111f1a10cc03980348023183c011804b0af2004480886568027009400940318066005476e8e8f001202340128031020e351488980d9226a385a02bc60705ea0a2c1988d6921610156727817880930ccc0bc8e4f208500b6305850d1f7e188a013c6290af6085c781401d94be02444d6401b8866179a00ac00d006600547e1800900360074016804900aa03fc2f4811f004e1cf453240278b0e10c4307845f142e044c723875f0e6a1e6c01381070906121c0db8a691066390c6de82450701015608f8055165a29940d38b2880ab10c43078a170e6a1dfc091810714d629a427e8096809300b47e18607006203fc2ed85e9006a3e345388b4b05ea34dc5bf8f27144e1f047378b4c806b181c5318b1f05ea34dc3238f27143613bc8538b208063181c01883d10af22dfc3e187bf1ec61d8c77a803514ea29dc0668a70806b11b42198ffb0d7a2d2a018cb2314c6069c58f402d9f8603f40168025006a00c41e885791e6a279c2cc89aa8063273c1d189c8804b009402f402d8bda271c4ea89a90af20bd41ca818909de13f427989bd13ba388c4ed401d9f86004c011802d003a00d406a803104f229ea018c0d504e6041c6ab80d91c1d00760098023003a00c45798a7b007b3a445b940318e7a297c54180910ce6088c117805c803b007489a9133022e13fa016c0231666299c59381bb0bda0bd408381b7085a0ada011ca73163a2d5469b85f10af20bd451483951e4e13bc8538b56802726b44e589d70026278a00dc009001a00cc00a8fc30046005c00d8035014600b41288b88805b00b46b987530e721d6c01e8011151a182c22f88ec805b2dbc53c81a716c9006e01889d2802f005c00d804900aa3bb40168056809327ac4f089c51f7203f2011c021048e00d45ce401d813e01f200dc0210092005e59f8a6f15c6274c7488b24802b0034004803308ee192c3248015002e006c00e86290af2008c1e880251f1a18543df8ef51d763c747bc85cb02a62b94053904d144d00962bc8f8d0049008e031806b00f6008c5798a7b008a02440838119198901ee307845f1f261f0c3e087270e721d6c3578e5514be2a0c1e5808280d715e45398ae71a6e0bd42f8809114520e545e887a109de11f429a4063935a275c37489e2803b006c031862b07a200c402a8eed005a2a0457e8057020e0244757833b02a641341158a391dde15f4053801d02322eca016cd730ea61ce43a1860b0246102c083838b14c22a3c016833b053a0924503405595e22d4c02a860b20ba35cc016875314621d0c19e808a80630f4482d89eb13c200c44d94063a0b627d45458b7b160e2d74010845f020e0bd482e83cb0122156c223873b0e7e1c9c37a83e906c203ea00dc01b0096017c031806b15b62994048810705ea339c8898cc480d710c4307806b14b201ce08383fb024501ae30783cd1a4e1d543a987270e721d6c041845f0d5e3954534406394c6181c58d8ad91a6e10cc1e68a1b08da3cd419e87530ae61d0c0458b2080bf26ec4e389a713920f342f880308097299c58e86e9164d006e59d8a6f16622b8c4e98b25020e02440918eaf053a1cec0a990370dbe0a8c5124015801a11dc0048033011a00541e8801b0af23cd4012811f169e1b2c5724025937e27dc4ea401b8096012400d80251712017c57e40259ae61d4c39c875b007a017c1e38a6080370f444f589c5140235cc2b780b90ea90056004800d006611dc04686490c9618c404780a300e644d489980d9022e046c08c911300da01ac032812b003a006c00a804501da10ac057837b07263bbc0e782a1017a19e417080250a3207cc03d80630839028e5378b310dd22c92047c0c713a50236069808d0146023c06a86cb14be004c57940d5950e2ddc009c60708be004c72a40a3973a1b2c583408d93ea028c04640d393962cdc58e8b2700fa09cc22f905301b2382a02ac3d10c562bc45a98b6b0ab615d402a8a31067a16041314073818e01cc5918ffb14d62b7c0168107012228847748eae80e7) (ReplayFast.packedGroup 6 0x26fc134894704fe014c6fc4041807200f457d891b007f00444a3403d8c6600344a340398012251a01bd0ef08ee108c78d85ff046608142dc857f05820efc00c851500ce3a72018c55f0c5e43bc23b8f1b0bfe00dc119402d894a13f43ba402b802200241fb800c80370f4400d4023832206cc05d4021867603da009c01309e613f452440138026291200ec47b000500564cb897712d624344c04003800600c423b8015003a26144a489570af2008449c860706623b343e188fb0a46374a010c6290cc2255c4b283f7124e25c4217860f08be32c415588e4803b00c400a801107ee002200ac003006211dc00a8985003a008a00fc4ef214e25fa00ec96508ee25244c0833b12e223ec217845f02ea25f42b18273003a190c78381df04fe0ccc6fd401d922638d46dc8e0b06863cb470f4015800600c423b800900220a5c19d832119160a9418b8fad063205fc11a827f038e00546c481412292007a00ac225066d000e00a803108ee000c00e8021005600b40e5803e805b24dc7c68932804325444b785ef12c225ec3058fb908be263437584a30bfe0d841c583b5132500760018015006211dc00e802d0042253c0e5893c804300c423b8015005a00fc2b6803108ee00541e68f3500420d7c47c402d92d625141c88962803b000c00a8031000a25bc23b8951132e04444c68e8f064625bc3178905132e09cc2f7897b08be10947058993031609fa001c015006211dc0018643000a3974783860702a6077c2bd8dbf19b2251c0568962800700540188477007a0fdc0018607003a251448f894708620bd450b8dea803b181c1fb855f0056349c3a986750eb61f1466c81df008a413478380350c920d7401c8613003a0bd408f81b712a90076798892a800711dc1fb895112de24bc4bd8eed120a117c7158649003a26340dd8002803b24bc17a896f08be17f42af8e1f227245dc00e84ef0a12264c0168960807b00540188477007a25444a2803f823e250a01ec03d0c5600fc303804112d624b47fd89771a4e117c3a98cb10555010630383cd0ada3cd44dc8962807f265c4b7892f12f6241417a845f121d0056004801100620fdc1908df108fe005201ec33b1bb5005619089132082005413f91491c2d008e4a4898112720d7c47d40158a76005403040018002008a01cc001062500de0008080806b00043d0403380021682018c00d0062260c4b2898520421eb472689571f2625c2018c00d006225b44cc811f12bd00c60068031204614bc4a94031801a25bc81e87ad0e9e3de44b0402b92a63e344b14021927a15b40104025a09a1e7a010c9391262062449b400b8ada15e44ae4005800e25ba001c5f907c10006010800500060d840008cb50062002c24584ce801700140058bcd004a00146448213224500960028cad0042000c5fd8441004a0f8c08a8ca480170084067803300150006002800306c200ac01c84cf000100ae25684ab0a1e008424f849d078a0612000c4ad0956143c2c38021000a000c65683a900662f3401c8ca507c602fc20f87310e5e1c4c7a8802b000246645fd8075028e309a015c005095a12ac2878033000632b41d48021005600d4862913501ce30441628c8904260b1c63e81f7189d00d60028cad00062fec01a8441027200da01cc07f004100de25684af098e00146568021000632741a8815102f60df2019c0210a7214cc4838daa80430014010843d091200840198005090a10f2019c0050042175c07f800500060d8426784ad0956143c6528cb5001600cc1f18339179900ce25684ab035e2c2c2798b0e80430084018c005090a32da012c4ab095a2baa010c02509120374010803100d201b4002800306c2133c61e8cad027a00cc84c804f00c500ce002800317f6110401b40318bba17942f084ad0bae0e5a010c021000a000c1b084cf195a0ea4255814118220df4019800d006100ce04a8ae516962d446858b488043000c0028cad0066037429c853317f6110401c85b5000a3274652800306c2133c01b80cb01a22f8c010840512a500e60028cad00062fec2208361099e0fbc01bc4ad006e25144b2896d0ad625a201bc0050d1e424401040338cc60092005c4ad0956143c0028003195a32d45fd8441001500c64b9836b128d009665b800588fa0014018847f08f6016c0c280250402010c0208a2b00bd00960188043007e12ac256889b117e233427980a8800b11f423d8004801712ac256877d00790016240847f000a002c48480388017001401b804b031e001423b8037006628ac005802500b20a9c00183611882300442d810e80b301ac54d85390a6644bc2d88f2c806714cc29c84ab0065012e025819502520222025c5d7013a012c2ee85e30bca178407c85330bae193c2a085e500b20c8c0cc831e80b3080c2ee85e50412095c178403788ee14e429983391dae241c050806900ce0ee42da80370c8611ac02e4037920e00dc02585330bae193c050806500ce0c04029c321001100ce25685b7006e143c019400589020012025c0030a7212ac29984ad0b6e143c8908201195e2ff4220896a800b001423f8c90807b12ac2568b60800b11fc00284c908f1001600282130073050432280378a7212ac29984ad0b6e143c65940058a7212ac29984ad08f2001412580ef0b6e143c1008072800b14e42f280051456034401b89170982))) (q (q (ReplayFast.packedGroup 6 0x5a02bd0a706a500e62c38663009e13d4277854f0ada429c38c89908067153c139816900ce1dfa00cd0a71299005e00b893b06be018c4a540178c0e153c139801705e60bd4494829d064203dc12c8377065a0504249852905da184c4c340178c0e153c139856d002e24a42f88d370f321e7c27784d6802f181c2b6845701ee159c196894b1d9a1f0c3b18ea512b1000648385671f2a0f6400c80d11fd600cc000801707e900964c68025130900c64bd803112ee015c01c893680b715ec3cf405792f224dc47c8559001e0ca42d7857312ea24dc1988523052a00c44bb86070bd618ec2e88467101e429c3d98289124a25cc27783ea8073255402b805b007234a447c405b813643ba02bc92510b2258a026c4ef09ea429c4ba4031805225e449b838f11f100a649b88f906be00e42b3847700b9009600880251332154403981eb12c100960148587018600440148025125e0bd4259803100b6241401b85810df606ec762827d1e5616746e6402980d600444cb81a712090096042806b0bf612cc252862b004a00a4218804d10d221944e28a9d0aaa06ec145821b01d201d40448f8b050608f40fe807d00ae024c082868b056a075c36986f30dda057c7b18e890d0a12f43c383670cd21a0c121808c81130a2c0dd84310bf61b7437883c30c2e0ac203ec0e904360a2c0dd8555086217ec33f866f0d161b3c03e8101011208f436e86d90e3a0f0c744830d02c216a404684bd03560d9c332408d89aa076a044c0e900ae024a03ec21b051606ec2aa85fb03ae0b7c0b0809280eb10c41d883ab00f9015e03a83d500ad01362598025005201ac0268011120901360dd8f8e804b01ac008896f12a224140dd804d03da1da40a986e318c20092042c073016600444a8406b802224ba032c43106d60a0409c844480af10c410d828b07fe0c32029c2f511dd012e4938d3711f5010e48f8d3711e500ee021808d0096014c0448043064237c451683330076054c1598b4e80a70fdc021c04b00a600ec03980111246258c47b8d3703be010c1e4904d02a602144a94053802225aa028c3db00ad012e029807300a600442b6804b11ee248c2a680510c0e34dc17a85f103be01ac3cc405380a600ec0328b6500960f347c48b4a811b410423f80f480a7014c044c07301360c841658088811713f4139854903ea06cc13082f306921c3c3b187671d61022657889e112de138c048801d19d5014e029803a81070c8414c83ea80a717b4025839109fa1524252856d0f5e38c40708fa10f860ea409f8f630ec60d6423484b90b1e05a4029874b082e08bc3fd9172810317bc2f885ed14e9013e2c38273009d01fe17a892680fb17e404c844480f70b641bb406f8bda13f42a486070f861f047b187630eb60f0c28d84b91d4205a4476863508660ea40dc806e80af012c02b8073802225ba035c4ef09ea093202bc04b005625bc04d800906420b2a025c02b08ee012c7e18f130ace015c139805d002201cc0358a5480af00ac0258f1300ad012e015804b00ee11dc2b3805d001224d203bc00911ed01ae03582a7002234443df86f905ea17c40c184f509de25a4853879f0f0a24d2035c2a70662004449a404b88ee159c22b804b00d60044039c4770ace115c49185f105ea181c2b685070f3213f44b3406b84e611dc2b3845700ad012e23b856708ae012c028c27300ad012e23b856708ae012c3e180111b42258a025c4770ace115c085856d00ae012c3b18023042a153c2b68465002225a40e8879e809715b4025805080af004447b4051866615b43e1865c805700ac578805115de01ac5088057152e26f46338d3715d2019452d406b80a22bbc02b8a97028601aa015caed00562512028cae500a219b45784057860600244a2402f8bda181c198828b05ea015c2c48c65005e35a4039813d0e121e6c0dc8349157a0304280827680d700444a24051807601ac028832880770144035832300a22ac45ae89d70076026c7898ae706be2d6400e80fe80772d74035864300a22ac419889d70c7e220403b87c30f7e1f1c36f87630df219dc01d80ff16b101ae4eb8b5d00d62d6c00e805115620cc403d8b5906be018c573407b803a01ac5ad810b16aa0144558855f0caa319404d8a7280d7014455889d716ba01ac2d740778c0e01ac766405192ca01445148b5d0c0e01dc5ad85d913ad01de5ae860700a228a466c87c30dbe004404d807713ae1dec1658ae680ef25940088321001901465ae8965002237c419089d716b601ac0288b4880e70a2c19884e71ee901b62e185bd21d501ae2bc8b1c80d313bc853879e80cf39343d740658642036c23f8e8e80c7159c02e400f8ab2003c3cf406184ce240202fc26d0f3d0076240801c80bb15b42a78273043645f41b9877f0451016e2bf80598cc200c2029c1fb03fe1642027c27f0005012e10b8022807715b4198803b1dd50116008879e8007000c705847b1c1d000e0228e0f08ba000a022c4811c1d010e2af8034808315640f5403f81ae0bec1a5403b86be00ea01ec3210021008e2a782730dbe1d8c011403b8ada153c10d837304e63fbc0c883490b2a0d340fb83af027600ea01cc947007a2bec01c866115f22bf40088009064237c45098c670b0a2bd201cc039008200f457d803f0286297201fc2a7007d01064a3804100222be4509803d15f6) (ReplayFast.packedGroup 6 0x3c4b8876b0f5a39347c98956801f0024007876b0f5a393430a8954801f19b4004c00f130a2584020896e8007001419d8031000a000c1138ee102a600e40048905091e25ba001c01300050026004860f002e3fa447b40318062006a00fcf07003d00c600b802a8007161c0014015806a0052017c80f002900962ae8014803f00043cf4015803e000400a401f8002007a007c001001b003447d866d11f100360008904801701546864005804a0014018802d00360cc481887bf1dea35cc0104005801a002c012802f000a0cc4007833f01c500360128905052a01742f5860700c20a2481e87b30f5a1d6c726800d1e121e7c47188fe804b00944a089390c0e3fa449a400d843e0cd42bd865880030004006403380021fa2017c001065100b60008982805700044814029800225e2012c001127d008e0008990804300044af401f8002265200ec0010fd9006e0008998803300044c540138002161c331401180020caa005c00100450026010897a800f3f346ea40018026007400c8011009e001c00480810002002c0014019803a004c00d80090032007c008804f126a259c3ec87dd005e01bc3d7401f8032007c009804f003600743038859141224ca00cc00900260074012801f009e23cc4a5804305ea3c9c3cf8607003213bc32340258026004400d803b003a0024012811f12b10096009804f003600ec1e6801d0aa60dac01287550ea619d47b187270e7206043e28e651d460f9481a80330f5e1f2c1d78503017e047c20e40258036349c01d401d8026002400880248017002c17a839509de0072010c01711f1007e00980108003001c3178477006e0004119401da14e016200dc01b002600444c2401b8012004c008897d0022249c303804b00fe23ec3cf8f27003e191a009c007003a006a004c007003a3f0a003c013000a00240098005007a004c003847f02160084028802901ee0a641968b650056022c4f040298026001c010847f02162d9453c81a713c1008633088e900270084330847f0052042c009860701fa00b44db803f134633643e080451362115c07b82990a62151c1f584ef00d2168a022c607002600843308029005a00fc4d18cd90f821d6c17a89e7036e277201fcf07136d00b633080130042202c403847f0052042c07e86070c5e0cc401789b1052e026c16586551386151c016805f0316093c4488ecc805b026c32a8547052e042c07e84a50c0e106c0438ecd0f86093c1ac8062804311fc014810b0026181c07e850700420a5c34487ae805300b4009847f0c82115c014800911e100a6016866108fe190422b8013005200244804029805a11fc3208457002601dc330802d066215b468887c30dce1efc37c87c70cee01143e0875b0c0e17bc01f847f0c82115c01480090f3e01347538047077a3b1c1a48291016a068417c869d03b100a668887c10eb613d425d800900510116016847f0c82115c00483311a221f0c3b8802d08fe190422b80130c5e062c47f88f51c8a00a2016c0110026198448080218022004c303862911de014c3d788fb11f217c43e084330eb63e84016814d09de03f447f8fa308423b2a009c0130012008402d80130cc2019401084f9008a021c3cf86071d9a1efc37c830705223fbc07285c70f861b9c842917d0f3601b401f86d90a46099c82c8793009201e417c80b503421ae435d86910d561b1c83581631a5206f40648555037e08da022c0130cc201940224021802601943308021008b002449e4021804218bc0c5801300ca19840228009131d01161988f0900260194330800912ee1f043a18661008a102c1c5895c808b19844b5402180260194330847f00220c8c02b87e7127a1f8c085802f1311004e032866108fe004c0108143209a054c00880670922263a010c021008a008469b805680d3184c27481e700f5004e14e80650c0e198423f84d30ae601a413f806b01b6115c19080f70a8e159c1968ecd0f8201c43e186df09a6143c03984f300261dec58540739bee093c1338a4480e3262402c808280d700444968d370f3d01a6032904d02a6050c330801112ee2574343898080cf181c0088057157a26041b8897680cb0194004801680cb198423f806504e6050c13f83211be90196008801680c701c44f840618bd6147202fc4ef214e168a02ec33111e1008e194802280b3261c88f40578022013e4938921125e047c491400180b23b1414d80008037194419080091e2a013c00d88f3002e254200dc04f00361942027c09b0c9a157c001865106423c54317894f120226041e6893d132e0cc4221818b131d000e13f8003009b1e7c02f8060806717e4032402d8e3a0522011c01d1c5d006e011856f00661534026802d0f5e1f0c3b1858f09ea1ebc3e18763002e006c47f402d879615bc2a680051f862414316821b005a2632026c023006601344a080051f860c84482898d034e24ba026c56f0a9a005c3d787c30ec62b44752858f0f3e099427a88f1016e23fa01cc8fb002e2612011c02312c100ce2078023081e2582011c01711e9006e2c7835700d1005e019803909fa181c2b6801b0f3e013c66c8217003a01743e18023002d006e27784d7007213d427786070a9e09cc2b68ecb0366006c02b8ecd0f861b7c3b18239043602aa00dc4ef09ea41348538153009a25fc00d895a80bb00e427e801d0216)) (q (ReplayFast.packedGroup 2 0xf24003400b801200b4219801b0c1e00ac019801d0af60ccc1338cd90f861f043e386e70e8619dc30080210b3e02941a4800b089e0be489d917b08c23c7a007c00d001200b414c8021001200ac2aa84a50036183c1e88f93004e1efc3cf8ef51cee40da006c0090036004401680290d8a007a004c00d0012) (ReplayFast.packedGroup 1 0x4002800900520024016801b001a0a64001800f00320094005879f206e00bc00a81530046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27796 : (runProg 6 (evenMask 217) (s27796,get4 s27796 0) p27796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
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
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4166 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),(R (R Z5189 u86 86) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1978,(R Z6166 u64 64),Z1978,Z1978⟩,⟨(R u121 Z2979 121),(R Z7663 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4559 u106 106) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u86 86),(R (R Z5389 u107 107) u127 127),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z6530 u64 64),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3355⟩,⟨⟨Z450,(R (R Z4764 u78 78) u86 86),Z450,Z450⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5682 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u60 Z2680 60),(R (R Z6880 u46 46) u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3596⟩,⟨⟨(R u79 Z736 79),(R (R Z4879 u78 78) u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1763 u106 106),(R (R Z5806 u107 107) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2836 117),(R Z7388 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4218 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),(R Z5264 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u112 Z2067 112),Z6266,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7728 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4618 u107 107) u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5533 u103 103) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2500 112),(R Z6650 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3424⟩,⟨⟨(R Z515 u15 15),(R (R Z4788 u78 78) u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1533,(R (R Z5712 u103 103) u106 106),Z1533,Z1533⟩,⟨(R u53 Z2725 53),(R Z7081 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5067 u86 86),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u4 Z1825 4),(R Z5856 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2895,(R Z7457 u46 46),Z2895,Z2895⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4309 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R (R Z5291 u109 109) u127 127),Z1129,Z1129⟩,⟨Z2151,(R Z6346 u64 64),Z2151,Z2151⟩,⟨Z3199,(R Z7838 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z351 4),Z4686,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z5557 u107 107),Z1328,Z1328⟩,⟨Z2600,(R Z6738 u30 30),Z2600,Z2600⟩,Z3477⟩,⟨⟨(R u68 Z574 68),(R (R Z4825 u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z5745 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2748 117),(R Z7128 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3716⟩,⟨⟨Z890,(R (R Z5130 u86 86) u109 109),Z890,Z890⟩,⟨(R u68 Z1862 68),Z5982,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z7502 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4494,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R Z5362 u127 127),Z1180,Z1180⟩,⟨(R u60 Z2250 60),(R Z6453 u30 30),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u1 Z398 1),(R Z4719 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),(R Z5661 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2647,(R Z6825 u46 46),Z2647,Z2647⟩,Z3533⟩,⟨⟨Z619,(R (R (R Z4858 u78 78) u103 103) u127 127),Z619,Z619⟩,⟨Z1712,(R Z5775 u106 106),Z1712,Z1712⟩,⟨(R u117 Z2782 117),(R Z7297 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3776⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,Z6082,Z1931,Z1931⟩,⟨(R u121 Z2939 121),(R Z7633 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4174 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z5227 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2003 u47 47),Z6182,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7678 u46 46),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z225,(R Z4582 u106 106),Z225,Z225⟩,⟨Z1235,(R Z5395 u109 109),Z1235,Z1235⟩,⟨(R u112 (R u111 Z2488 111) 112),(R (R Z6554 u30 30) u46 46),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3373⟩,⟨⟨Z461,(R Z4770 u78 78),Z461,Z461⟩,⟨(R Z1470 u30 30),Z5693,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2693,(R Z6945 u64 64),Z2693,Z2693⟩,Z3614⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4890 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1776,(R (R Z5813 u107 107) u127 127),Z1776,Z1776⟩,⟨Z2869,(R Z7424 u30 30),Z2869,Z2869⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4246,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5269 u106 106) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2076 112),Z6286,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7753 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4630 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1290,(R Z5538 u103 103),Z1290,Z1290⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3430⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4793 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5719 u103 103) u107 107),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u53 Z2731 53),Z7086,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3677⟩,⟨⟨(R u1 Z819 1),(R (R Z5078 u86 86) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1833 4),Z5864,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2901,Z7468,Z2901,Z2901⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4374,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5303,Z1151,Z1151⟩,⟨Z2160,(R Z6362 u30 30),Z2160,Z2160⟩,Z3203⟩,⟨⟨(R u68 Z365 68),(R Z4692 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1333,(R Z5562 u109 109),Z1333,Z1333⟩,⟨Z2607,(R Z6775 u46 46),Z2607,Z2607⟩,Z3491⟩,⟨⟨(R u68 Z586 68),(R (R Z4841 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5753 u106 106) u107 107) u109 109),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2754 53),Z7143,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3725⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5139 u86 86) u103 103) u107 107),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u57 Z2922 57),Z7513,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3907⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4511 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R Z5367 u103 103),Z1186,Z1186⟩,⟨(R Z2264 u48 48),Z6470,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),(R Z4731 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1389 91),(R Z5666 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2661,(R Z6839 u30 30),Z2661,Z2661⟩,Z3550⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4863 u78 78) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1726,(R Z5781 u106 106),Z1726,Z1726⟩,⟨Z2806,(R Z7328 u46 46),Z2806,Z2806⟩,Z3783⟩,⟨⟨Z966,(R (R Z5163 u86 86) u107 107),Z966,Z966⟩,⟨(R Z1949 u46 46),Z6106,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,(R Z7642 u64 64),Z2946,Z2946⟩,(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4186 u86 86) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5248 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2036,(R Z6218 u46 46),Z2036,Z2036⟩,⟨(R u57 Z3013 57),(R Z7687 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z248,(R (R Z4588 u106 106) u127 127),Z248,Z248⟩,⟨(R u57 Z1253 57),(R Z5414 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2492 112),(R (R Z6566 u30 30) u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3382⟩,⟨⟨Z469,(R (R Z4775 u78 78) u107 107),Z469,Z469⟩,⟨Z1476,Z5700,Z1476,Z1476⟩,⟨(R Z2714 u124 124),(R Z6991 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3619⟩,⟨⟨(R u79 Z745 79),(R Z4896 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R Z5826 u109 109),Z1789,Z1789⟩,⟨(R Z2881 u64 64),(R Z7433 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4266,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R (R Z5276 u106 106) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6302,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7768 u30 30) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z334,(R (R Z4646 u109 109) u127 127),Z334,Z334⟩,⟨(R Z1310 u30 30),(R (R Z5543 u106 106) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6685 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3454⟩,⟨⟨(R u4 Z554 4),(R Z4814 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1557 32),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u117 Z2737 117),(R Z7108 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3691⟩,⟨⟨Z859,(R Z5084 u86 86),Z859,Z859⟩,⟨(R u4 Z1838 4),Z5954,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2906,Z7477,Z2906,Z2906⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4398,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1160,(R Z5312 u127 127),Z1160,Z1160⟩,⟨Z2198,Z6394,Z2198,Z2198⟩,Z3207⟩,⟨⟨(R u68 Z372 68),Z4702,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,(R Z5580 u127 127),Z1337,Z1337⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,Z3500⟩,⟨⟨(R u68 Z592 68),(R (R Z4848 u78 78) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R (R Z5759 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),(R Z7163 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3735⟩,⟨⟨(R Z916 u86 86),(R (R Z5146 u86 86) u103 103),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1885 53),(R Z6026 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R Z7556 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4524 u103 103) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1196 32),(R (R Z5373 u106 106) u107 107),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6489 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3331⟩,⟨⟨(R u65 Z427 65),(R (R Z4754 u78 78) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1393 91),(R (R Z5671 u106 106) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2667,(R Z6855 u64 64),Z2667,Z2667⟩,Z3566⟩,⟨⟨Z663,(R (R (R Z4868 u78 78) u107 107) u109 109),Z663,Z663⟩,⟨Z1736,(R (R Z5788 u106 106) u127 127),Z1736,Z1736⟩,⟨(R u53 Z2810 53),(R Z7349 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3789⟩,⟨⟨(R u4 Z978 4),(R (R Z5168 u86 86) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R Z6130 u30 30),Z1965,Z1965⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7646 u30 30),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4198,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R Z5257 u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2052 u48 48),Z6238,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u60 Z3062 60),Z7700,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z258,(R Z4598 u107 107),Z258,Z258⟩,⟨(R u121 Z1268 121),(R Z5524 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2496 112),Z6630,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3413⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4780 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1496,(R Z5707 u127 127),Z1496,Z1496⟩,⟨(R Z2718 u124 124),(R Z7064 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3635⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4903 u78 78) u127 127),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5831 u109 109) u127 127),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2885 u64 64),(R Z7448 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4290,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5284 u107 107) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6326,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7801,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4676,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R (R Z5550 u106 106) u127 127),Z1316,Z1316⟩,⟨Z2582,(R Z6710 u64 64),Z2582,Z2582⟩,Z3469⟩,⟨⟨(R u4 Z561 4),(R (R Z4818 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1590 91),(R (R Z5730 u103 103) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 Z2742 117),Z7119,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩,⟨⟨Z879,(R (R Z5114 u86 86) u127 127),Z879,Z879⟩,⟨(R u68 Z1854 68),Z5966,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2910,(R Z7482 u64 64),Z2910,Z2910⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4419 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,(R Z5352 u103 103),Z1176,Z1176⟩,⟨(R Z2214 u47 47),(R Z6434 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4707 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R (R Z5653 u103 103) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2634,(R Z6796 u30 30),Z2634,Z2634⟩,Z3527⟩,⟨⟨Z607,(R (R Z4853 u78 78) u103 103),Z607,Z607⟩,⟨(R u65 Z1698 65),(R (R Z5764 u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),(R Z7184 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3741⟩,⟨⟨(R Z941 u27 27),(R (R Z5151 u86 86) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),Z6046,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2933 121),(R Z7568 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4551 u103 103) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1215,(R (R Z5381 u106 106) u127 127),Z1215,Z1215⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6510,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3341⟩,⟨⟨Z436,(R (R (R Z4759 u78 78) u86 86) u107 107),Z436,Z436⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5676 u107 107),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u60 Z2674 60),(R Z6873 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3591⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4874 u78 78) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1750,(R (R Z5794 u107 107) u109 109),Z1750,Z1750⟩,⟨(R u53 Z2820 53),(R Z7373 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3806⟩,⟨⟨(R u4 Z986 4),(R Z5181 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R Z6153 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2954 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4167 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R (R Z5192 u86 86) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1981,Z6170,Z1981,Z1981⟩,⟨(R u121 Z2981 121),(R Z7666 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4566 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5391 u109 109),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z6538 u30 30),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3357⟩,⟨⟨Z453,(R (R Z4766 u78 78) u86 86),Z453,Z453⟩,⟨Z1447,(R Z5683 u109 109),Z1447,Z1447⟩,⟨(R u60 Z2681 60),(R Z6883 u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3609⟩,⟨⟨(R u79 Z737 79),(R (R Z4881 u78 78) u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1764 u106 106),(R Z5807 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2845 117),(R Z7393 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R Z4222 u109 109),Z35,Z35⟩,⟨(R u53 Z1043 53),(R Z5266 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 Z2070 112),Z6270,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u60 Z3076 60),(R (R Z7729 u46 46) u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z281,(R (R Z4619 u107 107) u127 127),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5534 u103 103) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2506 112),Z6654,(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3425⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4789 u78 78) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5713 u103 103) u106 106),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u53 Z2726 53),Z7083,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5069 u86 86),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u4 Z1827 4),Z5858,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2896,Z7459,Z2896,Z2896⟩,Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4310 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z3200,(R (R Z7839 u46 46) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z352 4),(R Z4689 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R (R Z5558 u107 107) u127 127),Z1329,Z1329⟩,⟨Z2601,(R Z6744 u46 46),Z2601,Z2601⟩,Z3481⟩,⟨⟨(R u68 Z577 68),(R (R Z4838 u78 78) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1612 32),(R (R Z5746 u103 103) u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2751 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩,⟨⟨Z894,(R Z5134 u86 86),Z894,Z894⟩,⟨(R u68 Z1863 68),Z5986,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),(R Z7508 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4506,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,(R (R Z5363 u103 103) u106 106),Z1181,Z1181⟩,⟨(R u60 Z2252 60),(R Z6454 u30 30),(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R u1 Z402 1),(R Z4720 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1385 91),(R (R Z5662 u103 103) u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2648,(R Z6828 u64 64),Z2648,Z2648⟩,Z3534⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4859 u78 78) u106 106) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1717,(R Z5777 u106 106),Z1717,Z1717⟩,⟨(R u117 Z2784 117),(R Z7303 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3778⟩,⟨⟨Z956,(R (R (R Z5157 u86 86) u107 107) u109 109),Z956,Z956⟩,⟨Z1937,(R Z6086 u46 46),Z1937,Z1937⟩,⟨(R u121 Z2942 121),Z7638,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4033 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4175 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),Z5231,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7681 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z228,(R (R Z4585 u106 106) u127 127),Z228,Z228⟩,⟨(R u57 Z1242 57),(R (R Z5396 u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R (R Z6556 u30 30) u46 46),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3375⟩,⟨⟨Z462,(R Z4772 u78 78),Z462,Z462⟩,⟨(R Z1471 u30 30),Z5694,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2696,(R Z6970 u64 64),Z2696,Z2696⟩,Z3615⟩,⟨⟨(R u79 Z742 79),(R Z4892 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R (R Z5816 u107 107) u127 127),Z1782,Z1782⟩,⟨Z2871,Z7428,Z2871,Z2871⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4250 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5271 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u103 103),(R Z6290 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7762 u30 30) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z310,(R Z4642 u109 109),Z310,Z310⟩,⟨Z1291,(R Z5540 u103 103),Z1291,Z1291⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩,⟨⟨Z546,(R Z4794 u78 78),Z546,Z546⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5720 u103 103) u107 107),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u53 Z2732 53),(R Z7091 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3684⟩,⟨⟨Z833,(R (R Z5079 u86 86) u107 107),Z833,Z833⟩,⟨(R u4 Z1834 4),(R Z5865 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2903,Z7469,Z2903,Z2903⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4377 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z5305,Z1153,Z1153⟩,⟨(R Z2161 u46 46),Z6374,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3204⟩,⟨⟨(R u68 Z366 68),Z4694,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5564 u109 109),Z1334,Z1334⟩,⟨Z2608,(R Z6778 u64 64),Z2608,Z2608⟩,Z3493⟩,⟨⟨(R u68 Z587 68),(R Z4843 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5755 u106 106) u107 107),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2755 53),(R Z7148 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3729⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5140 u86 86) u103 103) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),(R Z7518 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z3979 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4517 u103 103) u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),(R Z5369 u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6477 u46 46),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),(R Z4732 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1390 91),(R Z5667 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2663,(R (R Z6844 u30 30) u46 46),Z2663,Z2663⟩,Z3560⟩,⟨⟨Z653,(R (R Z4864 u78 78) u106 106),Z653,Z653⟩,⟨Z1729,(R (R Z5782 u106 106) u127 127),Z1729,Z1729⟩,⟨(R u53 Z2807 53),(R Z7333 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩,⟨⟨Z970,(R (R (R Z5164 u86 86) u107 107) u127 127),Z970,Z970⟩,⟨(R Z1950 u46 46),Z6110,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7643 u30 30),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4187 u86 86) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z5249 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2040,Z6226,Z2040,Z2040⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7688 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z250,(R (R Z4589 u107 107) u109 109),Z250,Z250⟩,⟨(R u57 Z1254 57),(R Z5417 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2493 112),(R Z6614 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3385⟩,⟨⟨(R Z487 u78 78),(R (R Z4776 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R Z5701 u127 127),Z1479,Z1479⟩,⟨Z2715,(R Z7008 u64 64),Z2715,Z2715⟩,Z3620⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4897 u78 78) u127 127),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5827 u109 109) u127 127),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2882,Z7439,Z2882,Z2882⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4271 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R (R Z5277 u107 107) u109 109),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,(R Z7772 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4647 u109 109) u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),(R Z5545 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2560,(R Z6686 u64 64),Z2560,Z2560⟩,Z3455⟩,⟨⟨(R u4 Z555 4),(R (R Z4815 u78 78) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1562 32),(R (R Z5726 u103 103) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2738 117),(R Z7114 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3696⟩,⟨⟨Z864,(R (R Z5087 u86 86) u127 127),Z864,Z864⟩,⟨(R u68 Z1848 68),Z5957,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2907,(R Z7478 u64 64),Z2907,Z2907⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4406,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,(R Z5329 u103 103),Z1161,Z1161⟩,⟨(R Z2210 u47 47),(R Z6398 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3208⟩,⟨⟨(R u68 Z373 68),Z4703,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5582,Z1338,Z1338⟩,⟨Z2613,(R Z6789 u46 46),Z2613,Z2613⟩,Z3501⟩,⟨⟨Z599,(R (R (R Z4849 u78 78) u103 103) u106 106),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),(R Z7166 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3737⟩,⟨⟨Z917,(R (R (R Z5147 u86 86) u103 103) u127 127),Z917,Z917⟩,⟨(R u53 Z1888 53),Z6030,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2930 121),(R Z7562 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4530 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1197 32),(R (R Z5374 u106 106) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2320 u46 46),(R Z6490 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3333⟩,⟨⟨(R u65 Z428 65),(R (R Z4756 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5672 u107 107) u109 109),Z1394,Z1394⟩,⟨(R u60 Z2668 60),(R Z6859 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3568⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4870 u78 78) u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1738,(R (R Z5790 u107 107) u109 109),Z1738,Z1738⟩,⟨(R u53 Z2817 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3800⟩,⟨⟨(R u4 Z980 4),(R (R Z5170 u86 86) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6142,Z1968,Z1968⟩,⟨(R u57 Z2951 57),(R Z7647 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z5258 u103 103) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2053,Z6246,Z2053,Z2053⟩,⟨(R u60 Z3072 60),(R Z7701 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4608 u107 107),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),Z5530,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2497 112),Z6634,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3417⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4782 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1497,(R (R (R Z5708 u103 103) u106 106) u107 107),Z1497,Z1497⟩,⟨(R u53 Z2721 53),(R Z7067 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩,⟨⟨(R u79 Z752 79),(R (R Z5062 u86 86) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5833 u109 109),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2890,(R (R Z7449 u30 30) u46 46),Z2890,Z2890⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4294,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5286 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2138,Z6330,Z2138,Z2138⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7813 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4678,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,(R (R Z5551 u107 107) u109 109),Z1325,Z1325⟩,⟨Z2584,Z6733,Z2584,Z2584⟩,Z3470⟩,⟨⟨(R u4 Z563 4),(R Z4820 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u117 Z2744 117),Z7123,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3712⟩,⟨⟨Z882,(R (R Z5127 u86 86) u103 103),Z882,Z882⟩,⟨(R u68 Z1857 68),Z5970,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2911,(R Z7484 u46 46),Z2911,Z2911⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4420 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,(R Z5353 u106 106),Z1177,Z1177⟩,⟨(R Z2215 u47 47),Z6442,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z387,Z4714,Z387,Z387⟩,⟨(R u91 Z1375 91),(R (R Z5654 u103 103) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2635,Z6798,Z2635,Z2635⟩,Z3528⟩,⟨⟨Z608,(R (R Z4854 u78 78) u103 103),Z608,Z608⟩,⟨(R u65 Z1700 65),(R (R Z5766 u106 106) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),(R Z7228 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3756⟩,⟨⟨(R Z942 u27 27),(R (R Z5152 u86 86) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1924,Z6054,Z1924,Z1924⟩,⟨(R u121 Z2934 121),(R Z7574 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z4552 u103 103) u127 127),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1218,(R (R Z5382 u107 107) u109 109),Z1218,Z1218⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6514,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3351⟩,⟨⟨Z440,(R (R (R Z4760 u78 78) u86 86) u109 109),Z440,Z440⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5678 u107 107),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 Z2675 60),(R Z6874 u46 46),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3593⟩,⟨⟨(R u79 Z732 79),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1760 u106 106),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2821 53),(R Z7376 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3809⟩,⟨⟨(R u4 Z987 4),(R (R Z5182 u86 86) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z6154 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2955 57),Z7655,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4151 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z5200 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1984,Z6174,Z1984,Z1984⟩,⟨Z2999,(R Z7674 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z212 65),(R Z4570 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1233 u96 96),(R Z5392 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6546 u30 30),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3359⟩,⟨⟨Z456,(R (R (R Z4767 u78 78) u86 86) u127 127),Z456,Z456⟩,⟨Z1459,(R Z5685 u109 109),Z1459,Z1459⟩,⟨(R u60 Z2684 60),Z6902,(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3610⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1765,(R Z5809 u107 107),Z1765,Z1765⟩,⟨(R (R Z2857 u103 103) u127 127),(R (R Z7394 u46 46) u64 64),(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4230,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5267 u103 103) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u112 Z2071 112),Z6274,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7737 u30 30) u46 46),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z291,(R Z4626 u109 109),Z291,Z291⟩,⟨(R u121 Z1280 121),(R Z5536 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3427⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4790 u78 78) u107 107),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5716 u103 103) u106 106) u127 127),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u53 Z2728 53),Z7084,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5072 u86 86) u127 127),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u4 Z1828 4),(R Z5859 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2898,(R Z7464 u46 46),Z2898,Z2898⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4311 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,Z5299,Z1146,Z1146⟩,⟨(R Z2157 u46 46),Z6354,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3201,(R Z7844 u46 46),Z3201,Z3201⟩⟩,⟨⟨(R u4 Z353 4),(R Z4690 u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z5560 u109 109),Z1330,Z1330⟩,⟨Z2602,(R Z6747 u64 64),Z2602,Z2602⟩,Z3488⟩,⟨⟨(R u68 Z581 68),(R (R Z4839 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1614 32),(R (R Z5749 u103 103) u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2752 117),(R (R Z7136 u30 30) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3721⟩,⟨⟨Z899,(R (R Z5137 u86 86) u127 127),Z899,Z899⟩,⟨(R u68 Z1864 68),(R Z5990 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),(R Z7511 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4509 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R Z5364 u103 103) u107 107),Z1182,Z1182⟩,⟨(R u60 Z2256 60),(R Z6455 u30 30),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3317⟩,⟨⟨(R u1 Z404 1),(R Z4729 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1387 91),(R (R Z5663 u106 106) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2649,(R Z6835 u46 46),Z2649,Z2649⟩,Z3536⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1718,(R (R Z5778 u106 106) u127 127),Z1718,Z1718⟩,⟨(R u117 Z2785 117),(R Z7306 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3780⟩,⟨⟨(R u91 Z958 91),(R (R Z5159 u86 86) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1945 u46 46),Z6094,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7639 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4034 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),Z5233,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2031,Z6210,Z2031,Z2031⟩,⟨(R u57 Z3010 57),(R Z7683 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z242,(R (R Z4586 u106 106) u127 127),Z242,Z242⟩,⟨(R u57 Z1244 57),(R Z5407 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z6562 u30 30),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3376⟩,⟨⟨Z464,(R (R Z4773 u78 78) u103 103),Z464,Z464⟩,⟨(R Z1472 u30 30),(R Z5697 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2704,(R Z6972 u30 30),Z2704,Z2704⟩,Z3616⟩,⟨⟨(R u79 Z743 79),(R (R Z4893 u78 78) u127 127),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R Z5823 u109 109),Z1787,Z1787⟩,⟨Z2878,Z7429,Z2878,Z2878⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4252 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5273 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7764 u30 30) u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4644 u109 109),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1296,(R (R Z5541 u103 103) u127 127),Z1296,Z1296⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3451⟩,⟨⟨(R u4 Z548 4),(R Z4795 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5721 u103 103) u107 107),Z1553,Z1553⟩,⟨(R u53 Z2735 53),(R Z7094 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R (R Z5080 u86 86) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z5868 u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2904,Z7474,Z2904,Z2904⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4379 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,Z5308,Z1155,Z1155⟩,⟨(R Z2162 u46 46),Z6382,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3205⟩,⟨⟨(R u68 Z367 68),Z4696,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z5565 u109 109) u127 127),Z1335,Z1335⟩,⟨Z2609,Z6781,Z2609,Z2609⟩,Z3495⟩,⟨⟨(R u68 Z589 68),(R Z4844 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5756 u106 106) u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2756 53),(R Z7151 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3732⟩,⟨⟨Z914,(R (R Z5142 u86 86) u103 103),Z914,Z914⟩,⟨(R u53 Z1879 53),(R Z6014 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2927 57),Z7520,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4519 u103 103) u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R Z5371 u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6478 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3325⟩,⟨⟨(R u65 Z422 65),(R (R Z4751 u78 78) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1391 91),(R Z5668 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2665,(R (R Z6847 u30 30) u64 64),Z2665,Z2665⟩,Z3563⟩,⟨⟨Z654,(R (R Z4866 u78 78) u106 106),Z654,Z654⟩,⟨Z1734,(R Z5784 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2808 53),(R Z7339 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩,⟨⟨(R u4 Z973 4),(R (R Z5166 u86 86) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,Z6114,Z1961,Z1961⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7644 u30 30),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4043 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4188 u86 86) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5250 u109 109),Z1023,Z1023⟩,⟨Z2042,(R Z6230 u64 64),Z2042,Z2042⟩,⟨(R u60 Z3060 60),(R (R Z7693 u30 30) u46 46),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z251,(R (R Z4591 u107 107) u109 109),Z251,Z251⟩,⟨(R Z1256 u27 27),(R Z5521 u103 103),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u112 Z2494 112),(R Z6626 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3386⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4778 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1481,Z5703,Z1481,Z1481⟩,⟨(R Z2716 u124 124),(R (R Z7033 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3632⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4899 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1814 u103 103),(R Z5828 u109 109),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2883 u64 64),(R Z7440 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1095,(R Z5281 u107 107),Z1095,Z1095⟩,⟨(R u57 Z2100 57),(R Z6310 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7790 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4648 u109 109) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1313 u30 30),(R Z5547 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2576,(R Z6694 u46 46),Z2576,Z2576⟩,Z3456⟩,⟨⟨(R u4 Z557 4),(R (R Z4816 u78 78) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,(R (R Z5727 u103 103) u109 109),Z1568,Z1568⟩,⟨(R u117 Z2740 117),(R Z7117 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3707⟩,⟨⟨Z871,(R Z5109 u86 86),Z871,Z871⟩,⟨(R u68 Z1851 68),Z5958,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2908,(R Z7479 u46 46),Z2908,Z2908⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4414,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1162,(R Z5330 u106 106),Z1162,Z1162⟩,⟨(R Z2212 u47 47),Z6418,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3209⟩,⟨⟨(R u68 Z377 68),(R Z4705 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R Z5583 u127 127),Z1339,Z1339⟩,⟨Z2622,(R Z6792 u64 64),Z2622,Z2622⟩,Z3503⟩,⟨⟨Z605,(R (R (R Z4850 u78 78) u103 103) u107 107),Z605,Z605⟩,⟨(R u65 Z1692 65),(R (R Z5762 u106 106) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2760 53),(R Z7168 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3738⟩,⟨⟨(R Z938 u27 27),(R (R (R Z5148 u86 86) u106 106) u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1891 53),Z6034,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2931 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4549 u103 103) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R Z5376 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2321 u47 47),(R Z6494 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3337⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4757 u78 78) u86 86) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5674 u107 107),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u60 Z2671 60),(R Z6862 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3570⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4871 u78 78) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1741,(R (R Z5791 u107 107) u109 109),Z1741,Z1741⟩,⟨(R u53 Z2818 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3801⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5171 u86 86) u109 109) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R u57 Z2952 57),(R (R Z7648 u30 30) u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4210 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1033 53),(R (R Z5259 u103 103) u107 107),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2055 u48 48),Z6250,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7708 u46 46),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4614 u107 107),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5531 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2498 112),(R Z6638 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3420⟩,⟨⟨Z493,(R (R Z4783 u78 78) u127 127),Z493,Z493⟩,⟨Z1498,(R (R (R Z5709 u103 103) u106 106) u109 109),Z1498,Z1498⟩,⟨(R u53 Z2722 53),(R Z7072 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩,⟨⟨(R u32 Z770 32),(R (R Z5064 u86 86) u107 107),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1818,(R (R Z5834 u109 109) u127 127),Z1818,Z1818⟩,⟨Z2892,(R (R Z7452 u30 30) u64 64),Z2892,Z2892⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4298,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5288 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2140,(R Z6334 u46 46),Z2140,Z2140⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7814 u46 46) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z346 4),Z4679,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,(R Z5554 u107 107),Z1326,Z1326⟩,⟨Z2585,Z6736,Z2585,Z2585⟩,Z3471⟩,⟨⟨(R u4 Z564 4),(R Z4822 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u79 Z1593 79),(R Z5741 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2745 117),(R Z7124 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3713⟩,⟨⟨Z885,(R (R Z5128 u86 86) u106 106),Z885,Z885⟩,⟨(R u68 Z1859 68),Z5974,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4474 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R Z5354 u107 107),Z1178,Z1178⟩,⟨Z2242,(R Z6446 u64 64),Z2242,Z2242⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4717 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1376 91),(R (R Z5655 u103 103) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2639,(R Z6819 u30 30),Z2639,Z2639⟩,Z3530⟩,⟨⟨Z609,(R (R Z4855 u78 78) u103 103),Z609,Z609⟩,⟨(R u65 Z1703 65),(R (R (R Z5767 u106 106) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2780 117),(R Z7234 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3763⟩,⟨⟨(R u91 Z948 91),(R (R Z5153 u86 86) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨(R u121 Z2936 121),Z7576,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4554 u106 106) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5386 u107 107),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z6518 u46 46),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3352⟩,⟨⟨Z446,(R (R Z4762 u78 78) u86 86),Z446,Z446⟩,⟨(R u91 Z1422 91),(R (R Z5679 u107 107) u127 127),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u60 Z2677 60),(R Z6877 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3594⟩,⟨⟨(R u79 Z734 79),(R (R Z4877 u78 78) u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1761,(R Z5802 u107 107),Z1761,Z1761⟩,⟨(R u53 Z2822 53),(R Z7384 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3823⟩,⟨⟨(R u4 Z989 4),(R Z5183 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z6162,Z1975,Z1975⟩,⟨(R u57 Z2956 57),(R Z7656 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4158 u86 86) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4173 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z5207 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1998 u47 47),Z6178,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7677 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4574 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5393 u109 109),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6550 u30 30),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3372⟩,⟨⟨Z459,(R Z4768 u78 78),Z459,Z459⟩,⟨(R Z1469 u30 30),(R (R Z5686 u109 109) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2689,(R Z6916 u64 64),Z2689,Z2689⟩,Z3613⟩,⟨⟨(R u79 Z739 79),(R Z4889 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1771,(R (R Z5810 u107 107) u127 127),Z1771,Z1771⟩,⟨Z2859,(R Z7397 u64 64),Z2859,Z2859⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4238,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5268 u106 106) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u112 Z2073 112),(R Z6278 u46 46),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7740 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4628 u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,(R Z5537 u103 103),Z1288,Z1288⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3428⟩,⟨⟨(R u91 Z522 91),(R (R Z4791 u78 78) u109 109),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5717 u103 103) u107 107) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2729 53),(R Z7085 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5077 u86 86) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1831 4),(R Z5862 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2900,(R Z7467 u64 64),Z2900,Z2900⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4312 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1150,(R Z5302 u127 127),Z1150,Z1150⟩,⟨(R Z2159 u46 46),Z6358,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3202,(R (R Z7845 u46 46) u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z361 68),(R Z4691 u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R Z5561 u109 109),Z1331,Z1331⟩,⟨Z2606,(R Z6769 u30 30),Z2606,Z2606⟩,Z3489⟩,⟨⟨(R u68 Z583 68),(R (R Z4840 u78 78) u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1623 32),(R (R Z5752 u103 103) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2753,(R Z7141 u46 46),Z2753,Z2753⟩,Z3722⟩,⟨⟨Z905,(R (R (R Z5138 u86 86) u103 103) u106 106),Z905,Z905⟩,⟨Z1865,Z6002,Z1865,Z1865⟩,⟨(R u57 Z2921 57),(R Z7512 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4510 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),(R (R Z5365 u103 103) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u60 Z2258 60),(R Z6456 u30 30),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R Z4730 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),(R (R Z5664 u106 106) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩,Z3540⟩,⟨⟨(R u79 Z639 79),(R (R Z4862 u78 78) u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1720,(R Z5779 u106 106),Z1720,Z1720⟩,⟨(R u117 Z2787 117),(R Z7316 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3782⟩,⟨⟨(R u91 Z961 91),(R (R Z5161 u86 86) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1948 u46 46),(R Z6098 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2945 121),Z7641,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4035 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4185 u86 86) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5247 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2033,Z6214,Z2033,Z2033⟩,⟨(R u57 Z3011 57),(R (R Z7684 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z244,(R (R Z4587 u106 106) u127 127),Z244,Z244⟩,⟨(R u57 Z1245 57),(R Z5411 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2491 112),(R (R Z6565 u30 30) u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3378⟩,⟨⟨Z466,(R (R Z4774 u78 78) u106 106),Z466,Z466⟩,⟨Z1473,Z5698,Z1473,Z1473⟩,⟨(R Z2713 u124 124),(R Z6978 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3617⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4894 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1788,(R Z5824 u109 109),Z1788,Z1788⟩,⟨(R Z2880 u64 64),(R Z7430 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4258,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,(R Z5275 u106 106),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6298,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4645 u109 109) u127 127),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1302,(R (R Z5542 u106 106) u107 107),Z1302,Z1302⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6682,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3452⟩,⟨⟨(R u4 Z551 4),(R (R Z4798 u78 78) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1555 32),(R (R Z5723 u103 103) u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2736 53),Z7107,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3690⟩,⟨⟨(R u65 Z845 65),(R Z5082 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z5871 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2905,(R Z7475 u46 46),Z2905,Z2905⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4382 u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1158,(R Z5309 u127 127),Z1158,Z1158⟩,⟨Z2191,(R Z6386 u46 46),Z2191,Z2191⟩,Z3206⟩,⟨⟨(R u68 Z371 68),Z4701,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5576 u127 127),Z1336,Z1336⟩,⟨Z2610,(R Z6783 u30 30),Z2610,Z2610⟩,Z3498⟩,⟨⟨(R u68 Z590 68),(R Z4845 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5757 u106 106) u107 107),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2757 53),(R Z7159 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3733⟩,⟨⟨(R Z915 u86 86),(R (R Z5144 u86 86) u103 103),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1883 53),Z6022,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2928 57),(R Z7521 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4520 u103 103) u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R (R Z5372 u103 103) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6486,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3327⟩,⟨⟨(R u65 Z424 65),(R (R Z4752 u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1392 91),(R Z5670 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2666,(R Z6852 u46 46),Z2666,Z2666⟩,Z3564⟩,⟨⟨Z657,(R (R (R Z4867 u78 78) u106 106) u127 127),Z657,Z657⟩,⟨Z1735,(R (R Z5785 u106 106) u127 127),Z1735,Z1735⟩,⟨(R u53 Z2809 53),(R Z7342 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3787⟩,⟨⟨(R u4 Z976 4),(R (R Z5167 u86 86) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7645 u30 30),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4190,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z5256,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2046,Z6234,Z2046,Z2046⟩,⟨(R u60 Z3061 60),(R (R Z7696 u30 30) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z254,(R (R Z4592 u107 107) u109 109),Z254,Z254⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5522 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2495 112),(R Z6627 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3412⟩,⟨⟨(R Z490 u106 106),(R Z4779 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1495,(R Z5704 u127 127),Z1495,Z1495⟩,⟨(R Z2717 u124 124),(R Z7058 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3633⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4900 u78 78) u127 127),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1815 u107 107),(R Z5830 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2884 u64 64),(R Z7447 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4282 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1097 u30 30),(R Z5283 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2102 57),Z6322,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7792 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4674,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1314 u30 30),(R Z5549 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2581,(R (R Z6698 u46 46) u64 64),Z2581,Z2581⟩,Z3458⟩,⟨⟨(R u4 Z560 4),(R (R Z4817 u78 78) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1579 u15 15) u27 27),(R (R Z5728 u103 103) u109 109),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u117 Z2741 117),(R Z7118 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3708⟩,⟨⟨Z877,(R Z5111 u86 86),Z877,Z877⟩,⟨(R u68 Z1853 68),Z5962,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2909,Z7481,Z2909,Z2909⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4418 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1163,(R Z5339 u127 127),Z1163,Z1163⟩,⟨Z2213,Z6422,Z2213,Z2213⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z4706 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R Z5586 u127 127),Z1340,Z1340⟩,⟨Z2623,Z6794,Z2623,Z2623⟩,Z3505⟩,⟨⟨Z606,(R (R (R Z4851 u78 78) u103 103) u109 109),Z606,Z606⟩,⟨(R u65 Z1694 65),(R (R Z5763 u106 106) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2761 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3739⟩,⟨⟨Z940,(R (R (R Z5149 u86 86) u106 106) u109 109),Z940,Z940⟩,⟨(R u117 Z1903 117),Z6042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2932 121),Z7567,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4550 u103 103) u127 127),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1205,(R Z5378 u106 106),Z1205,Z1205⟩,⟨(R u112 Z2388 112),Z6506,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u60 Z1409 60),(R Z5675 u107 107),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2673,(R Z6870 u46 46),Z2673,Z2673⟩,Z3589⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4872 u78 78) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R (R Z5792 u107 107) u109 109),Z1744,Z1744⟩,⟨(R u53 Z2819 53),(R Z7369 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3803⟩,⟨⟨(R u4 Z984 4),(R Z5179 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,Z6150,Z1972,Z1972⟩,⟨(R u57 Z2953 57),(R Z7650 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4146 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4214 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5260 u103 103) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2056 u48 48),(R Z6254 u30 30),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7726 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4617 u107 107) u127 127),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5532 u103 103) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2499 112),Z6646,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3422⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4787 u78 78),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1499,(R (R Z5711 u103 103) u106 106),Z1499,Z1499⟩,⟨(R u53 Z2724 53),(R Z7078 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩,⟨⟨(R u32 Z772 32),(R (R Z5065 u86 86) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1822 4),(R (R Z5837 u109 109) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2894,Z7456,Z2894,Z2894⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5290 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2145,Z6342,Z2145,Z2145⟩,⟨Z3197,(R (R Z7829 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z347 4),Z4680,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1327,(R Z5555 u107 107),Z1327,Z1327⟩,⟨Z2599,Z6737,Z2599,Z2599⟩,Z3472⟩,⟨⟨(R u4 Z566 4),(R Z4824 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5742 u103 103) u127 127),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u117 Z2747 117),(R Z7127 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3715⟩,⟨⟨Z888,(R (R Z5129 u86 86) u107 107),Z888,Z888⟩,⟨(R u68 Z1860 68),Z5978,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),(R Z7488 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4490,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R Z5355 u109 109),Z1179,Z1179⟩,⟨(R u60 Z2245 60),Z6450,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u1 Z392 1),(R Z4718 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1377 91),(R Z5659 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2646,Z6823,Z2646,Z2646⟩,Z3531⟩,⟨⟨Z618,(R (R Z4857 u78 78) u103 103),Z618,Z618⟩,⟨Z1706,(R Z5774 u106 106),Z1706,Z1706⟩,⟨(R u117 Z2781 117),(R Z7288 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3775⟩,⟨⟨(R u91 Z952 91),(R (R Z5155 u86 86) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨(R u121 Z2938 121),Z7586,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4558 u106 106) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5388 u107 107),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2483 111) 112),Z6526,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,Z3353⟩,⟨⟨Z447,(R (R Z4763 u78 78) u86 86),Z447,Z447⟩,⟨(R u91 Z1423 91),(R Z5681 u109 109),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2678,(R Z6879 u46 46),Z2678,Z2678⟩,Z3595⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4878 u78 78) u109 109),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1762 u106 106),(R Z5805 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2833 117),(R Z7387 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3826⟩,⟨⟨(R u4 Z990 4),(R (R Z5186 u86 86) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,(R Z6165 u64 64),Z1976,Z1976⟩,⟨(R u121 Z2977 121),(R Z7659 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4165 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27796 ok27796)
