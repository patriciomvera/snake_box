import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 963872582355566650) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 7674485122781442850828) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312604388730732592) (lf 8560136014899087638560) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81605370723237347941498886) (lf 94568603549726) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 9372081014206750490710) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 6493929531958414721038) (lf 1761367) (lf 1761367)) (node (lf 1121531562716496056) (lf 7674692308155511570480) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550660235) (lf 9298140892434703007788) (lf 12550660235) (lf 12550660235)) (node (lf 33539064504365) (lf 124805710135316) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 972865486348091412) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 8191327249606954909756) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499043) (lf 8043708256622689763380) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 846773493613166640) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 8191147084731138834454) (lf 909421) (lf 909421)) (lf 3260741))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 9372062984415078187066) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 7674521151578461880332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056403) (lf 1153042461624074272) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 113260301500446) (lf 5436088337) (lf 5436088337)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804116066455) (lf 7969732108252646506510) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606910172) (lf 1153030368069730352) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 52229017165847) (lf 9297969756748374245422) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564735) (lf 846759199962005526) (lf 1564735) (lf 1564735)) (node (lf 1144036915530023070) (lf 972874282441244692) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522847) (lf 1153035867104346182) (lf 3522847) (lf 3522847))) (node (node (lf 126455515504802) (lf 126455917625396) (lf 126455515504802) (lf 126455515504802)) (node (lf 12027736550504384708614) (lf 1022431476971077688) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958115) (lf 8117423158830949711894) (lf 1958115) (lf 1958115)) (lf 3260753))) (node (node (node (lf 335889) (lf 94565516541959) (lf 335889) (lf 335889)) (node (lf 105015105872015) (lf 1035940071998275660) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 8117360102938608271372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 8560172045895129923620) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 9371972897029367824414) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 9372081021903331885156) (lf 66524279136309) (lf 66524279136309)) (node (lf 2040025) (lf 8560117990604973473806) (lf 2040025) (lf 2040025)) (node (lf 141304358756543) (lf 1153024871048380472) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 105014166282391) (lf 119858445107246) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 1022424878290599968) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307766132901) (lf 1044943972181000212) (lf 130307766132901) (lf 130307766132901)) (lf 3375405)) (node (node (lf 3959791659) (lf 102262098051126) (lf 3959791659) (lf 3959791659)) (node (lf 1908945) (lf 140752723607612) (lf 1908945) (lf 1908945)) (node (lf 8389501005) (lf 8191345243114743496726) (lf 8389501005) (lf 8389501005)) (lf 3440987))) (node (node (node (lf 1155085) (lf 1135024762163740677) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 1035941171509903438) (lf 3288702993) (lf 3288702993)) (node (lf 1794259) (lf 1153049057351761932) (lf 1794259) (lf 1794259)) (node (lf 13872496543863466164312) (lf 8560262118987189125158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 94565516623916) (lf 2214797333) (lf 2214797333)) (node (lf 16644513972) (lf 1022431474018287628) (lf 16644513972) (lf 16644513972)) (node (lf 14832853197) (lf 1153049057485979662) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1153040264211398712) (lf 3260675) (lf 3260675))) (node (node (lf 2214846489) (lf 1144009971320356910) (lf 2214846489) (lf 2214846489)) (node (lf 4228325409) (lf 1022431475628900388) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 8117288050842128351254) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522871)) (node (node (lf 26941055131661) (lf 1035947767908483126) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 1022435875957178438) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 7231916398394055458848) (lf 7449927759) (lf 7449927759)) (lf 3506535)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 981886980865081402) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 747674506507747340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 1153025968949411872) (lf 958515) (lf 958515))) (node (node (lf 113260302033034) (lf 95668115193886) (lf 113260302033034) (lf 113260302033034)) (node (lf 33538930286629) (lf 136354072559706) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 8117243010447808053262) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 8560136023695180660784) (lf 1007675) (lf 1007675))) (node (node (lf 1810593) (lf 136350985551916) (lf 1810593) (lf 1810593)) (node (lf 8389107765) (lf 124807723646996) (lf 8389107765) (lf 8389107765)) (node (lf 122610245099727) (lf 140748226035732) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 1153042463503122492) (lf 3195157) (lf 3195157))) (node (node (lf 98967590576290) (lf 9298086853637220974644) (lf 98967590576290) (lf 98967590576290)) (node (lf 1614019) (lf 936845486160740400) (lf 1614019) (lf 1614019)) (node (lf 892971) (lf 7674674279463350894614) (lf 892971) (lf 892971)) (lf 3227975))) (node (node (node (lf 106501) (lf 3441023) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 117661435084876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 7674566187574735667212) (lf 131406606508239) (lf 131406606508239)) (node (lf 1728691) (lf 7674593222366639472676) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 9150548917749667250206) (lf 3422724115) (lf 3422724115)) (node (lf 103366442524836) (lf 139653412798566) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076770979996205891734) (lf 6936768483318561112078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548160517701820) (lf 1153035865627951152) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 34636696838159) (lf 1035923578652377134) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341883) (lf 1022431474689376278) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 140749299908628) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 8191345275000580702288) (lf 3277089) (lf 3277089))) (node (node (lf 3288670247) (lf 139650057355316) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1130531062167699512) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 7674728322658879438870) (lf 1859755) (lf 1859755)) (lf 3424599))) (node (node (node (lf 1006739467) (lf 12080021511) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 9150548944137946316878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 8560117989505461846028) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986798679) (lf 8560280132286187012132) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 8043564137036567134252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136297) (lf 1135043453861691504) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844770185290) (lf 8191201123528620867598) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099734106302) (lf 8560145035292481929272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 125356003328046) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015911243935) (lf 1022435873407041568) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062975421309026468) (lf 1044949469739221012) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408175)) (node (node (lf 3959775243) (lf 1135019264605519926) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 1022431477373730878) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 1153043560464629782) (lf 15906676941) (lf 15906676941)) (lf 3244381))) (node (node (node (lf 11610988683) (lf 1135026961187028999) (lf 11610988683) (lf 11610988683)) (node (lf 91882494582086001678942224) (lf 9298140915524447191126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134467) (lf 747675606019375118) (lf 14430134467) (lf 14430134467)) (node (lf 141303956300009) (lf 1153049059096592422) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5972959257) (lf 837764096207568940) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751533025091634) (lf 124804099375118) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353243) (lf 855766396733407252) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 1153049060304551992) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 12080037940) (lf 2617548835) (lf 2617548835)) (node (lf 4094042145) (lf 1022413883576811558) (lf 4094042145) (lf 4094042145)) (node (lf 66527500755045) (lf 8117306065240637866006) (lf 66527500755045) (lf 66527500755045)) (lf 3440955)) (node (node (lf 33538393350157) (lf 15435874358) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 1044959922079203408) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 8560081971703559094304) (lf 7449731119) (lf 7449731119)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 8707709976289488486564) (lf 126456320278586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 891789696731086860) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7674737335355692335136) (lf 811091) (lf 811091))) (node (node (lf 1140973581) (lf 918821190502891550) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 9298194960918998990938) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 6493974567954688507918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 8117423173124600873008) (lf 2056379) (lf 2056379))) (node (node (lf 12684894349) (lf 9150620983040286703660) (lf 12684894349) (lf 12684894349)) (node (lf 12685107381) (lf 124809468690452) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612319) (lf 792724797103849492) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326229) (lf 1153030369009254462) (lf 3326229) (lf 3326229))) (node (node (lf 125356406571173) (lf 8486466143189543338036) (lf 125356406571173) (lf 125356406571173)) (node (lf 15369543875) (lf 140749300326448) (lf 15369543875) (lf 15369543875)) (node (lf 811083) (lf 8560117995003019984918) (lf 811083) (lf 811083)) (lf 3457357))) (node (node (node (lf 122887) (lf 810742494416699397) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 125358016593996) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 7969732107153134878732) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 8560081973902582349860) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 125354929586206) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 138555109113976) (lf 31339772698647) (lf 31339772698647)) (node (lf 189124053770326) (lf 8117360104038119899150) (lf 189124053770326) (lf 189124053770326)) (node (lf 14093884496544902398014) (lf 8191345257408394657840) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613844549654) (lf 837765195719196718) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228243487) (lf 1044959918186889238) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 855787287454646292) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 1153049061915164752) (lf 3227941) (lf 3227941))) (node (node (lf 3825541157) (lf 9371972909123995729972) (lf 3825541157) (lf 3825541157)) (node (lf 1630405) (lf 1022424880169648188) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 1153030366324899862) (lf 1941613) (lf 1941613)) (lf 3178841))) (node (node (node (lf 1155211) (lf 102262098051079) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 1513271052884099088) (lf 1153024868095590412) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130791) (lf 7969786164642314584102) (lf 16712130791) (lf 16712130791))) (node (node (lf 117658348609682) (lf 9371729710346070769708) (lf 117658348609682) (lf 117658348609682)) (node (lf 8120639541) (lf 124803965157388) (lf 8120639541) (lf 8120639541)) (node (lf 14832853195) (lf 1153025967741452302) (lf 14832853195) (lf 14832853195)) (node (lf 141304359002361) (lf 7674737348549831868472) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12819095695) (lf 138550143057966) (lf 12819095695) (lf 12819095695)) (node (lf 105015844126878) (lf 140752723378208) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 1044956066809085972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413)) (node (node (lf 11611234443) (lf 1135020364117164086) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 1022425980218163268) (lf 6107521035) (lf 6107521035)) (node (lf 15906480301) (lf 7674584212968361459744) (lf 15906480301) (lf 15906480301)) (lf 3375461))) (node (node (node (lf 112161729912970) (lf 17046683653) (lf 112161729912970) (lf 112161729912970)) (node (lf 1450156) (lf 136353804124246) (lf 1450156) (lf 1450156)) (node (lf 14564352197) (lf 855761998686879758) (lf 14564352197) (lf 14564352197)) (node (lf 136905775325369) (lf 7674674293757002055728) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1532063) (lf 112161729380396) (lf 1532063) (lf 1532063)) (node (lf 12819341499) (lf 1022424877082640398) (lf 12819341499) (lf 12819341499)) (node (lf 16980353229) (lf 999881586956746772) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 8191210156016643063868) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 8043618184630142189620) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969645944864) (lf 1022421580158320678) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66528037642341) (lf 8191102048734865047574) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 90673421238059478307651596) (lf 17046683702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458639373) (lf 140754334384208) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 7674674284960909033504) (lf 17114718415) (lf 17114718415)) (lf 3408241)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 139650460008506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 140746883760140) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 1153035864554209312) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 837756399626174494) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 126459138850916) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881943) (lf 8117288046444081840142) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675216444) (lf 7674728336952530599984) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 120958896832652) (lf 810743594062610478) (lf 120958896832652) (lf 120958896832652)) (node (lf 139100905971885) (lf 17181925396) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202699514015) (lf 855780690384781332) (lf 140202699514015) (lf 140202699514015)) (node (lf 3293463) (lf 1153043563148984382) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 119858847760436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022420481854636088) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 8191201127926667378710) (lf 1958125) (lf 1958125)) (lf 3457359))) (node (node (node (lf 139271) (lf 11543085063) (lf 139271) (lf 139271)) (node (lf 131404458762415) (lf 138552156323916) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 6936768482219049484300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 1243006692703223812) (lf 138549069316126) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 9298194966416557129828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189124053770264) (lf 7010591488410552565774) (lf 189124053770264) (lf 189124053770264)) (node (lf 141304358953183) (lf 7010609525898806263864) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805829775) (lf 927837188266770478) (lf 10805829775) (lf 10805829775)) (node (lf 34638576148511) (lf 1022418281220735008) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 140750105313300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 1153049062854688862) (lf 3211559) (lf 3211559))) (node (node (lf 7046897705) (lf 9372080995515052818484) (lf 7046897705) (lf 7046897705)) (node (lf 1712325) (lf 972880880249536572) (lf 1712325) (lf 1712325)) (node (lf 7584194605) (lf 8560226081394077073430) (lf 7584194605) (lf 7584194605)) (lf 3293529))) (node (node (node (lf 11476787339) (lf 112157702848519) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 138552290541646) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 1153035863212032012) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 1153022670817132582) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 98967589650476) (lf 1677910037) (lf 1677910037)) (node (lf 1515700) (lf 1022418279878557708) (lf 1515700) (lf 1515700)) (node (lf 1810525) (lf 1153035863346249742) (lf 1810525) (lf 1810525)) (node (lf 17249059068) (lf 8191291218610912624696) (lf 17249059068) (lf 17249059068))) (node (node (lf 122606218043535) (lf 9150611976940543574062) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228358201) (lf 1022418281489170468) (lf 4228358201) (lf 4228358201)) (node (lf 135805189808295) (lf 6789122477532624715798) (lf 135805189808295) (lf 135805189808295)) (lf 3359031)) (node (node (lf 12550758563) (lf 1035945568885194806) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1022439174357893188) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 8560036935707285307424) (lf 8523751535) (lf 8523751535)) (lf 3359079))) (node (node (node (lf 43432789794827) (lf 139646433361927) (lf 43432789794827) (lf 43432789794827)) (node (lf 3959873587) (lf 9150611998930776129622) (lf 3959873587) (lf 3959873587)) (node (lf 14765719762) (lf 999877188910219278) (lf 14765719762) (lf 14765719762)) (node (lf 136904835801273) (lf 1153022671488221232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1532043) (lf 117659287601196) (lf 1532043) (lf 1532043)) (node (lf 1548349) (lf 140754333843470) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 828750296124751892) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244301) (lf 8560181066288524214332) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 9371783757939645825076) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1022435873809694758) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 7231916392896497319958) (lf 136904835916005) (lf 136904835916005)) (lf 3522881)) (node (node (lf 103915728511147) (lf 918836586081779770) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 140753059471464) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992464) (lf 7010609512704666730528) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 130304007577765) (lf 9150548933142830039098) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 675616911396077580) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 1153024869437767712) (lf 974965) (lf 974965))) (node (node (lf 113810124955787) (lf 9297933719155262193694) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 6789077437138304417806) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 7969840213335401267248) (lf 1024123) (lf 1024123))) (node (node (lf 981886983952547978) (lf 9371927868729675431980) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 68723570860085) (lf 124806918242324) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 990879885126008852) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244303) (lf 8560262131081817030716) (lf 3244303) (lf 3244303))) (node (node (lf 125905692565667) (lf 113261777895476) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459208065340948484) (lf 1022420481317765168) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 893027) (lf 1153018271696814102) (lf 893027) (lf 893027)) (lf 3342661))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 9372080998813587701818) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 8191029985643268849676) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056371) (lf 8560289137286418513952) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 9150512888952648220702) (lf 5436219409) (lf 5436219409)) (node (lf 103366442524850) (lf 15435956326) (lf 103366442524850) (lf 103366442524850)) (node (lf 9076798002144061571270) (lf 8560027918612425900046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606910140) (lf 7969930285327948841008) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 34636831121423) (lf 963865983540707374) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341815) (lf 1022420479572934678) (lf 4228341815) (lf 4228341815)) (node (lf 9371950412022486253726) (lf 990888681219162132) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178785) (lf 1153042464174211142) (lf 3178785) (lf 3178785))) (node (node (lf 15436406946) (lf 12080513076) (lf 15436406946) (lf 15436406946)) (node (lf 12027736550504854511622) (lf 1022435875017654328) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1958091) (lf 8191210135125922136086) (lf 1958091) (lf 1958091)) (lf 3342673))) (node (node (node (lf 335897) (lf 1116987273641295879) (lf 335897) (lf 335897)) (node (lf 131403384938639) (lf 9150621000632472748108) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 8560081960708442816524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523800679) (lf 1153029267752779812) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 9150620975343705309214) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 1135033558256975974) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1153022669206519822) (lf 1794139) (lf 1794139)) (node (lf 140204310257855) (lf 7305766438277950718008) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606352326807) (lf 8486484154289517969454) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638307647519) (lf 1022425977802244128) (lf 34638307647519) (lf 34638307647519)) (node (lf 1062977070778040516) (lf 140750776483860) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440941)) (node (node (lf 3020251147) (lf 1135009369000722486) (lf 3020251147) (lf 3020251147)) (node (lf 1908953) (lf 140754334220348) (lf 1908953) (lf 1908953)) (node (lf 8389500973) (lf 8560280124589605617686) (lf 8389500973) (lf 8389500973)) (lf 3473755))) (node (node (node (lf 9887652990688889487364) (lf 14630469637) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 9298194954321929224270) (lf 7583703085) (lf 7583703085)) (node (lf 1728707) (lf 675618010907705358) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164280) (lf 8560280133385698639910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 1135001672419295276) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1022435872064864268) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 720658405899026452) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 1153042463234687032) (lf 3416479) (lf 3416479))) (node (node (lf 2214846481) (lf 9372080992216517935150) (lf 2214846481) (lf 2214846481)) (node (lf 4228259873) (lf 1022435873675477028) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 8191075027137100775446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178809)) (node (node (lf 33538124898317) (lf 1117012562409111606) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504331) (lf 1044959921408114758) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 7674638256163890004000) (lf 7449927727) (lf 7449927727)) (lf 3539303)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 9298140900131284402234) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 792710503452540940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7674728328156437577760) (lf 974947) (lf 974947))) (node (node (lf 113261375774858) (lf 6862999530218191224862) (lf 113261375774858) (lf 113261375774858)) (node (lf 33538930286613) (lf 138553095848026) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 8191029986742780477454) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072827) (lf 1153024870511509552) (lf 2072827) (lf 2072827))) (node (node (lf 1548429) (lf 138550008840236) (lf 1548429) (lf 1548429)) (node (lf 8389107757) (lf 124807857881108) (lf 8389107757) (lf 8389107757)) (node (lf 140202699612375) (lf 792723697592205332) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 1153043563014766652) (lf 3227925) (lf 3227925))) (node (node (lf 125355869642914) (lf 8043744285419708792884) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369543875) (lf 1022431476434206768) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 7969822184643240591382) (lf 909411) (lf 909411)) (lf 3260743))) (node (node (node (lf 172037) (lf 3473791) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 963882477960216652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 8560009903114404757516) (lf 122609573945487) (lf 122609573945487)) (node (lf 1126035161941164210) (lf 7969741127546529169444) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5570207763) (lf 9298122870339612098590) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 16643981424) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 7010555459613533536270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 8191327243009885143088) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 95665028251694) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 1022435872735952918) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 936849882931986452) (lf 811043) (lf 811043)) (node (lf 3326241) (lf 8560280156475442823248) (lf 3326241) (lf 3326241))) (node (node (lf 3825541159) (lf 8486529193584326639668) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 855787289937690684) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056363) (lf 8191237156723686408214) (lf 2056363) (lf 2056363)) (lf 3473751))) (node (node (node (lf 2885787659) (lf 7516635143) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651726) (lf 9298122896727891165262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 1153022669072302092) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 6789194543922755797030) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 95669054717996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279136281) (lf 1144052852273938544) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191374922) (lf 8560136005003482988558) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445881521099733975230) (lf 1153025970560024632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671546511) (lf 126455514972206) (lf 10671546511) (lf 10671546511)) (node (lf 140200551866543) (lf 1022438072430329888) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 140751447654420) (lf 57731273252903) (lf 57731273252903)) (lf 3457327)) (node (node (lf 11745468587) (lf 981897974504865846) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 1044959920871243838) (lf 5167996939) (lf 5167996939)) (node (lf 15906676909) (lf 1153049058022850582) (lf 15906676909) (lf 15906676909)) (lf 3342685))) (node (node (node (lf 13758472331) (lf 15301640197) (lf 13758472331) (lf 13758472331)) (node (lf 11879694508) (lf 125358687682646) (lf 11879694508) (lf 11879694508)) (node (lf 14430134419) (lf 792711602964168718) (lf 14430134419) (lf 14430134419)) (node (lf 141303956299993) (lf 6936804530807277813808) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5973155865) (lf 9297996777246626889772) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751533025091626) (lf 1022405085873045518) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353229) (lf 936831191234035732) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 7305766440476973973564) (lf 3178761) (lf 3178761))) (node (node (lf 3422855203) (lf 98963563135028) (lf 3422855203) (lf 3422855203)) (node (lf 3825606689) (lf 1022418281623388198) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642343) (lf 8191093041535610290198) (lf 66528037642343) (lf 66528037642343)) (lf 3473723)) (node (node (lf 33538124849165) (lf 917558) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 1130531063778312272) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 1153018272367902752) (lf 17114718439) (lf 17114718439)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 8707655931444491223180) (lf 12483166266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 936825693675880460) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 7969930276531855818784) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 963857187447685150) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 1135026961187209306) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 6789122473134578204686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8191210149419573297200) (lf 2072701) (lf 2072701))) (node (node (lf 14832377997) (lf 1135001672419770412) (lf 14832377997) (lf 14832377997)) (node (lf 12685107373) (lf 138003608223764) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579599) (lf 140748628738068) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 8117504245614475083838) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 963869283820683316) (lf 1368103) (lf 1368103)) (node (lf 1679557) (lf 140752723509296) (lf 1679557) (lf 1679557)) (node (lf 811051) (lf 1153022669743390742) (lf 811051) (lf 811051)) (lf 3359055))) (node (node (node (lf 188423) (lf 810742494416699399) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 126457528238156) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 8560027917512914272268) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566565) (lf 1153018272636338212) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 126454441230366) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 189121973370904) (lf 8191147080333092323342) (lf 189121973370904) (lf 189121973370904)) (node (lf 14093884496544365527102) (lf 1153042462697816112) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86441664369572614550765582) (lf 112161863598126) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 1022407286104293408) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 936852081955274772) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 1153042465382170712) (lf 3260709) (lf 3260709))) (node (node (lf 7046766629) (lf 9298194940028278063156) (lf 7046766629) (lf 7046766629)) (node (lf 1712327) (lf 891816086956720188) (lf 1712327) (lf 1712327)) (node (lf 7584194661) (lf 7969930271034297679894) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 11476770955) (lf 1144016568389681159) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 126457662455886) (lf 3288719405) (lf 3288719405)) (node (lf 1513271052884082704) (lf 1153029266142167052) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16712130775) (lf 8560081975002093977638) (lf 16712130775) (lf 16712130775))) (node (node (lf 14362534034) (lf 6862999537914772619308) (lf 14362534034) (lf 14362534034)) (node (lf 8120639529) (lf 1022405085738827788) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 7969885230639977381902) (lf 14967070931) (lf 14967070931)) (node (lf 141304291885304) (lf 7969885253729721565240) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14966579343) (lf 139649654702126) (lf 14966579343) (lf 14966579343)) (node (lf 139650796044462) (lf 140754333990944) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288167) (lf 140752387293204) (lf 135805324288167) (lf 135805324288167)) (lf 3424565)) (node (node (lf 11745452195) (lf 1144027563506122806) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022431477776384068) (lf 13893214411) (lf 13893214411)) (node (lf 1135037413527748780) (lf 8560027928508030550048) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391845))) (node (node (node (lf 1171471) (lf 17046683655) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 891790796242714638) (lf 14832787653) (lf 14832787653)) (node (lf 141303956185305) (lf 7969822198936891752496) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1794207) (lf 918828889500385324) (lf 1794207) (lf 1794207)) (node (lf 12685107379) (lf 1022425976594284558) (lf 12685107379) (lf 12685107379)) (node (lf 1826911) (lf 1044917583901540372) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8560145037491505184828) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (node (lf 1441184869865881632) (lf 1022424878693253158) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454227497) (lf 6789194535126662774806) (lf 62129454227497) (lf 62129454227497)) (lf 3375425)) (node (node (lf 90673421238057828838834188) (lf 126451354222646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 1130525566756962392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 8191183119025716002848) (lf 17114718383) (lf 17114718383)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9371972912422530613306) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 6051207673089068548108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 8560262115688654241824) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 9297996769550045495326) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 15301738596) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 8560009904213916385294) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 8117450194722365145136) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1302559) (lf 7527082325669036064814) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1022405086409916438) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915530088654) (lf 882802288551657492) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326231) (lf 1153049060707205182) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120685952419553286) (lf 8412697181293080428596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687948871) (lf 1022424879901212728) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 8560136009401529499670) (lf 1941731) (lf 1941731)) (lf 3490127))) (node (node (node (lf 204807) (lf 1026915279751708677) (lf 204807) (lf 204807)) (node (lf 131403519221903) (lf 139651667968076) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 7231916387398939181068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523817079) (lf 7010609514903689986084) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836929063844724740) (lf 139648580960286) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 1135032458745348196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777879) (lf 7305739393590442262542) (lf 1777879) (lf 1777879)) (node (lf 141304358953151) (lf 7674692312553558081592) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12819112095) (lf 8043744282121173909550) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 846764697520144416) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 140750239547412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 1400875) (lf 918836583665713206) (lf 1400875) (lf 1400875)) (node (lf 1777861) (lf 999902478013808700) (lf 1777861) (lf 1777861)) (node (lf 8389501029) (lf 1153035863883120662) (lf 8389501029) (lf 8389501029)) (lf 3342681))) (node (node (node (lf 13624270987) (lf 13825064965) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 139651802185806) (lf 7583703087) (lf 7583703087)) (node (lf 6107586627) (lf 8560262104693537964044) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1153024869840420902) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 9297969755648862617644) (lf 2214797335) (lf 2214797335)) (node (lf 16644513972) (lf 846753702403866636) (lf 16644513972) (lf 16644513972)) (node (lf 68725718605901) (lf 8191345238716696985614) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249059064) (lf 8560226100085774745656) (lf 17249059064) (lf 17249059064))) (node (node (lf 122608365592727) (lf 1035923579323858990) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228358193) (lf 846766896543399972) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394310) (lf 6936696430122569564182) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408183)) (node (node (lf 12550758539) (lf 1117010363385823286) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1044959921273897028) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 6789194540624220913696) (lf 7584211023) (lf 7584211023)) (lf 3408231))) (node (node (node (lf 43433863667727) (lf 6420241643651337650206) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 9150621006130030886998) (lf 12550840499) (lf 12550840499)) (node (lf 14497235140) (lf 140747017977870) (lf 14497235140) (lf 14497235140)) (node (lf 1153058410315186392) (lf 7010609521500759752752) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1794187) (lf 9298122878036193493036) (lf 1794187) (lf 1794187)) (node (lf 4094124085) (lf 124804636262420) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451407) (lf 846764694902669332) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260685) (lf 1153030368875036732) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 112162266251316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 1044959919260631078) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 7674638250666331865110) (lf 16712016103) (lf 16712016103)) (lf 3547567)) (node (node (lf 97318390292621) (lf 113262180548666) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 140754334580840) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992432) (lf 7674692299359418548256) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 103915728511117) (lf 9298122885732774887482) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 720652908340871180) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 7674701306558673305632) (lf 958563) (lf 958563))) (node (node (lf 113811198828687) (lf 9371720695450234617886) (lf 113811198828687) (lf 113811198828687)) (node (lf 837768498751226002) (lf 126458467762266) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587207) (lf 6936651389728249266190) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 8117414165925346115632) (lf 1040507) (lf 1040507))) (node (node (lf 1319053) (lf 125355869110316) (lf 1319053) (lf 1319053)) (node (lf 68723570860077) (lf 103360737280020) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 999887084514967572) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 1153040264479834172) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436579) (lf 8486430114392524308532) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259480481796) (lf 1130506872374657072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1007725) (lf 7010591492808599076886) (lf 1007725) (lf 1007725)) (lf 3162439))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 34637770743823) (lf 113263388508236) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945543) (lf 8559964867118130970636) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859795) (lf 1153043561135718432) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 9298086841542593069086) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 136354877866086) (lf 101167217918116) (lf 101167217918116)) (node (lf 8191327264458147414166) (lf 6494001589552452780046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606779068) (lf 8117504237917893689392) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 52229017165839) (lf 981880382318624814) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341807) (lf 1022424877619511318) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 999895880608120852) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 1153043563685855302) (lf 3211553) (lf 3211553))) (node (node (lf 15436464295) (lf 136351522422836) (lf 15436464295) (lf 15436464295)) (node (lf 15503909063) (lf 1022439173552586808) (lf 15503909063) (lf 15503909063)) (node (lf 1958059) (lf 8560145016600784257046) (lf 1958059) (lf 1958059)) (lf 3359063))) (node (node (node (lf 9740061028098951397380) (lf 1144008871808172039) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 7010555477762724118670) (lf 1144026463994773580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1153018271025725452) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 7674737337554715590692) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238650327059) (lf 1144001175227334686) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655833) (lf 9298276032309361573990) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961290) (lf 7010609502809062080526) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 7674701319752812838968) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014166282383) (lf 981880383795314734) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 1022431475360464928) (lf 69823216672799) (lf 69823216672799)) (node (lf 1062977070778040484) (lf 972891874627551252) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457325)) (node (node (lf 3959808043) (lf 13690830902) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1022424880303865918) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1153042460952985622) (lf 7315497005) (lf 7315497005)) (lf 3490139))) (node (node (node (lf 9887797105876965343236) (lf 14630469639) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 9372081009808703979598) (lf 7583703081) (lf 7583703081)) (node (lf 1728659) (lf 720654007852498958) (lf 1728659) (lf 1728659)) (node (lf 13872496543863466033208) (lf 1153042462026727462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893717) (lf 7527109346167288709164) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399019) (lf 1044959917515800588) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810651) (lf 792716001010696212) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 8560289150480558047288) (lf 3514795) (lf 3514795))) (node (node (lf 1297054836638023696) (lf 963869282075590708) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4094107697) (lf 1044959919126413348) (lf 4094107697) (lf 4094107697)) (node (lf 1908841) (lf 8560009908611962896406) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 33538393350181) (lf 1135026961187029046) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043708269824413548682) (lf 1022435876628267088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735119) (lf 8117360113933724549152) (lf 8523735119) (lf 8523735119)) (lf 3342697)))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 828739301008375820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931))) (node (node (lf 113261375897743) (lf 98966650126366) (lf 113261375897743) (lf 113261375897743)) (node (lf 31339638464533) (lf 139652607492186) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1153003977508569102) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 7674701315354766327856) (lf 2089211) (lf 2089211))) (node (node (lf 1810573) (lf 139649520484396) (lf 1810573) (lf 1810573)) (node (lf 68723570810925) (lf 124808529051668) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245099679) (lf 936838887815544852) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 1153049060572987452) (lf 3277077) (lf 3277077))) (node (node (lf 125356406513826) (lf 117659824472116) (lf 125356406513826) (lf 125356406513826)) (node (lf 13758931139) (lf 936845487771353136) (lf 13758931139) (lf 13758931139)) (node (lf 909387) (lf 8117396137233185439766) (lf 909387) (lf 909387)) (lf 3342663))) (node (node (node (lf 303109) (lf 3506559) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 119860458373196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 1153009474932572172) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 1153012775078117412) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570224147) (lf 119857371365406) (lf 5570224147) (lf 5570224147)) (node (lf 34638441930791) (lf 16912449648) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 7674638246268285353998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529118) (lf 8560262124484747264048) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 52231030431767) (lf 1135002771930923054) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 1022439171270885398) (lf 4228309023) (lf 4228309023)) (node (lf 1876195) (lf 1044936275599491092) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 1153042464845299792) (lf 3178789) (lf 3178789))) (node (node (lf 7046766631) (lf 1026919678603984948) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1022421581634715708) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 7674737329858134196246) (lf 1663147) (lf 1663147)) (lf 3490135))) (node (node (node (lf 5033271307) (lf 12482723845) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715618958) (lf 119860592590926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 7010609501709550452748) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986667575) (lf 6936768496512700645414) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 783720900679024684) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639465) (lf 124805308178464) (lf 3825639465) (lf 3825639465)) (node (lf 12765696389844703002698) (lf 1153024868229808142) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099197104318) (lf 8560172056890246201400) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095703) (lf 11677859886) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866527) (lf 1044959918857977888) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 1044953867785797652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522863)) (node (node (lf 11611234467) (lf 13825065014) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 1130531062570352702) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 6125057710773940551712) (lf 16980484301) (lf 16980484301)) (lf 3318163))) (node (node (node (lf 112711552835723) (lf 917511) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879694508) (lf 126458199326806) (lf 11879694508) (lf 11879694508)) (node (lf 14698569923) (lf 828740400520003598) (lf 14698569923) (lf 14698569923)) (node (lf 141303956299961) (lf 7010591507102250238000) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302675) (lf 9371783753541599313964) (lf 1302675) (lf 1302675)) (node (lf 11585104750433446281258) (lf 1022408384407977998) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810637) (lf 972859988789870612) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 7674701321951836094524) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1135006070465806388) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010416) (lf 846767996055027750) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243881) (lf 8560027923010472411158) (lf 62129454243881) (lf 62129454243881)) (lf 3506491)) (node (node (lf 90671650296583557193433100) (lf 16643981366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 140751447810128) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 6936804522011184791584) (lf 16040911055) (lf 16040911055)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 136351925076026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 972854491231715340) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 8117504229121800667168) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 10603642910) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 1144034160576168026) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215052822) (lf 6936696425724523053070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675347548) (lf 8560145030894435418160) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832607393) (lf 1144008871808729132) (lf 14832607393) (lf 14832607393)) (node (lf 16980091067) (lf 127558583386132) (lf 16980091067) (lf 16980091067)) (node (lf 122609976598687) (lf 828759092217905172) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211543) (lf 1153035866567475262) (lf 3211543) (lf 3211543))) (node (node (lf 56628540203047) (lf 9150548929844295155764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1876165) (lf 140749300523056) (lf 1876165) (lf 1876165)) (node (lf 614443) (lf 7010609507207108591638) (lf 614443) (lf 614443)) (lf 3408207))) (node (node (node (lf 319495) (lf 837764092583575557) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 13691125836) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 6494001588452941152268) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 6936804524210208047140) (lf 8389566517) (lf 8389566517))) (node (node (lf 1466515) (lf 10604118046) (lf 1466515) (lf 1466515)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248486510616) (lf 8560081961807954444302) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 115457101795695841518534718) (lf 1153043562209460272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777367054) (lf 113261375242286) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 1022408385615937568) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 999902477677985812) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1153043564893814872) (lf 3309861) (lf 3309861))) (node (node (lf 3825606697) (lf 9371981916323250487348) (lf 3825606697) (lf 3825606697)) (node (lf 1777863) (lf 936852083230507068) (lf 1777863) (lf 1777863)) (node (lf 8389533805) (lf 8117504223624242528278) (lf 8389533805) (lf 8389533805)) (lf 3227993))) (node (node (node (lf 13624254603) (lf 13690830853) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 13825343566) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027440332) (lf 7969885229540465754124) (lf 14027440332) (lf 14027440332)) (node (lf 17114783975) (lf 1153018272770555942) (lf 17114783975) (lf 17114783975))) (node (node (lf 14362591383) (lf 7527082324569524437036) (lf 14362591383) (lf 14362591383)) (node (lf 8120639513) (lf 1022408384273760268) (lf 8120639513) (lf 8120639513)) (node (lf 14967070923) (lf 1153030365788028942) (lf 14967070923) (lf 14967070923)) (node (lf 141304291885304) (lf 8191246182614638837816) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14966841503) (lf 8486529190285791756334) (lf 14966841503) (lf 14966841503)) (node (lf 139650796044446) (lf 1022408385884373028) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108608413863) (lf 140753058463764) (lf 128108608413863) (lf 128108608413863)) (lf 3473717)) (node (node (lf 12550791339) (lf 981902372551442486) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1022435875822960708) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 6494001599448057430048) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 25840603766799) (lf 125351842578439) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 139652339056726) (lf 3691421747) (lf 3691421747)) (node (lf 14832836805) (lf 936826793187508238) (lf 14832836805) (lf 14832836805)) (node (lf 141303956185273) (lf 8191183127821809025072) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1532051) (lf 9150503889449974857772) (lf 1532051) (lf 1532051)) (node (lf 12819325107) (lf 1022431474152505358) (lf 12819325107) (lf 12819325107)) (node (lf 52232909938767) (lf 738678302235164692) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 1153025970828460092) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 837768494254080052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1022425978204897318) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 6936768487716607623190) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 90673421238059478307602444) (lf 1144052852273938486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 1044959922616074328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040714415) (lf 8560118000500578123808) (lf 16040714415) (lf 16040714415)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 1135009369001164858) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 6493929530858903093260) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023635) (lf 1153040262600785952) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 112160789856286) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 136354743648356) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 1153009475066789902) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 1153029268558086192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18144022421519) (lf 98967723868206) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 1022408384944848918) (lf 16980091053) (lf 16980091053)) (node (lf 1004422578034032798) (lf 891809487940616212) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408159) (lf 8560226106682844512324) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427555) (lf 9298140896832749518900) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027664488512300269574) (lf 1022425979412856888) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941707) (lf 1153024868766679062) (lf 1941707) (lf 1941707)) (lf 3211601))) (node (node (node (lf 335879) (lf 1026915279751708679) (lf 335879) (lf 335879)) (node (lf 96218744414351) (lf 8486529206778466173004) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 7674638245168773726220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147495) (lf 7674692301558441803812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243022085866012676) (lf 8486529181489698734110) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 1144039658134306916) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 7674674275065304383502) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887647) (lf 8191201146618365050936) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966595743) (lf 117659421818926) (lf 14966595743) (lf 14966595743)) (node (lf 34638576082975) (lf 1022420480244023328) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 936856480001851412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863)) (node (node (lf 3154485291) (lf 981886979388424246) (lf 3154485291) (lf 3154485291)) (node (lf 1908933) (lf 1044938474623098940) (lf 1908933) (lf 1908933)) (node (lf 7315693645) (lf 8560262110191096102934) (lf 7315693645) (lf 7315693645)) (lf 3359067))) (node (node (node (lf 1400971) (lf 13825064967) (lf 1400971) (lf 1400971)) (node (lf 3288703017) (lf 8486529207877977800782) (lf 3288703017) (lf 3288703017)) (node (lf 6107586579) (lf 1153040261258608652) (lf 6107586579) (lf 6107586579)) (node (lf 66528305946681) (lf 1153030367398641702) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825410071) (lf 9371756731943835041836) (lf 3825410071) (lf 3825410071)) (node (lf 16644513972) (lf 1022424876948422668) (lf 16644513972) (lf 16644513972)) (node (lf 191323345494106) (lf 1153042460416114702) (lf 191323345494106) (lf 191323345494106)) (node (lf 17249042680) (lf 1153035866164822072) (lf 17249042680) (lf 17249042680))) (node (node (lf 8191210140627843072142) (lf 9150620984139798331438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228358177) (lf 1022420480512458788) (lf 4228358177) (lf 4228358177)) (node (lf 9076870068535266394278) (lf 7674566193072293806102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424567)) (node (node (lf 6862972516324592599178) (lf 1135024762163740726) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 140752723673156) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 6936768493214165762080) (lf 7584210991) (lf 7584210991)) (lf 3424615))) (node (node (node (lf 81604190059559036492267526) (lf 6641602572536254922782) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 9298194958719975735382) (lf 12148170915) (lf 12148170915)) (node (lf 14765670596) (lf 5903633721598635327502) (lf 14765670596) (lf 14765670596)) (node (lf 1153058410315186360) (lf 7231970450385677025328) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1794235) (lf 119858310889516) (lf 1794235) (lf 1794235)) (node (lf 4094124077) (lf 124805307432980) (lf 4094124077) (lf 4094124077)) (node (lf 52232909873183) (lf 855771894291628052) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326221) (lf 8560226102284798001212) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 918833287546896436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 140752723427366) (lf 14161600707) (lf 14161600707)) (node (lf 16712016101) (lf 7969786155846221561878) (lf 16712016101) (lf 16712016101)) (lf 3195205)) (node (node (lf 95119232770189) (lf 9298086856935755857978) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 5903597691702104670220) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 8117414157129253093408) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3391859))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 130304812916909) (lf 119859250413626) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 738667307118788620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 8117423164328507850784) (lf 958547) (lf 958547))) (node (node (lf 95668115988618) (lf 7895990176750040891422) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 14630649946) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 7674521152677973508110) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007707) (lf 8191201142220318539824) (lf 1007707) (lf 1007707))) (node (node (lf 1548449) (lf 11543642156) (lf 1548449) (lf 1548449)) (node (lf 4094074925) (lf 124807186710548) (lf 4094074925) (lf 4094074925)) (node (lf 69825364353055) (lf 1044923081459761172) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178773) (lf 8191345264005464424508) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 927840486801653812) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259950268420) (lf 1022424879364341808) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 893003) (lf 7305739397988488773654) (lf 893003) (lf 893003)) (lf 3211591))) (node (node (node (lf 106663500726410) (lf 3408255) (lf 106663500726410) (lf 106663500726410)) (node (lf 34637770711055) (lf 927853680941187148) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 6493974566855176880140) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 1153049058693939232) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 117658348077086) (lf 1543675923) (lf 1543675923)) (node (lf 103366241173668) (lf 138553901154406) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076798002144061571222) (lf 6789194530728616263694) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513899808129212) (lf 8560226095687728234544) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52231030448159) (lf 11677384750) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228341791) (lf 1022425977131155478) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 1044931877552914452) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 1153049061244076102) (lf 3244321) (lf 3244321))) (node (node (lf 2751782949) (lf 138550545711156) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1044959920468590648) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 1153025968278323222) (lf 1859787) (lf 1859787)) (lf 3408215))) (node (node (node (lf 1138699) (lf 12080021509) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 117661569302606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 7674674273965792755724) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800631) (lf 1153035864822644772) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447049751) (lf 9372080983420424912926) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 9372081023002843512934) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844770185298) (lf 8117414147233648443406) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881521099734106334) (lf 8191210153817619808312) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 9298140893534214635566) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216607263) (lf 1130517866417356832) (lf 69823216607263) (lf 69823216607263)) (node (lf 1044961022799544484) (lf 990906273405468692) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3522861)) (node (node (lf 3959775267) (lf 112157702848566) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 936853182742134846) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 8560289131788860375062) (lf 16980484325) (lf 16980484325)) (lf 3539291))) (node (node (node (lf 9887797121270329483268) (lf 1135026961187028997) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 119861129461846) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 738668406630416398) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 1153043561538371622) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825475609) (lf 102266124582956) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 140754333827084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 828744798566531092) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 1153043562746331192) (lf 3547567) (lf 3547567))) (node (node (lf 1319070) (lf 981883680853508148) (lf 1319070) (lf 1319070)) (node (lf 4094107681) (lf 140752723410980) (lf 4094107681) (lf 4094107681)) (node (lf 62129454243941) (lf 1153009475603660822) (lf 62129454243941) (lf 62129454243941)) (lf 3391803)) (node (node (lf 26941055082509) (lf 15301640246) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1022439175163199568) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 8191147090228696973344) (lf 8523735087) (lf 8523735087)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 125356808634426) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 846753699786293260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 1153029267484344352) (lf 974899) (lf 974899))) (node (node (lf 927837191354310794) (lf 9371756724247253647390) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538661720085) (lf 9371972930014716657754) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 6125039686479826386958) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 7969849220534656024624) (lf 2056411) (lf 2056411))) (node (node (lf 1810621) (lf 9371972904725949218860) (lf 1810621) (lf 1810621)) (node (lf 103916399665325) (lf 124809065988116) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612367) (lf 1044925280483049492) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293461) (lf 8560181067388035842110) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682631049378) (lf 8412679166894570913844) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311491) (lf 1044959919931719728) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 8191183113528157863958) (lf 909355) (lf 909355)) (lf 3375437))) (node (node (node (lf 565253) (lf 3539327) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 981896876469731404) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813078204559) (lf 6493992581253686394892) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 6936768495413189017636) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237139) (lf 9298140884738121613342) (lf 1237139) (lf 1237139)) (node (lf 34638441930775) (lf 17046683760) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 7969786151448175050766) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 1153040263674527792) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52231030431759) (lf 102266258800686) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341879) (lf 1130525562327777302) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 140749836845076) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 1153043564356943952) (lf 3195173) (lf 3195173))) (node (node (lf 3288670245) (lf 9298185932829023305780) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575865442498) (lf 882808887701962812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023323630321834) (lf 8191246163922941165590) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539287))) (node (node (node (lf 9597722763) (lf 12482723847) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 9298140911126400680014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010252525584) (lf 8560136003903971360780) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 17114800375) (lf 7674638259462424887334) (lf 17114800375) (lf 17114800375))) (node (node (lf 10604437650) (lf 9297942734051098345516) (lf 10604437650) (lf 10604437650)) (node (lf 3825639449) (lf 1022395190134030348) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 7674701296663068655630) (lf 14967087323) (lf 14967087323)) (node (lf 9408965512754617893054) (lf 1153029269094957112) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966579351) (lf 136351119769646) (lf 14966579351) (lf 14966579351)) (node (lf 140200551768223) (lf 1130531060557086752) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 140751984590868) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309873)) (node (node (lf 12550774955) (lf 113257214492726) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 140752723623998) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 6493992592248802672672) (lf 16980484269) (lf 16980484269)) (lf 3514795))) (node (node (node (lf 13758734477) (lf 16912449543) (lf 13758734477) (lf 13758734477)) (node (lf 1450158) (lf 14362214486) (lf 1450158) (lf 1450158)) (node (lf 14832836819) (lf 846754799297921038) (lf 14832836819) (lf 14832836819)) (node (lf 136905775456441) (lf 7231952435987167510576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302667) (lf 8043699245025388494892) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909034) (lf 846754801915494414) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2072797) (lf 990874387567788052) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 7969849227131725791292) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 7896044232040197341236) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969646010400) (lf 1022420480646676518) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66527500754985) (lf 7305658333195195957270) (lf 66527500754985) (lf 66527500754985)) (lf 3522875)) (node (node (lf 90673421238059478307651620) (lf 16912449590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 140752723771472) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 7010591498306157215776) (lf 16040911023) (lf 16040911023)) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 138550948364346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 1044912086343385100) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 8560226086891635212320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 102265185058846) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 9372081016405773746266) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 7674566188674247294990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832607373) (lf 9372080991117006307372) (lf 14832607373) (lf 14832607373)) (node (lf 12685058221) (lf 138004279394324) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579551) (lf 846773490995822612) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 1153042463637340222) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 9298122882434240004148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369609413) (lf 140754334122032) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133264657432618) (lf 7674692293861860409366) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975))) (node (node (node (lf 581639) (lf 11543085061) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 136353133035596) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 6789194529629104635916) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 7674674287159932289060) (lf 7852564533) (lf 7852564533))) (node (node (lf 1728659) (lf 136350046027806) (lf 1728659) (lf 1728659)) (node (lf 93696104730989123407855638) (lf 9150621013826612281444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510616) (lf 1153018271159943182) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141304358953199) (lf 1153049059767681072) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10805829783) (lf 8486430111093989425198) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 1022413883174158368) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 1044938474622779412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 1153049062720471132) (lf 3162407) (lf 3162407))) (node (node (lf 7046832169) (lf 1144013269855240244) (lf 7046832169) (lf 7046832169)) (node (lf 1908935) (lf 1022431477239513148) (lf 1908935) (lf 1908935)) (node (lf 7584194637) (lf 8191291199919214952470) (lf 7584194637) (lf 7584194637)) (lf 3277145))) (node (node (node (lf 1171595) (lf 13690830855) (lf 1171595) (lf 1171595)) (node (lf 3288719401) (lf 136353267253326) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 8560226075896518934540) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 8560118003799113007142) (lf 17114783959) (lf 17114783959))) (node (node (lf 117658348609682) (lf 8043591158634331406380) (lf 117658348609682) (lf 117658348609682)) (node (lf 94300641405253634983526424) (lf 1022413881831981068) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956933029675210) (lf 8560226076996030562318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304291885304) (lf 1153030368606601272) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 105014031999119) (lf 1026916380069101614) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 1022413883442593828) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 6493974572352735019030) (lf 131407143297191) (lf 131407143297191)) (lf 3522869)) (node (node (lf 11745452171) (lf 14362001462) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1022438074846249028) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 7305658338692754096160) (lf 7584211047) (lf 7584211047)) (lf 3457381))) (node (node (node (lf 43432789811215) (lf 126451354222599) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959857203) (lf 8486529212276024311894) (lf 3959857203) (lf 3959857203)) (node (lf 120960776290500) (lf 972855590743343118) (lf 120960776290500) (lf 120960776290500)) (node (lf 141303956054201) (lf 8560118009296671146032) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1794195) (lf 113261241024556) (lf 1794195) (lf 1794195)) (node (lf 9224227824150620029098) (lf 1044959917650018318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 792721498568917012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1153029269363392572) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 9297996781644673400884) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1022431475763118118) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757368004648) (lf 7010555464011580047382) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729)) (node (node (lf 97318390292645) (lf 112162668904506) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 140752723837016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 1153022670414479392) (lf 62129454063665) (lf 62129454063665)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 1144016568390123578) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 6789077436038792790028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023603) (lf 8191345248612301635616) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 918821192918990878) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 138553766936676) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 6493992582353198022670) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304224653501) (lf 7674737344151785357360) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 34636831121431) (lf 8486313017503677579310) (lf 34636831121431) (lf 34636831121431)) (node (lf 1135011022429913260) (lf 1022418280549646358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144036915530088606) (lf 936845484885409812) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3490079) (lf 7969930297422576746566) (lf 3490079) (lf 3490079))) (node (node (lf 11678310562) (lf 125356405981236) (lf 11678310562) (lf 11678310562)) (node (lf 12027736546106338197510) (lf 936849884207251512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941675) (lf 7674701301061115166742) (lf 1941675) (lf 1941675)) (lf 3244369))) (node (node (node (lf 204817) (lf 1035922479140667399) (lf 204817) (lf 204817)) (node (lf 105015105904783) (lf 9298185946023162839116) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 7969786150348663422988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 1153024869706203172) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086067363844) (lf 9150611968144450551838) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3825655861) (lf 9298276031209849946212) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 8191183109130111352846) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887615) (lf 8560136028093227171896) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357582479) (lf 9150548926545760272430) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 1022421579755667488) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 140750642249748) (lf 130307766132933) (lf 130307766132933)) (lf 3326247)) (node (node (lf 3020251171) (lf 12482723894) (lf 3020251171) (lf 3020251171)) (node (lf 1777873) (lf 1044959920737026108) (lf 1777873) (lf 1777873)) (node (lf 7315693613) (lf 1153040261929697302) (lf 7315693613) (lf 7315693613)) (lf 3391835))) (node (node (node (lf 1663115) (lf 113257214492679) (lf 1663115) (lf 1663115)) (node (lf 62125695672361) (lf 1026933972255146062) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761491) (lf 1153042460281896972) (lf 1761491) (lf 1761491)) (node (lf 66527500640313) (lf 8560226090190170095654) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 11543167020) (lf 5972893719) (lf 5972893719)) (node (lf 2031801) (lf 1022425976460066828) (lf 2031801) (lf 2031801)) (node (lf 191323345494092) (lf 1153043559927758862) (lf 191323345494092) (lf 191323345494092)) (node (lf 3227907) (lf 8191327247407931654200) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1135002771931398190) (lf 1318945) (lf 1318945)) (node (lf 4228325425) (lf 1022424878559035428) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 7969714098252183502870) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473719)) (node (node (lf 1417261) (lf 14630469686) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1022431477910601798) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 7010555469509138186272) (lf 8523735143) (lf 8523735143)) (lf 3457383))) (node (node (node (lf 81605370651179753903570950) (lf 6862963501421172195358) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 1144031961552912470) (lf 12148170899) (lf 12148170899)) (node (lf 14765719748) (lf 6051207674188580175886) (lf 14765719748) (lf 14765719748)) (node (lf 1153058410315055288) (lf 7305757426680649449520) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550660243) (lf 981879284283686956) (lf 12550660243) (lf 12550660243)) (node (lf 8389107771) (lf 124805575901204) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451359) (lf 936836688792256532) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 1153035866433257532) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 7896134304032744914996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1022418282294476848) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093924) (lf 8117360108436166410262) (lf 136355080093924) (lf 136355080093924)) (lf 3227973)) (node (node (lf 103915728511141) (lf 117660227125306) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 6493893502061884063756) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 8191201133424225517600) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p28589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc356509390421de41b64ffd8d063ff434b508782f2421a848c2770521423e81a9084a11b118423e508b85221f5e3eb87f70ea942260e082fd205d421e31b85250b7e094c0de83070a7607bc3a1c7d510161d0a842c275057e0ad2841c62908f542063a5876a9eeb3dd430b507f834e2dea835d06b00891f767b887728f2f1f744058796a0fb13b4206507b897a128a83cc7f70fad1bfe01888110dfe01fa377c8030dde0112395c7a302ca1dc4395504588a241140225049808a41240bd50778c6616ec29282a5054605dc17c853b0d2e41d63ea880b103541ce37f88110e460592838c233034141be3d8871390221c4a3fec8190ffa185a378c6f1008941b63d9870990261c22835d04d0dd941a605380caa0cf419c52d84f514e9419e27b84fb148d3e9e5468a4d0a02299a37bcfa70ded4196321864b13e9418e13b827912d9418615b88290ebb202c3ae505f8c6e1ffe40587ff0c2d1ed640187b4a0bb1c8c82dc8110dfd41660b290578f6a200c393505586520cbc4e150538c86177c25484a709e60e6435a8feb0a9941463ef876aa09f1e74826c8130ded412e022817d20931cbc37646f18de202e43f6870c9f5b01147d687b6a08b411437750478f6a4116401879ea087011437887ed0f6e12e2398c8030e613d0e7a1836ca083070418282ea9ea71a2c7a9476f85d61dbc266503f86fa0ddc23b503d85060a041ea4ff58d1a17cc7fa476f8ede1dec3e3503b8d1a19542f586c8a0731a2419d9004a0571934815501f8d1e138c35041c78382071c0bd4f558d163d5279dd01f0d911ea640587a88f2b118479d45978bb6111c2cb879508351e6e3e7879aa06f1dec3b750358ebe1f7e3fb87de9f7b165c7de876a9f771a2419d8fbaa0671a2413c833905cd208e41187650d5f1a14357860f05cd40c67b88814a05f1a241918fba9eff1a24193902f05d216547bf502f864e3d1a3c9c8250f253f0e2938fc2a05b190c2ef86aca057031c15d502987361532813c3d3080d409618a869109de1b6c35247e99f5a01123cac7e910321e52811c45909254086348834b0d991ba637487408f7b17643de501f8c3e0bda80ec5d90d591fae3f58596a037195c36348178d06191435846e38dc6205a80cc4470bf93f5634383c90b823f5280bc1d50b5d4056042843e9fd30e5c20347bd8d0e400c3de8fe8a0271a440ea834b0be60bdc30f86cea01f17448075011895e11e2807c06f04291ef63de86ad0dd2180c40a8694a01b20943de4fe98d0e1324263858d1fd11ace34286b2a01713bc35250098bca1aca803c81710321dd2802c6470d61400e3418823104e1ba437188150f7e132426385870c0e1a52800c0af01ad3fbe2318fee9fff1a441a686ce89571fbc2fe44a58956187425243db87be0f6c0134ffd8e9a3fee34286430bbe1aba2a8c5270aa13fe629785ed075a19642b14ff787a63f5a7fac34b0d913fce297853303411f9e37487e70b2d1f162cb82290fd220643a446e58dca1f127f8c5c109b63d9627d86851fe21a5440a86e90f7a208c7b24ff189f60f342f286850c06181c3568f6d09890f6640c87be87ab0f641ea80269edb3db43df4fef816e009a7f6c2630bf53fae7e388289fd318343564fe78a6214cc0134fe58c8a14043564fe3903a1e463fb87909fc3111421f4fdf8202009a7eec5fb1fb7205c40c87f09fb33d043f74fd78ba237627eac8270dc61efc41186e9102a136c34a860709893f4e2ec8fd18d0a1aba7e7c2630bf93f3629685c70a893f2e0ea824a8e9b3ec441146e78dce1d327e4c36505693f1e40587dc9f8b07141144f4b9e96165a7e1c39b0aa13f0622285fc9f7f165c3e18fbd8fee1faa7ddc27905cd3ee60e2827905dd1ab634286ac9f6f11142fc4fb5838a096c1144fb38f7a3ec641288148e971fdc3a54faf833e17bc7c14fad8fda1bc27d5c16d03193ea63848fa790261c927d2c27b05ed3e8e7d18ddb037237a27d1c1b5036e37d22abc52f0aae16ba7d0c16d0315376634881cf0b5d00060098001070537366e68dd9034e374a6e6c1ad036637327cfc1a9036e37627cec20d080201c26e7c1b70366373a7cdc3510be60d527ccc011000206c40bd4f979c4e3e562fb8e189f2708141384f919a121b046824f8f9bce1b046f54f8d8a5e1a3432a862a9f170a9c16c4f89853e0b627c3c111054d3e1633a82de8e5f204c3974f8382da068a3c2c8110f093e0634187650eda1ba437288150f8a131c26486070b0e1a727bfc61509953df63428647068a1ad27bdcf770d3a3de640a86e90eca1fec17385930c2d3dde2c185890c2e0b9c7bac7ff10161da27b9c5f508853dc641287649edf1a1413c864705de3d643574f6d8dc6209a7a8c5250c6e16fc7a84f6b857e0dba7b4c27b054d3d9e345831d1ea5150e29685429ecb1a142f283cd0d5a183426247798dce1de2098c0c702613d8e34d858905cd3d8634784670a120f7426b4f5f830e3d7629683970a913d6e31a85c3061a1a5a7a7c2e90c123d3a7acc8270ecf20643b34f5784ee0b9a7aac4ef0d413d4e27786a89ea305e429e4f4f85d6162434b4f4d8d0a1ef43df86e90dc6205441386950b021ab27a5c8190fd13d2631882d10cc93d1e34382ea9e8b094c2f3833306da1abc7a1c7731e8320944114f3f8b860c2c34d4f3d86f60eba79dc4e309ad) (ReplayFast.packedGroup 6 0xe6406084a9095e12f455586410c5a45b61638664a2d7064c0ca856315450bce179862a93f33f544fc4f8184f23e028adc6350b86456a8b4c5c11469459e08782f6a2cb193c36549f989da27e28b1c5e51ef945860c382a8a2bf061c2a2515d8c9606544119035a06a0ad28adc30d0d394566293864b0ffd455e19c8a1ea007400c35851558aca1572515c4c9098e0f2422c8a2a944f0f341e48a26a2a701ec2f4822aa2a31bcc40a514f8dde1c0a8a6c5ad0429452e063864d2045452613c82e89f033e04174514785221d5e3ab8616a28b0f4c28e51438be6075440151418b2a133289fc25306d944f622f8478a2773ecc2645139871a11da89bc06f023144d613d82a2a2671c243755131830e172c2a4512f87ae443a896c5cf22570c74354512985fa070417551278f9a1da2892c3bb08f9448e0e782f6a24309ec315511f85a20a4a88ec6e5105a1ac288dc63b0c5a3d3288cc5bb0c661a5288bc4f10d5144560e78fa483b707640ed8fee8ac319442b051138af23dba80fc7950b3a407a888c6550bd61b1a887c5d100de102a886c5c306161a5a7a6cf4d098a161c2c686950e9a1ab2885cf41098a163435651098aca19ea878c6510a5e0eb422f84bd21e1440e2b283990ab515862bc85609daf3b5c2468d928ac3156c2b085990bde440c0cf51078e9a1a5a882c5ef0ab5440e0b68544a20309dc18190faa1ff138423090fd872e11f287dc69721f340c417450f78bd619541da83c30ab543d622f8476a1e7117c31550f18c5612a405880cea1df0f6426250ed87061e0c02250eb8b8e1a82874c62f0a71439e3d28804a1cb171c2a150e380ae021a870c6e3100d437e31785690cc54376125824d03a6068a86dc4d90989436624887a90f81435e0ea82f6a1a7434c26450d580ae023a869cfb30d393fa62e48fe8a1a3015c04450cf8be6433632786c6a1970f5c27084d6a193171c7aa50c78be61b3284fc5c10d293dbe2e48f6ea13718b483bc5c109b641047d98694a0d31e643e150538be2406a822c5cd09e21a82820c45909b640a61e484c4a00b327408f8c8c9f730f342624f7b815e033a7bbc3c909913dbe1cb85429ec7193c7abc5f10d8d10ee2d1843a9e9f15a43304f458c6e426a79fc68520a53cee01b9044904b1a0c83b476f8d121dba2cbc3c70b2d20663418f7a90271a0c7b145858b0a3dda408c6831e9d202e3428f449013192481448038d1a3cea400c33b1edd1fee347909e8fef1a247ab47f5806641a20e3c02d038d1fb634490408fd71a0c79f47d9866e3ee23e9c68520090bae34482ea8a73149429c454d8a4e15320bec02d02f905fe016817e82f700b40bd4383805e0e0a1c2c02f0709018e014806280cb00a403240678052019a065c0330195032601980c8817700ac05d407d806201f2040c031010101fe018807e833300d40cc4197806a065a05fc02b017d0e1e0178386833700d40cd40bd805602f205cc02b01710e7e01b839e874300dc1d0439d806e0e721d1c03707451ac634286b08a9f149c2a747cf90321f4a379c8250de51e9641287d88f4320943d24759904a1d6200dc7ed00351e063f687808e671fb439946fb8fda1bea382c7ed0e091e2e3f687a08f131fb43c546df90061b7a3bfc8030efd1cee401873a8e17200c385477b90061e223b0c77b0ec11d5e3bd87568e8f1dec3a347218ef61c823d6c7cf0f591c7e3e7871e8fcb1fdc3f547d58fee1fd23e6c80b10111d4e40587528f97202c3ea47718ee21f2a3c1c7710f051eee3b887e48f471dc43dd478d8ee21e8a3bec7710f191d3e3e6874e8e7b1f3439e47358f9a1cd239bc8130ef91bd640887368c2f200430b46f38ff6185a022c6f500891bb637980448dd71bb402246e18dd6011200dc6e100351b7e36f801aa18b13fc1a082e90c2a1a1417585950c1e163c35a87bf904e20643df84cca0131a1480442e78d120b9a177c68905dd0ba634482e885db1a2417646958d061a5234ec6830d391a6e341869a8d6b1a1435a44c98d0e1322266c6870999131634384c4898f1a1c26344cb8d0e132a29dc5250a7514f6292853ca04317cc810501b8d1a406a805c68b20153f962f28fe49f4b1a447d246cb8d1a1b2a364c68d0d911b3634686cc8d8f1a3436346cf8d1a1b3a26bc68f09ad1e5634787948d4b1a2c35241758a6605d21bfc53106fd158e29785628a8b14b42a245478a5a151a2b0c52f0ac1157e297855e8abb14bc2ae455b8a5e156a17bc69105ed3d6e3418f5a8a9314b42a446a98d161aa2353c68b0d4d1a8e34586a28d431a2c35050b18d0642c2855c6832155430e04f80a31be1430602d85ae92bf3adc757865f1cf1244e489825b04c6233a489c95f04a6244a85fc5a903b6076431590bd88d211ac01350bb9c063b041b58e8aa173046485bc05100e142d621190b380b60222858c6870d12282a857c5bf02f207ba856ca8b09fe22e2855c6870d0a2a5a854c6430c8a29f2853c653097a19fa852c45f08f5428e52c84fb1515428616c867ca13f1184315509d898219ea411c5270bc6192c0ca854e8ecb1a0c41146e98dd21d9284dc5250fa21d4429d82910aca0af433e50998c6616ec34bc6830d2d425e3278ff48eab1d543a2c7f70e893ec60e2902e8d331a0c34c4f57838a3d5a0fcc1f90b5d208e34b8fb110451e663fb8798a12b)) (q (ReplayFast.packedGroup 6 0x2bd60498af4a57317dc5a24f678b9e3d9a83fc3ed013a019a5b2c0d90193029c0644b5596aa41fc5b252b7851e469a95ac0e901c22c3a5aec70d01712c1e027808695ff2d74583828915fd2d76145828d16b94ace15382da96ab06cc0d68b54a09305a482452ada55a1baa958c09901422b82957c6ef0dd61be48f5c70923d54ab638480bea55700ac0178b08a55308dc13752a7809e022a5b4cb69171e06a45bd4b69836e06b45b447178e2e032a57dcb0b091a2bea952c0cb254741bc25952a181221fa294fc2c712d14a7694d8a990ae22a8a94dc5690ad62a6a94ccf710ea12c9e01b8033164d4a5e296853303194a5621591cea11f192c1958823032a423a949c8270ece0ba2948cba706d62e3a947c19516e14a3607d80f7004d4a2e2ec863b1fa14a2627b89fea50700cc9418c8c9f5b3eb425952879f5649fc942c5cb0a854a0e01b8cd5076a0ec423d928188be1194069527f82da06220ecc28103b20bda93ec19f0ac548ae317922aa4f719b4315527988b2133293bc6471fa149d6297865921e51d5e0bc87569013149c40452739f66132a938c5f10a323ffa937d10d1fb63fb2379c2750c9a1bca936c2631725412e0d9904aa4d7142c36752699bc638141af8df0a4cf031c6dd47a58f4a205284ac645212949963718696a4c7172c10a52618ae219828eac1cd03a2475292fd037105e3f4292ec32f1fa1496e2b385d71fd949669148660a4af1984873854ca4ab09fc15352539fa2163c17352518cc6493e3e687f2a49b098c0f7509185a24242925c6590ab53fb62dc8feca49346a47e84757a38209d43ab52478c3a0ef433d52458bb20ca48e5524381820ada920c6090c06181c3ae87a9056e124c15e84af0cfd48fe2228600a47b0b1c191908924771f741b6523984c60db291bc1c105cd48d62b282510bf548ce0b6819e9ebf17447af521fa43e20aa108c1870b960842918c7cf0fe146f68de8828a45f15c429d922da452198a915c5710a7148a63e78806a44f3d047e8522584fe0a8a911c46109ca11e2910c5670a71487e3ea85faa43b18d41818696a4373f64356515f8b96457a85fc691217d48663f187610575485e05980b10c5545d61e985f522e9483690686e0881f029c05d4409881e1674204472b81421cac22751fd86ea02e48fe8382a42b152c0cc5213830648462e58544a41f0284393879f02ca113c08d8411239d1cfe2a5819907461df439f520d8e261bd406481970236086c043520b813200a401980a70de111062cf85ad081510ee21d84409b5f00dc0198dae8e9f17ac36742698dda1d3c134504b806a00b40b4904b03321bd4370520987820efc903c67b05bd481637c8064a25f139c89752038c3a11e2900c5f3069e1b328ffc5990b46102a8bac5d122e947f63c18710a3f71dcc1b7504b805a159c82551f99ed6401c8fbc5b50c6a0c2434b51f58b9e1aa28f8c0d9014e04ac05c91f100fd47ce213808aa3e31c2c38151ef814e02e28f6c04700c547ae05d800f00c50b7633c82dca3d31be403151e7a32e02e28f2c0b50c55478e08d8f7aa3c31c548efc709017147760078064a3b71bd4396470f8e6a1c3a8e8c04923a147668268700a3af02ec8cf80caa3ab09fc01351d3809202028e8c07f0e02413403251cf809e0222357cf411ee21aba8e6c7750ee61d9c7a086aea3971a248e487e50ed620ac35751c98c16184c8e3cfd1238b3d64173519d87b646728e1c18b054d470613a82bf0521236e4bb82fd11b523ae18382fb11d546fe0278070a37b1f34331480f8f5a203a88dc4f7223546ee7f7847aa37313dc54151b78b023f428dac64d04f2206283ad0750a7146ce30782e6a36302540498de2a35f028404b8c90a35b2acc2b48aa0a357071411551a98f9a20a28d3c16902f54696100818aa3470c2c17f830911a546862768478a33f1c2438a519d8bda16ba4fcc4e513f1450e1969142a2b309d48ac49f993f22a1a8cdc1d51f4946660d987e8a32f1bec386519584ee0bec1744a2b8fd228aa8c3c9a3153605e44835143818e19348c94f818696450a515c7b7096927e627789f8944f170434d49f9955a28ac51389eb09b23e0450f89f92301289e8c384d909da289a515c4c3023627ac51583450fa63f542768a34a3270afc8c8c275056d462e08790d6a30f1b948c3918a9f030cb47c0518d839e0c4c17b5187905a461a8c5d18b2319463e06382b6a31b27ac556832d09b23e04509518b8986046c5158aac90230bfc408518986a21b227c0c2ff1f011a8e2e786a2a30f46044f551858bda19641d6855aa30705e431b853aa3030d143e9517d8b2a0bba1a3c34722f945fe18187f6a2fb179c359517b8c7a1ffa8bcc33d038a0bba8bbc1cb042945d60e585aea2e70264033517182f20a428b7c5f306961b3a8b5c187054d28ae5158aae9f4b0c447d24a2b89b245ac36084ed146a17045158815201a289a515c7eb0d2a1a6c483863505f245ba513ca2b0992144c5134cfd821233f28b7c1cf1f4a268a85fc27b217e3e928b5c9eb065a45aa7b5c3091ed545ae26c89eb09da45bc28e8a2b0be21f043ae87a914de28d4063864d08b2125c1cc917122d6193c84d8aaaa2d73fd48b5894ca2e3193415d860920ed45be4f585130cae117c5138ff509921f0c3e087c70f321f343908a55129a01ec2f48421026a) (ReplayFast.packedGroup 6 0x46a494547478e8e20829abd1071fa145fe90e903122fd48de13b8301246d4d5616086410cc54676297919c9e7f149c79f53418b6a4d0282bc0e920ad4bf606d92fc896b039425a52c7806e4b1a962c0e12589491e23892468b2f16dc2cb525f8c8e497a99dc2fb26754c5e04c9316849b16d412652dd85fa4b72979c09925e54d4e9448a06a417036c90551c98b1647229a5c27926954d262f59348a4ef176493b531d81c64c72975c09725d5032e06f80caa56f069c95b535181c202e28e8c09123a148560d6921493f313cc4fc50df8c7a437a99ec5c92679445e18d9116a5bf195c96f51a7834e469a915c5b3245544ae2e3912aa597054c96548098bc220228e9c09123a546c604b91b0a35f028c8d751638a0e458a3fac0d90fe91f6634487d8a50700c4941474f8caa1d3a9a7c5cd222d3ebe0b68faea69b17d4042824ea4bf0cec92f8fbaa697070419d82e6a693195493e534785f6096c99d5345823a048465f53438612096c84991f6a63309fc98c5341a20e49da99fc2c70cc542463189090a67b13c4895533b864a48ec9725339863a1a9a99bcf7105cd4cd62c08589238d157e2f7855ea667080413853318ffa1d6c15a532f809e473c2fa8086a65b00cc06f86eea65706b429b816902f94ca62fa826e8103004c040532783ae090c860532588564c8e0a990d0a643167421f477f8bea10f21c1c02f0efe1bbc0068382a63f16942d68442a63b0a3405f46ff82ca4b14391800f0dfd4c6e02f805d0b5d4c6613e8026a62f105c09291d0a62b17041e484db07e544863489120a62717cc1a786c8a6230c24168909921c2437a91ec2fd24794c0613e827f07b537666ec92f581f203d47f352d3878e0fca7edcfdb0bf9093612d85fa848b09342d282448457177411552d18b8e1aa294dc82f0d654a564138767229149d640e90790a7948862d99220a3cb119c28584d6a3bf16d490e4801838a20028ddc5110d95032605380c89ebb03648f74e8983be063a741c0a501711cfe04480870822086c39f40b7816e479273fc3ef1c5f01247174e7d8b923d72717c09100c930e609d816683fb07f42d74b8582d2065a2a9d29b154508660ac9294816302bc2a98e830432345c05880a51aea00cc37892d3091612347438e7f07663a04050809d012e377461c8ca90866051c8e74b838fd21ca40b245538aa60ed473f4553a60200dc2a98ddd0432345c05880a501421bc22acc66b242d154e10c8d17077e3a040578d7500660ed473f80a5077639f42a980b1014a1bc210ccd1701b24c42107c20f0b3e08622a9d1fd013a0fac61c81131d090b763928164831b007401191ba8163008c0588e6b035639340d180b11cd606e47448023003a3fbc0d58e4d17062e142a991e481630b7474481b31c5e008c058818d072a02ca058c02305ba3a240d68e4d034606cc717801d1fde010c0528b83170a0a1c13f92ef24ea345c2ac80bb1cfe1c443d180b125ea3a0a058c0b11aea010c98942dd9a2e0b741db8e7e85bb02c46ba92d1050e0b74741848d05ba3a0c02180a505b6196c25ac4b523be1eca989c48d09654b460588d7525a20f0c74152d1891a010c968840e81670624942818c816302cc73580b105b102ce0118b83170a06ac0dc8e4d1d124c5c0d140b1816202cc5c18b85262a39340d393131c5d4c5698a8e8901622e0c5c293178aa6485a98ac0b101662e0c5c281b3037238bc7359313a5de194416f40b1804602c474481ad262502c65c18b85242e02c4151866f05bd4c4e0d18e4ca62302bc6ba530f813a0fb4032530d826e033a984c0e102424bf28f0c6570a264b9a064c0d923c2032297ad2f5020a042461c93091aea4c2e09b80d4a613345c74280a701b202e4386878b0df60efc740809d07de01940238049195204e40448411089e3a02982c13d02cd4c0e024809100fd4be608d8166a5eb345c6ee930325f23a1c08d92f517062e14982811900a24bb46ba8033023a047c0538ca91cf6473c04390b3086e10ac120823f1d0239342d780a101721c2c90786f107ce069c038820d1c5d4c166ee930325f23a1c08d92f508ea139473e851d25da4c146ba8e81023a10ac6545307a42e0342982c10d25da30e46ba83ed023a029c8fe8ca9086639fa981cddd25ea345c98192c525fa02940698d74a6070284980c3bf1d014bfe208844ea5fb029c96252fb8296035297cc11b02424be2979d04d0e6e4bca97cc0d51ae94bde2f886cca5eb038468b52f387e20e0c0098064a5e300dc37752ef853618aa976c14f25d947ae82691eaa3bb1e7c3ce870b209a477405d405580a601542d752ed89320352975c417024a01fa378c02b0de14ba601580e50de110b60a890e28847108c21685aea5cf17c436752e585f60c943fb52e3869e067a970c62d0d2d4b7e289916ea5bb0ca40e086aea0a7144c82952db8c8e0cbc15f8f431fa110d618c91f4885f10bc21a85aea5b308c411d85ae83eb053c06a40cb891a032a0f6c1ed0b1207d282bc16520ae12ca96bc02d01be00cc8cc52d581ca4b4e05c92d1a0da12ca859c43121654b3e1d7802101154b360d3816902fd4b2e21990d0a593117c25e847aa58f1e243f4800507394b160b28fa901714b0e11a81a1003e022a960c02f0fd14afe2468b30a57b015c7f352bb86520cbc4df4aff95fe2d645cc828f1605))) (q (q (ReplayFast.packedGroup 6 0x7042e2c3c70b893dd62ca85911eea0bba8dbc6830ffa1ffc413881b236d520e19c8279275152062b5854ca8ff3db484a547d8a5e15fc5fc47438e8642ba3ebc7d7052d471e19f85e7038a471a354c31b0d5151ee2dc85b711e151e6039824e8fa33dc43e8526ba4d6168c8f254778bd20f1c3f353d5879a4f52a3ac6c90d9617c428e54738b4a08528dbd1b70d29494e7a08f7124a551c62ef8550a8df13dc453546d8ae22a629b5c4e726d551ae08c8051020551a651c8a59088e2ab2a2ed45d12f5507632b93132839519e079941ca8cb0d9c7075463941e0bfc54f546187c20f8c013545f89d210d2a2ec9a3088e260aa2dc6570c555076a0e8f9b282d516696e8740a8af05dc148480b85a218ec4055455853a18aaa29c10f09ad514636e86caa89f0c8c4f850078be649aa7bcd0071ef1513628792e6a4d7195c935544b856e03042535437866650daa24cddf1aee047465554478c3e1b3aa22c81f213d1f1629385e3032a1f12a21c6db0d490c7618e88d8a8831414533543fa7ea24caa1ed40b120e094c4a6542da85a25cc1848a16a87750b476045938d0a164aa1cd33526b53f3e2dc8fcea82b1a243b39414a86f179c7e851ada35a2aa2a1ac5051159489e913881490170c1c40554339eda3ee28e4c7692391164e2c986170ffe40dc8e4c82924a5164e2c991c8a84b509450c9431866624baa14d4292862141c27f8a4ca8632a3427e8a5aa85f057402b808aa85b0bfc17d89a6a85750ac4d38307121550ae184830b11b150a645d88ad09f62282a13c4fb13f55096194832512a5508e17e890aa8431a342f99016a83f0f5c27391e4a83b195c28586caa837143c7ab541981e21472a0bc50b203550569f387fca8270c9c8ca5411864e0b9a7ffc6570a2e3ffa175c32705d5503e4a0940d84f60c449ff4f7986163de2807c1cb201d502e131825b119550261a794078a324b9a893d3c1224e45b2a02c2532675500e1919090a8034e9420653f185a24fc29ffc34b21ad4ff62f5855aa2f7195c2f9917aa7f70b444d153f9869e4fde28c874ea7e7096c9f953f585a24d1a8bdc51722f54fce2ee85fca7e30c1c91753ef8cae128a94fc2d1253d4fb62f9917b869e1b3a8b6c64122d932e66f9832d0d8237bc65c811d1b0944fe293917a9ef30cac89f435781e20d5a2c2c2ff0d060c8c13c864d0b0a3de434b53eb9ee24f9a9f4d3190c554f9e2c9861305cd4f962e8806f27c747041b6817704a2084a827c09d209e01929f0c5410ba5463e326918ea7bf15941c08542a7bb0afc91c53db8ca2156a9ecc61f0d0115162e48544a7af40c488653d58bd21f929e9c2bf05252b162d68212928b175c56248ff91fe094c4a251538662454a827d04f089d153e2eb856b0c7a153a91cd10d200e48e2870d0e123ed4f4608e8164a79f41cc03f53cd9f5205929e5c56b0c7a198a91cc30b24714f262ed85faa75f149c9d752d3888e4b4a9e3c3e307c24c64013818105414f1619281c505d54f0e8449127267d4f061919148a70b119c315438f804a0e3c9c253bf8996165417553bd8bb64ee288bc5cd222d4eee1b2836b1c0148be2dc81790ae248bc29d860f21154ee622385f8a76f48c42fc523b85fa48ec91b4fc19f82102a9dac1bb205d4ece1928e7aa763175c2b5924ea75f19243ff53ad8ed645563a587d5045217ec0c99154a6cf09f49b353ab8bd619542ae53a98d121f043e387ff206e164c17753a7a47640ba9b3c1cd26cd4e962ce85ad042d4e8e131923c887f10fc1e287e487d30fa42fe53a1824a32aa51fc5b70b6628fa9cfc3d30815226e05b81029107226c17e8882a73b0d248cd45c58b8a1f929a2cc650256338a6ffcc951ab604ac6ff4d6186d23212664c37907c9326664c8d610256387a642ccc91b3204946424cc9824204746644df3a68a37cc6ac812b19254e6e0c99084a68b4d146c78125190544561879114a033176c80c539982424e2e0928c8095930b1c0ca938a958b15ac2fd4ac39966033c08e8d8095772b2455d8569158510162b88ac487f70fec20285aea45f16cc91753979d7239b41b48deea72b1d6440253938b32168c20353918702101a9c7c5dd0bf53b7e2bc86510ab93b4e022878d089d25862b281770a8923464b088d112290eae1d5802692c3098c12989609b173b7c6c5848f1da5234612d88d0a71b0224127538b8c7a175c2b5854f21ce198a9c4c5b903e1493e7f6924f267d4e1e2a283bd0a914e160c48548a7071f7c2a84817866a141440b50158bea40529c0c32f24ed4dfe19a84ff0d6143be84a845909ee43bc413537d8c5e4db48939148a6f73fb49bcc7e70fdd4dde0e2827926eb06549b9c2b504524dc63a5875ea6df191c7a08f711fa2163c817536d8ae24cfa126c5dd049911b623683e109ad4dae1eb806f26d31744206533f8c824cfa89dc3c909b644ec88c5349a5660a821bec02506fa4d229b3c18102e940ce34b903120654d9690f863b06ca4a662b891bda37a4a2a90fc5d90b664a2c2b8921ea1230bec0bc9237253242429b1c2fb0b664d743749236a6c31764183826325b54d7e17f81c5213240c4817535d82f20704926535b85fe1a5c40a8f710652191c817858f26ad4cde40a858f266d4d6627f86b30d62163c2c6860d0edd0d1e7ad874d068d434e1e484db21a5494692885faa353) (ReplayFast.packedGroup 6 0x117c25e84a6a88b0fb40f6543b8c9e1b3a9ebc799084141260d39048a6fb012403e51d5806a1fa28adc0d5019e194c90b49618c621d4c3e691c112c250ca447c32d111d449e1b18eca8eaf0c1c3ab50dfa2b60c340bc9493103543261ab918c959713e483b4a81862244d24b1c6e52889234622c84f51f71000e95280031f59061e18b9131030e45ac1c891d48c2f2a0430b46d5814e1bc230bc2c706460b8c30b8353015a196c4b186d51ece09b44688e6d1cf60c6c16d496385f20c8c171861706a602b432d86670dab258c36a8acb04b609bc74b4d3b85fe50ea560d3d72111185e30b8a8185fe18b413c8323293a02b4557491788b21612487cfcd24fe157230bd0c90c2e02b4487863128fa26da487d0c90c2e2b0448b84ef15020be405682c70cb6437c9d18d3b121d437e0568279157a24544db93c3211215943b48fcd0ea6515a560d0df015a4e8c56088dca19302b47b38ab495830c8c17d937c8c2f43245608617224d496627792d0a24f245c18d84ef1501245e0568acb2746245a540c0ad15024e8c55e92d115952a0648b92d1121d185e0568617224e13bc2728a8108b22a5a893c61708ae449a30bc62f0a4a02b413c86890c821ff430b8807206e4db48448914a24f18bc056864124b2449c17e89149583432405682790d1219040e58f6715022b2c0c38ac10a4a18bc9b688070ffa115c22c949924b1432686482ff08be18b413c8323291640440ccc4d9033152762da90faa91718b48b6880728771d9c371902f0b121a5a893c479095e449a864c0ad291618c4317943b219226e45608acb2746245c0e58186a19318bc31880ad293643244d8549b8636402aa3ed3a311b93d661a08f58a8e314b4a3e438f8b920e3a321c64328e128fe2da8a3ea30716fc8c1520d806a483239fc1ad0e7d52662728a96a917522ca4c41878b960c5c8988187042e45ac1c88069263152660568ab4a9175264277845f058e1904a455499815a500e7b3890ca1bf02b44db940312290a562b4829521bd422e2df918302f2422a92cc47908fa12bc92c548ba112526c3b452298b7e15a48c1922921bd518e07086f0a877196c36d53fd84f2522c7d8501b8b32406a7dec1c51f7a3ec29aac05b19914ce62e79338a3af19549fe48018a4a20028bec44508153e6e3638f9b0d95457e0638da6935b15ac2b489aca28f02147b950f98bae17e286dc68d0cae12b490b80cea0330e042b290e49a771b6c875480182f2451a3e4c0a723ad1ee60e282e6863b16dc80c419985fe43e434c40ad815a066214ad2290639066614a833b03324a2c5564199833202b605686ab0ccf196c26ec4ef2885120e17d82908333066414ac2ff0905066626e882903320a544138767211229cc27b845907b21f34056890b0cce12bc3dc862f153e3d7c8b58a390c520f2486d84788f731f3419d864104f21a24171933f0ffe164c2b2852522be518a2dec76707b245f214ac0ad0d56196c16d82c70dae50ea0ccc48109ba209c3b383d910521f343ae882b20f202b419d864104f2117c14a82c721120adc15a80c1134e242c33384af01be11e423d91a109b20e0451c83c90f924cfc2b281ad22be12cc54f87b9293216f40cc853c8f93181c31784c5153e13cc8b5861f094d199e163864122da199c317856522be2a7a14ac8270ece20a43e6875d0ea60cec3208279058218c491b9355056e0ad433281ad01be12cc3dc87b30e123d7414a88010331137654588290eba0cec355865b04f20b8c07984e506aa1b5c3208f1709ba1f2469d870b058e3d7415b549b8f9a526a952c0df25490aee01a803305754f7e2fc93df07e948d68af9235042145f68be84cca93314942de86890bce07143f254338c624d529acc689038216e43f252618c5e49828e4c7cd23914316a4b84fb286523ee06388fa94d322bc0638a68863b18bc2de853a833305a40cc40ad815a0be418e8483134e431417c80ad09064e8c55650c5862e242a7acd0c51eb24d629b7c2c7056d40e681b882f0eda1b9422c84f70d6a163426644838c8218b4a1c431d8c625262056c31b01590c662b58808815b0c6417c81c124be176405686310636268a18cc0ad0c620c72056c2f9067609e432091c90f9a164c22b80ad0582199425784ef08f102b605682f90c820cec13c859323921f343ae9039063220e441b8482a0730be4320833b04f2164c8e487cd0eba21244238483858e4dbc8b6933f056e0ad43b981ad090e037c1b6836f013e3eb2056c2f9269640dc7b8882f0ee640e417c8641067609e42c991c90f9a1d74163916d06de0adc24180db024202b495241998e7a1cd40cc90df02f9526e8088664a9330be4320833b04f2164c8e487cd0eba1d4c16082930cca0adc053848725a95216a42876aa92f179427d86b4a87309e419d94388bdf19642f7855c83ef07dc10185ae9003179c4005263839e498a92cc38124b146461609190a92b4cd49ab524ba262239a913c761056d46de2f7924a8b1709d44cc4583a36e160c2c592270d2945fe8bf89a8a68317649a054938ea60a428ffc59923fd52462da8694a3ff47fc1dc840ca2a314948a89118a91f0e9c1bf548d8bb2179452a548b832a1da43ae82b4a2070f1c2fc91030835522626c90eaa7074e0c3d550518ad61f648288822a90f0714a3b52598ae2496491554858d12)) (q (ReplayFast.packedGroup 6 0x52da808cf5f09b24dac45b923506fa28dc1a38a15122e29c48bd845f129e4d7c87e8a9c9ebf4dac45b923506fa28dc1a38a1505fe3d7c34c9031102a29c47b891b49ebf0d1c50a86350c66269454e8f5f12121fac40a8f7120214dae1a38a15064e48d41be8a3705fe4dac48482eb134a09dc31a919521f61da42dd8753153a39f40bb94eea6d70d1c50a8327246a0df451b82ff0382170c89494870ed62a743a28e7d02ee4934555437d868e285417f84db0b820f249a486e5068e28549b588b70992132c1be86070c2a0c8487d536ba9924daa818c4592061532626d85c1068e285430486350c66269454e81871212070427582e7206e208434d536b89b617041a38a1505fe1a4c34e88151ee24dac30a845914e2145c32b917b28a2253c19087b8a6d717041a38a1505fe136c34e88151ee240c453891b5a2f6253c7d889eca0630d1c50a84eb236a27b2175c31726921b941a38a15269e3d7c5588a9d0b7618cc81882ff15120bac4a78aab0dba3eec5e0868d299245d452b5031a6d60ee489742eb862e4d3c5588f5f153a0d1c50a81c505fe40c417554e5904242629adc53d0f96206c84c510781e622da3e9c347142a0704883876b206e3dc43a287d5105e1dcc274834115662aac19382fd04c616e40f7836d02ee0af488b831b146e0a84a49862909ae295a1a0c347142a0d043e985072697141452b8f6114e148d67dd8aaaa3bf18cc9ad51c583820c1419487658eca477c30491c4a3bf3f4430187649f772acc4f68347142a0bfc1a38a150bb2191c19d8fd1104e1b8c8ef89a50ece4d2c48485b5062e20ac3ea8fbb213206ec91a8a9ca6970c149a554df867649da9a4c76d068e28549a4901112114d269a48ab1103e2aac1a38a1505fe426454e91df030e2692a6ecf671211535e2da8696a6933d9c3b68909220f0d1c50a9011a11227b271dc6e5105a1f1c81b91b2998b1364808849289d70d1c50a832313d908a619b8fb1032a42041144347a9be53a4a6e8909068e0c4418a89a5156218d455584c724710df6a72865729690d1e1be834709d62aca3e2ccc51bf204746ca44eba9d2537448484eb134a0c1c17084c71d7113aea6e89091556098ca74940d1f4a09b42cf8e7b06163d4c558437d81f203d4078834715661a1ca7494dd12120bc417a834b13da253c0de8253155616e40b384eb060e0c2c4d28ab1222e28dc1e487c5154a17ac32a8f8d06fa009ca6b93489ab70b7c15144eb9212253c12988b709d6438c067826b1aea04746544c959b3a047466644eb929e27b445b90e3019e32546ff8d5b00f6031c52b851314e1131e15f89ec871f3fd41364347868e13fca734347a9d2537448484eb15620d1c26c84c729d50d1e275910729ba242455880f501f20d1c17a8e3b134a53b4185838ea9db18cc54e82a7030a435e86b8026871f53744848ab10b8653a41c74e3ba9ba242455885c329d20c3471d5107a9ba242455885c329d20be418889a51c7718d41c7d1070fa50d1ea6e890909d62ac42e180f901ea0764013834704f6269471d830d0c6a0e3c8698a36868f03d407c81d9004e0d1c86bcfef072211f21a3c4eb156203c41a388b69c772a740ec94e929ba24244d2818f061a05e471d4347a1ae253c0ec94dd12120d1c8e189a489d713aca7654efa38227b2a76c3150d56510a275d4e909d61b9441687d38fa627b2263d00d1e821324263858d0c1a1ad2a75c8150fd53f0e2f08fc2a9d327b419694e781e222daa71c4f70c8a3d32a6ec31329c653744d289ed05b60afc7b38ab10dae0c2476054e589e613f49738a56a9c7538c7b386dca9c7538c8058ab0a9c73e044a789ed01e222dc19694dd134a0afc9a18aaaa9c30cac9a154df81fa2a22a6ec2df1501536e0288026a23b447426444eb89b213241e484eb146d4e163479384a92b190c3cb8420a66f0ca499a9495266e1a5aa6cc33913d9535e0c294d59f4215762b183b70ab921ee131887a8dbf1c2c36f803b0175534e28b94d18dba4442a63c2c7298d533e6618d93023a37daa63c5b30ae2531aa66c035209145e63449178a9170bfca4554cb8dba414aa00c5d12801532617f83cd064e13f4a6290faa90f0c143f69031a06242628bcc4fd22f14ee629294870fde4ee28bcc3cd296e1dac3e194c522f1531e12d85dd24a1531630a84cca4af18fc1cd85e124ad381e7038e1f9c421b0470f53b98bb64ee2a43c689290d49860b781dca35304e486850158c7646a27dbcfb7202946a68d49260a4af15a492b53b98ae24ee2a61c32f0d61442e806910aa98318ec17f9099102a3d0419486b0a97f0cbc3e951b3865246ca3a6c74d0d6552f60868406a3671acc358858f236552ee128824aa97314449f654b7838a4f52a5ac4f914e14ea69d484cca96713ec80454b1a06e20bc804539189b24e429c1d383092d52be2b388c2a95b1764359541ba8362a22819c1c1060a40caa1cc4f9208143e62b390f8a4fb0ea493e4f798c8e50e23d2cf7922191a562da854f0f4a1a52a55c81d049b1f541264abf8ad6159c55f54a984b60c7226bc3dd0a1e135aa53c6530d0152961c0847691374c6c44d5197a32e3d72a51c0570205528666f811d1b91527e16886310cc5527632786d11ead526628c8f62a927098c18e507789ea41da356c63b0d5951f61da83bf08754976323925ca8af) (ReplayFast.packedGroup 6 0x4bd44bc4b7d860e0bec97a88ec94472df44dc82fb25ea288a5bec30916f94b361ab862705454af695c82a0a51f0afc0bc8b58a387192c2f1833726ed46b68d68bf886af0d5c8e182d8a4eb48d45ef5085a10a2d0a936c62508f148d65f4854b16ed421659a854b16993f260aa824e9f1316ec319927522312fde5af92cd16e52f3e33b82de978314bc29981a296fb0c2c17f923496cf41b425c435786ae186c36c909d05bd2d4633b82da820303fc0808fe690e72af47e489b686af2abc16f867506ae2434138926c86af0b64143852f15522abc2eb852d07822f3c550887310e20d5c16f86750cf214cc0d185650b4216a40ef8f67156a2fdc5be8bef210a09440518249028a2d44074836920922f047c48b66a10b16cc84285fa979f27c41ab82df0cea14bc29981a30b4216a412382d904e244545e78a18828b05140b3435786ae14bc29981a3251d0d5e1ab8352a51f2aa44a989f106564a3a5e7c323179d1f468c187d1246d46b6296852f23594ae6296853303154ace56e83ef17a5470e7b386270a5a14cc18d91c2a51b0bec511523f86120bfc4bc52358b42169c2cd89791bb2237290cc62508f546d65698b3703ce2cca8b1c18b053e0852895c63d2621446e1e693eaa20f189423e50db895e11ea846c5330a624a32842c7f10dc61fcc3e586250c66446429c84d929490a4613b8303052141a60898406a07305040b35033a5222d325c9c5f717253fae296853303fe062a7e6cb4d25722cda7e4c17912291d5613b8637038205e4857875505213f1631283bb08f13f0e00793509f770f0c33f4f7d882202327a7c0af2579190e8168feb0c853d362e192e09c8f3aa472381e718b133162cc9320956712f433d4ab185fe1a6a555c45922352a9666c84191e412a767978f25082a337a544c961105129c631e8f4e8d5b17943564a57876a0efc21c4a378c8e0cbc842458384ea160a50ac34d142527b607e8a12879f0f3c266494f80924f3a3f1c3ef082e47423b0c36906c63bd2373c5e904f20c8c3268195026a1f6c3f187670dce1d847d88fc91f8924261e9838d291d08b68159371045922de0c994788fdb0ca491b47d984ea4eba3e9c4ed0231020602286ef0efa1c0c040839e8f2b0afc9984551a432154238fc2b7206e0d9c17442298bc608a235ac5e70ec913ae3229038898f13dc7a6440b85b63b2a1f1c4db213d0d1e1e688d120d210821a0c46109ca135a177c4f708b240e42de82ef104e163c35a42eb8c8a141435a41358c923f0a035c06b0dba04d20f8c68f0b4e0f8c9f4406b80d62a240f889a528be24243e9910683e313aca6e834105d628dc1a38a15246e0c043b587450faa2aac0f8935d153907c61a38a15038201ac54483d70b9a13a4131924d03e205dc0308fcd0816159491f4341868224242dc8aaa868301ac54484e922562a742d98aaa85d713aca6e806b151213a41a38a15246e1dac81b87d5105e0bac5598aab2926295c1ee850f0f290bae0358a890682441a09ac06b15120d1c50a84c7116e40cc09a8ab109d24ce48758909153a16fc1758637246e05e43b590790a7a0e0484642eb80d62a2409a8ab109d2110c4d2413580d62a2427282eb129e131c45b89ed068e28540e2903300d62a249a4871f0fb21dac81b874b105e1fb455991b514ae01ec2f4822d032a2a9488884f30a1604d40638a708fdb01ac54485e722c64d2c7be42eba46a0d1c50a84c7116e40cc17589090fda40dc410806b151217cc4f6941714e2031c8da8a570a063eec1a38a150c9a170c18293490f5a2b0434d860719893eee30e84d30d8d0bae0358a8921b626941758aab1f7646d626b861d2835436e26388b7206601ac5448347142a09dc181923505d250743b489ed14e21d7486d42eb94ae01ac54480f701f6131c45b82eb146e46d455584551f76111c8f28a712002499c4f651b5862e0f84a3093c72632060495950db818e193415f82b6a0670d1ca6c8a14a023170c81944c780d603cc544444386361a921efc64b27f9020e1ef8083088501ae0358ab129ba2aac1a38a150382131c559806b156216e436d82fd26f64912263c06b15620d1c50a84c70b9e171c2e68909153a2aac51b85250792436c9b59010a1b701ac55884c70b9a28dc1e485c7153a149455585cf12120d1c50a90db202322dc80889ed26b21dac84450dba36a295c8f08321068e28540358ab1098e171c54e8aab0b9e242417e85130382166c08d8f470ed6117c3ea925b21b60eb455251b580d62ac426385cd146e0f242e38a9d0a4a0d1c50a85cf1212070455585b10d12176c7a587f1296a29c4a5b91b5116d52de8bd894f04aa0c72a5ac4c700d62ac42e38a9d0a4a173451b8347142a1a242e7890903822aac2cc93490dca234427a84d90b2e0e641cd8aa50caa156ca43c3bd27f30f0c23f53eb89fa13229bdc3c9208a28da9b5ca7108b24d2437294b5099946d61a38a1505fa07040358ab1064e3d1c3b587d50e8a0d1c50a82fd03822aac2dc9359249a3fb429281770aca3f3454e44c780d62ac41a38a1515563d4c7b3831b1212269413184eb098e48ea808c5db0bba175c52b894f27f22a927afc1c106fb16e49bd406ba46a0df451b8f5f09b2404431a8633134a2a742e483971cfa11f40c284651fde0f54035840ca02340444f650318d121a5c40e881527d6)))) (q (q (q (ReplayFast.packedGroup 6 0x8d40434269807e2f4c3998269025b028c04b812d170e2bc45b98715846a3fca134c0751736038c015861b0fd200dc5e883b5076e2f545ed82218d02032e32f806a807f00fc0658b40807f01d45cd80e3007e027c04c8093170e2b74578873d02164c947a78aff17b22c944f981210f9100fe03a8b9b01c600ac297853306ce0d841b58bb1178a2e1c7f5907116be2dcc146803f043609b40ef94cc80eb189423d83bf00e9055e3848f5c8223012403140cb8c4a032a080c13902cd01d60808b8717822dcc015803500ea1cbc09681a902ae2d040708363178a04441108af1043610b2088cbd30e2a09a41b481111762042c56e47158e322f721d0c3ef00cd055e0808b8700ea1cbc5e08b73025a4134312815715ba044c23e415780c2044403392b302122f5a088c52d0a66077c0f3818b16bd040603a872f17822dcc096904d02022bc40888add00920e845a0806303be4ae40ab8b5e87430404578811115ba012403a872f17822dcc0968035209a00ac070888f16be069c377872702ca048c5e2811b11da3dec5924111821614cc29691a516be2f045b980750e5e2ec495b81df00a2169c2cd94bd00e1040603a872f17822dcc096870907422d7c0808b4101c204440278fe7014a1c545d8828f01751c562d3859b040a045c20391be82232f045b980750e5e04b41d08b5f02022d048268add02222ec413881df22e61c0695984bf821e2f5a1d0c0750a5a14cc94b818b234a0a1c0ef8add23d603647a78b24820301d43978bc116e62d7c0808add02af041c5d8811183d64ada080c111136a04045d8412d97a614b429980a3012e02740508b8715e22b745a08111234a26d45d88b5f0203077c95b4075978201d2065c10908f901d60158b73006a040459280d90e5a1bac03a8bd3013a0e8456e4075825a2dcc0808b2501b21cb401580350dd6029c10d87150f0e0efc1d983c117aa2f445ed80cb091a152c08d807507463df4578412d96e6040459280d90e5a00ac01a86eb025a2b741d0815717a50e86313852d0a66028c0508b87168246940888f8a82af04045928b730e721e1c1df83b307822f545e88bdb091a006690a854b00320e820a2c11d26f904b65b98101164a03643968035005604b45c3809b0dd504b60808b250e0204b4578809111824df2096c12d25522f12096cb7302022c9406c872d006a1c5401582b316ca04b45ec9325028a1baa080c101178a22145c38b5915ba12fc5788157046e2c8a5acc885170e189c2968533234a3e4c7c544bf8e022dbc16f8b73006a00ac048937d0236035425f8bd501ca2d62442c101178a16a42d0825116fe09240ab8b7d013e22125bfc101178a2df404d809f012a2b745a08af1009e05040434b7d96e606a40808bc5006a00ac37580e120722d025b7c101178a2dcc10d82ad170e088457881571647033c00e808682032dcc080821f055a2e1a38cc52d0a5e17dc38c8bda82032f745b98101170e06a401a802b16461bac04f80951682288c5784b2381ca2f3c5ea419b89020352080c32116e600d4015861b0b4216a40cd81010d921b3c7c28bdb05b22f3c0d68bd501ca1bac591826f17a64c94127419b83362f725acc72d0dd5066e1908b73006a1ce4015852f1f0a2f6c16c8bcf035a2f5407286eb16462f4c13883b3222a2f442a5819b06762842591c6270a5a14cc050809d16822b748d28f86943702840b2472d835a1cb45ed49f38916123c5ea83b517a123b646092a915e1230608d811d110b059c5a04763806a06b4375472d8a5a14bc5ee87198cea15fa16bc03f055b086c1374145813a2f4a01fc2bd0e7a2c245af828d01c64aac01a803f2092077c138403f835623045af816914362e1c476803f16821bd44428197164a0ab481c8bc4807f1cb438c876311da2d040a28af101222b744f988ed168223045af803f03560a241ac82d7178a0ac481c8b24828b23b45a0872d0e321d8c4608b5f007e06ac0a28bc5055a0b5c1468b0891db0d841b3809301322f145d88af115ba08dc102826c8e3323045af819305a20b1c5fb8719234e2c941308b8711da2d041b0809301322f145788add02ae08dc58348ed94462bc404b88ed17a5288e09f8166918323045c38a1b813e026c1b28b4115ba27ce0888bb091830af439ec6271fd60a8c94b471983260b1c16881ab16be2fdc0b491a7032e077c39e871911822d044768bd3013a2b744da809715e126d62d3859b20d246fa476c52f07822f6c2b4857113e523060b18b651611223e95c81df00c522160d582b1032d21ce0778fe686af15a4035410182021b644da41019ece288c591831b144627c4439835712f2040444743578a663d9c296818f144623b443989f106ae0cb4460928f02022212460c52d02022302476c9f106ae14b450d928f11d92c8e4f8887306420d5c2d486270a5a14cc17b8a1b11da2c8c0c7928f12f12c8e31392bc9447513c439c9f110e626d61ab852d0a5e26d42bf91ac936b186c7dd867c936318cc56048dd817e00dc89948738db226c418d940311ba14b47b383570a66063c5ac887304c609c45bf48dd936214bc46e82bf136923767b3852d057e0c5446e49b194462c8c5d648dd92f223744d890890ed626dc3ea925a96474bd45b78b23029a0d525b7c357173214bc29982b103462dba511d2cd14463d9c5be88dd05fa) (ReplayFast.packedGroup 6 0x2b545aa8b1d252e062c14381df23d61c940b2811d023e2bb49548b708177010c020852d0a662f045808ad516aa4a5c0c5828703be47ac39291e302c9011600280430082186c00b85a90a5a166c2998b150e5a4a5c0c58287053e077c5df804515ca08548f587250f66059408d835d179602ec06a82df0902196c25b40bb966204749548af6808b005c30d80050e5a4a5c14f8bbf0a5a14cc8d28369171d0016002926d10e6001400b801507724ad45878be501420884134802b0dd61c245f092f10e4e482c9a881651656029401fc11b019d001630d926d044209a400b80e9000a0f9c01f80450ad21bbc7d68727090202ec57d81650236035205dc26901d215a4821865b0dd61c2405f828705c10116086926c807f00541dc80170b42169c2cd852f0142027c29892b1171646fc38a811709de376493a8bb714220bfc5534005802a49b41dc8221002e14bc00280a1013e14c49588b8b08061c5493a8a32800b49b400a80d10442001401f8b0b07721044586841508262ba49918b10807f49b400a80d104420014134801701d200ac3758045209a1c243c687a30f761c6401f84031f5a410c3c3865b08a615ac05d403f802e03a400a83b909b214bc5708adf08a610542fb8acf15ae09c438a826f096600fc0ef8f6715aa086c1cd904b0aee3e245534719802e1c067e180648ad300ac0148ad084d32f0438c4005802e03a400a83b90a5a09a43808787089e1e7c3c687b509720014585802b008a00c45938f4f15e500163bd92f1000a0e7c2b4886a8f0f120400a83b917be12242468be703ea2ca2380c0150772005c313852d0a66028404f92b11716100c8d28117161a2d841538bb7051e25ea134c0e909661ec43c282690142027c2988bdf17160e8c38a923484d312cc3db877d258e2f7a110c3b10029034600a83b1002e03a400a83b904d22b945f480a117c600dc01486ef0e4e059408d86eb0e123eb458a848104424d4405280d084d32f8c01b8017002a0ee45f480a101d22c5401582688c3700541dc80170e021f243c3861b17ea2fa457280a1162a00ac1d88be3006e09a67d682690441186e00a87c90f0e005c38083b90c362e8c5d08ad91606028401583b1173a00dc7d6848d04d22c7a30dd26d0f921e1c30d8681019621ce0868ae28f9314bc29987c9037206b40d18b6a8f9314bc2998ba70356068c5bd4787802e0264014861b0d021c0429785330f0e2e9c0358b1506c24a441688bcb017e41c438691d516f51e1e00a926d07721f245d18017013200a438085a10b4e0ec45ce803725e21c9c0b2811b1f5a1204244848d174a2c7c7a784cf0f0d1f2630d86810f92032c58747c9802e186c3408701002a0ec40658be10372005c04c80290a5a14cc01b92f10dd61be43849351017e4c74007828716c63a240314787887a14723bec44f208e12ca39cc48d1f591cb65e08b548e3300dc01a8b748e0303a40738ba28a63028457a422197ea4afc5f140bb8a5a14bc5208a430ae228f200bc739002e005457583bd07722d1457e80bb15a6027438c870104422ccc38a8b3502d22d340d9802d0e2a2cd4299853100ae3d3c0138b1b014a483415992a9167d1c665a280bb15a6027457e8b4d04422ccc0d985a90b363f348da821310823d3c25f8b1a81772bf405d870181ca1c0205dc5310a66013c01380a515fa2d145a6822116661df40518b370e2a2cd40b4871904361e1c05d87070dea4854396478795fa2ccc1478f9316791c660278719010d1df65a68221166606cc3be85310a66013c01380a50de22bf23bec0370e5908861108fc48e030eec5a44221969a1c0459c861b08ea08845a44701969a0ee45a2852d0a664a5c0c58287053e2bf41dd8b4901ca3f14086802b03be16a42cd8ad3042a02748f587630e2a2cd2054c4751f89005e00a80170e0202a239ec0d90f911ce638c816681530ec45a184150151005e00a80170e021cb61d88b428e3303b443946d58df6018a00bc015002e02a41de83b90b4e0e642d08073087a16a42978c3917922f0493a8b77049e089c49b44bf81b21b52054c3b91689005e3808015088a169c1cc85a100e610f41de852d0a5e14cc00b80a914b9005e00a84450b4e0e642d08073087a12fc3808b4b15fa13bc23a83bd169a2d245668097006214bc299801714c602a60d19084802f0394015863322323e2440d81b325d2011400b80ab01521df41cf93af07391c0600a81091f8912fe00a84d91f890b5e5fc8b9317dd09a60578718841747640314015802a2c220c7c03f00d504b65428a3309b62a9a03ac8c311520e6c451403f8a5a14bc94e4015802a01d45cd81b503622e1c39e8b5e802b00fc5e980751736038c00a8b25014e0b5c56e818f01761c3413487330259063e03a8b9b0a5a14cc143828d05162d7c5d8820b031d0b5e00a8b25014e00fc5e980751736038c04e826901760a1c146929716bd09a601980751736038c0159132802b00fc5e980751736038c01582690e1a0b5c7a78af100621bac826872f0e022d7c14680bb014a00540bd871915ba38bc0f592b3097e2ec238cc5330a62536a380c03f17a60b5c01580751736038c7a78af100621bac82682690e1a189c2998531252e0a1c15180bb014a009c0288add0e0238ba16bc0751736028c04b809d01422e1c5788add16820b5c027813f16e6)) (q (ReplayFast.packedGroup 6 0x98ca2c93888fef0c943fb43e387920f8c26d927295cb071417f85dd04b616d48aa876b103a1ee430494d68fef0bfc81847dd86e21f743fb430f861e09ec8b5483b8b6a1a6c40a8f712789095612a938e906b01bc9d2910e9063136c51347398b761ce2409c029005a098c0f647d785fe0ca47e888270ece1b8c34c8609102511b623681f08d3b3f8c34e402f805200b40178e432666314a29ec64f26250a5e016802b106220ec41a863704ee1f5c29e41f3838209dc014802d00561fb4194876b0ed21d143a981f3052e180c99a453d805a00bc31b853c8e7318cc29e4557a29e01fa1f5c0df0e710f961f283eb1d4a0fb474d43eb87e2155a1f2cc41187a0fac61d405f80be0f92571d2f522412b86346945a85ef076c31482f70642400a56fd2f504f61a444428a8108f218ac33882de8e9b1d34a6b4add8be617ac0d04129a00a04a40918d668efb037c24684150ef91b7e01586de918300dc4604015813200521a3c4f5068d0bbe32282ee95b318bc92b4ad78c824dba56ac63521bd2ace3198ab2810714540414845888e2112569c5bb23bd1d561808754852318d41484ad189f2452a34ac62d0d290f7e19b83de926f18bc49b440f81b2103a484c30b1e99116e0d38b84879f116c1e7446988d22422567c09126f900ee019803a959b04e48714ac382362b0a559c68322a1298e2d191fe94bb18c4917448384ee120a521c68727a9290631893f0947b16e492649f38c5e4d924dac63b237924de31d929891db18bc9b648c38b6e4b4a395d2eb20ba1e5a1c1c3ed07061be4032800700261caa460c0a10fd11c5e09580d9014e123c38287169107220c17f830b10fd228e4518e091c4a04bc64e48a391463c640918cde9147049c0928cd0911f1b8c3b38277243a16241734885861e03e47b481811fdd01b62e583971cfa060c23e839708ca3fbc1ea806d081921e6322933690ef0c5496848758db621ce22f84bd08f121ae2cc859d0879217e09181291ab9216605380d923f91fe62e386a8889303a4073866480ef0f1c2248077083d10de21b84310b5d127e06780d5093e485a3c4c79b0ff1197e6258c610cbe3172382c7050f1201fc009839c8f2f04940b24427884e02222b1c09901423162256c45f0ca641ea20dc63f0bb60e6c2b5854d0f2e106a041c5f50cb20eb42b19147010606741ed90bd019a12b2428c02b00523012425c5db0faa1e642239102908b0f1c2ed841a9087194c55940598c6e0c040e0805921160d7c3e848418c4640f480b483f83820bf4a08456984ea0b042b4483d907a38241af8df6907b0dac89347e79176225419d88968f9305347bd47bb805a46623c6c0af26191e1e22389fa8ef715942b3867b0ca228423a1c1d5048d1d068068f711efd1cb6072848b025612cc83787f4855f0abc5b2472b805e0fb487642178b32169410b4719a95647da38accb51d2a089c72946b58d6a3382380c5990d911ad678d82271cd108962db8223044a0c74a3b87ee8c8718d4a48461b824604a46ab45a9a46e05e47b88f448b3716cc9dc4229838a08a22bbc5dd275915a631b91708443088475f828f1a59016e2df805a8aaf0fbc74c455584ee471a110c289044114de17f8533867e071435a4531860a1d92297c275048512fe20c91d0896f0cbc1318f43270110be2ec85fa88073d043a843fd8bb23fb21bdc033097d0dd62ec8fed1fb24e02135c3c909b643ba121c52520bd08f62da869a8417170486941e78c3a11f20f2c5d10425067e042931f269905c6024809104164df202dc5250fce1d048574059a3060c043a1403b806a36bc6b8805902e200ec611819f03ca17247d083b71ad6371c1358d8103ce210441e805b0a6e36dc1fe8daa83cb36bc201803b184636bc1db8dc700b6079442c419f8076308c02c8daf0ba20edc6e383b303ca36dc02d8858807705c402c8031191636bc95384271b6e00ec10685cb1ad60edc6e3805b033e21d201dcdaf0062322c0b892a7084e36dc583811b082246fc1f3803b0272358a01dc03b0e5507961d983b11b6e0fb46d541718062322c01a8d710482368c11a8d8102e20d6c6cc417182e200c464580351ae209046d182351b020c5c1af82d91b1d05c601a8d7102e23e0c6b58031191608d46c0823d03ce0794611423d82e200c464580351ae2090402c85991b5e20fc420823d108a50ec42183b70ad6371a11ec035006e190a0cfc537076236aa0b8cdaf006a35c42aa8dc70062322c120874f1b4608d46c084b710960cbc43c40598062322c01a8d711b5e2cbc596823d00b210bc0b8819e80b70dd42fb8d8080b3022c00f805900b6155c0d0423d8062322c01a8d711b5e2cbc596823d046a09041219327085e36046d185af01120edc6e3852f1b5e0dec1e2885f0a663cf40ce874f109614c40134533806200d401b83a522f621dc43c85e1292914c643c833b01fe2142297cdaf096f17dc201c3b31b6d0dd601a8d710062322c11a826e84d300a401892a083cb07940858d9884430a3469b40bb800a0e0490c40a98c8e09e4177404586ea0e7200bc0050702441a00ad04d0e121c02002c015015200541de8005002e2fd40d68bc116f1005e0028017178214b42998b69234a2d5200bc005008a06b400b8bc1017503462d4852d0b3614cc5ab9163252d02ee05d8043008214b42998b0116d2) (ReplayFast.packedGroup 6 0xc6c5a78df51a5a027c77483631d921f246c886d90d824c247724b4f802206d45a780c104ce0dac5a64b63823a2bb25a7cb5f06360044128903306d635945a78e270dba1b643278681097a15640694b61829a40025afc01116be37d41b48ebe96bf00449dd4b5987720efc23d4b578d0212f406943778d8e0554081835100ae017602e8248832f0464314810d00a211f41bb9318802300445ab81071a5a0a8c1548ebf0c3e18a47d78f83032e2d642ad8d91189207a404d8b33008e012498c8cc1075246a25abc10716c2004415192250552187c314827d1f5e3e0c919855b16b22d5c1208b5f1eba1c3437d826304ce0d94627811119952d7e1b28d3696af09445ab4b59822600325abc109164a11f41bb8026874b4b447d04197a44a0aa40698f8324660e948db401184a22cfc5ac81971a5a395c0088c391d911bd627786dc802300445ab419796b2094459f819704ce0dea0cbc365020e34da008cf5d0e0e1bd4159821f032e00440828c4903d2026c5994b5995022d845ac8b5e96c30d7c1b28b6116c6041c6cd4b63a0722d8a5b0ca8116c22d946d2813b06a92d965b2814106a92d965e68bcb026e456a5b1c68d179604dc06a80cf0cae09fc8794b6195022d841aa81410db6372a5b0c6db1e352d7e5d38ba91d9236440a0835501aa033c32b921696b30d6c5abc1071d7d2d5606780d522b609fc2328ae10db52d36683837b1ac92d2e3fa919f1eb92d261008070968700d40188c8e968300dc01a8dd6967f2cfc5a081b70352395a5a0cb3f1c9606b473b4b3f835606e40da8e52967b39640d48e78810300c420a80808ddf06e43774b399cea3b642fb8ee4966b196425442cb85960adc06f86648fa315c43e8476f87921dba1efc9cd07be0afc4c143df94a627ec49a83df13991c5e20987169667465c0314b3181c61bc2594c41916512cbe54e84170826335251ec689038a17749bc93f28dd3070417e90890dd228f2116c1950a060e6c1164b2d86fe009a595c45921b22342420d00d1ee245047a343f38b6e1f543c883f3203217e21eac3d51fad1d7e0e5852d8a5a172c2d745e98c4e2102298c1c10a6108b603d85e9205608b43af859527ad2ca6048871682df05bc0c44b278c5211da2d3c5a70b4210f2592c05700ba092a591c0e91f592c7e01592ae80331bd43c28018963b123405384b490f309dc17d863510f12c6e230800c8fbb0c9417d87dc803b007c00e4b1582e6068a588c8df018e23e2586c27716192c3e5878c130136347a587c09d0146302a584cb09117629d427c8a8c850b2304639401d803a0a12586c275137d2c2e13b85a9860216a2584cb09288222b2584c4ff28dd2c0e4a6844712692c0622388f695ff194ca2b4afd94261e1e3c389f695f707ac0b84af7a0ce3e9a57ac23f216a16ba569c63506063de2559c88f104d239606a8da687c309dc17d82e683e30f840f8482d8d261b7240cc3b127dd205e1c080048fb34a54a6f46998c9e52e2331c32d04ea1a1c22c80c70ffa1d6c8c9405984ee0162242c63f1f8e1f3489f854d090a1982150c62f0f961f3429d866302ee0af4150458b8582190433245838712130423d43e98bb20704131832905fa4b7457491cb0fde0fa217bc815156109ae277826b05ee2ad2263c31705450bde26c84ef09da115c23984e5215609ac17b85830b1628ec50c8aa10b820bfc2928633098e206c3ff827913e1162e51d8a190b820bfc26388151ee2162c4d49131121a42244f8458b85fe18d413b944f1031160e13584e5151a13b451d83c909de2ad42e0845709b2160c93984c68b070c2418589a9110a2432263c69b15690bde135845f14ea19344f8826b85ee20b457a84e509de11bc22f861d08ae13b403584d904d626344eb86350c8e0cbc2c1426ba156191413584c715fa18cc55994e30b16277a263c57915ed09ae135863506121a64a71881b13be1f64542426b93322684135897a85ef2bec277845f08de2bd403588e5105a11cc22b84ed09ca136417b8afd0c66446440a8f41286e205c26389de902f205c56994bf09ee4d4c4a0939d11592bf65418a3113ce46e47ea94c285ef117c472861d22621b6433d85650af20bdc4f489df138a09ae2ef826a85ef0cbc17b8a8706ea23f217bc4f70d623f5417b8a3495f72bd4035882d08de11cc22f861d09da13bc2728a2914ce275c57d8a6b226223e436c8a6f22120dd257dc4570c660f8a472c6470c8a275a17bc5b508ae442c40a869b05f21fbc2ec87d707fa0bdc472482d89de13b4272845f08ae18a44164af78db219ea416c4d914e62a2c51c864515fa0f2457d86e5105a43bc35885e7064225448c5905495eb13942778af509da115c314845f14e62bf426c8af7104e0f6457d4afd89ee2a2a57dca8b205228e257bc63b151613dc84a86b10bce0c844a8918b142e02b44f74af589ca117c57a8a670c7618a427684e509b22beca1b894115ee462c1908349286a1ac257dc62d104e1b8c84f8a2c95ef139450380ad13bd2bd6316845f08ae13b426c8aab07c628a236fc00d01de3fba006d12508f1002e25e806a801300340058009000e1b7c8f44af38052026c3f44af18b6e1f541f487e48b2f149c1cd8596911f0c0c4474aed812241cc5674aeb8c8e194c25e90a708be210c15e8565056e030479f42e98c2a0ba2574c1c10bb2))) (q (q (ReplayFast.packedGroup 6 0x2bcc029869309bd2bce23f8d4d01be12cc24683b11a8101c60848017026e2d52003c03900e23e5c04f801104a20a1c5798b1f0bee06dc6a58c5901c22c4414f8e47000d2c466a580e118b206dc04f828716223bfa58fcf97050e2c7a579c03900e2042c5794b1f813e31846aa80e104c609940034af3976e3e5a46ec31b0db911c658a8f83054d01c6238801100e213bc029407180e211c400881190636014a2abcc250742370a038c05108e2004433b86dd222e3d9c038447180720a1c5b788dd15e6155c0878f9708e217dc0db8b4f1a95155e00888dd09de1b645798b6f0072043c58f85570bee06dc6ae8c2919fe026c1bd45579742341c2ab8b4d16d6015c7cf829b1f0605b47f78f8c963f0a1c58f85f7036e2ea45a7c0e1017e1c34015809f06f61fa46cb8c2103d2002258fcbad17452bce01c8b6f11ba13bc40c8f97013e0a1c0878af30bee06dc6a58c591dfe0384588c1e9000d2bce46e810f09de11c440cc6d916e202bc22f80cf08f6053c40c48dd96de488c01c828708f20464232831706222efc46e8f97163e027c6308d5517622e4c08d870d04c62d3a46ecbbf00222dbc08c829f06220c5c18d847908be119423f922300720a1c36e865b0762237457985f71c22357467f8b1d1c252bce5d08af3174d237604f8b110bee06dc5e080e111ba02fc3868dad1e3e4b5c7224bc1982635145c28ceb005200cc8214b11813e2e9c5cc8b930236098c386810316221bec023806318492efe9408478976f11c42fb83691dfd2c7e2fb8b1f1a952ec604f8b991aa92eb65c980e10dba196c38887a306d212e47814ba79742341c6798d4d1a1e2e14019802d035e410a5b7c10d0216014423c846308ca2e2c5b785f708f2117c23f83b100722dc45d38bac91bb00ac0db809f01c223725b7c039174211e422f847f07620a1c5b88b6e974f2e9c0db809f06d20dec6cb4bad99fe2ea61b48d32974f35747088e13014e123496a4ba582a6528a5b7cb6f174600ac5c980e10e1a09941b48efd11823be25d1c3691a6d2e8604f80a31c2d2e7605f840f01ca36fa5c9c0bf081e03946de4039877e00e23b7c4590edd00e61dc847f021e00e25b5cc2b01362bca5a2c09501362ff2579cdd31aca06bc1bd473d980e3044601802d02210fae9f6808a822300cc1f5403996f604241df803880a719dc36e403996f613b422a803900a604442adc61d1eae09aa214c26b02230ee423d40538072014c5bd84ed08aa0a1c215842902222144684855716d62e822abcd651c02326c61580951739065e6e5811d19c1044604f81970056038405f870d0df6155c6308f0d19c207a40884557836e4a0c3f44429815e053c067403980a62dec276845508221394277828708521b642ad8b45171e2e4c42885570e7a06dc5d0803915e52e860db8ba106f631f25d0c1b700622bca5cec1e917370124599473d9c46386c6b28c9b091604ac39e455790a230146838f9119c63404632809b009206dc9a2803301be155a5c9c287013e098c12d83691ac22e4c5ccc0e1279a02fa5c9cc6f02e2303a5c7c05702a210b41dc834b031a040a5c5d319004e05b41534b75824a04746784b4596f613b422a842909de2d1436c4b41a8761b722adc7c923c22dc2214c05316f613b422a84e504a20a1c2158429084a2dd41dc847b031a1874135855b0a321b045be801f008e2c940d08b8b10a22d047cf8b8f15e72e1c05f870d0fd22bcc04a8bfc9717027c1318b8a971f33f41ad8cfa97170da41b18d31189a2ccc6ca4b8781ca03646af4b8581b603a46764b7f823a048c6744b7d820607647f78ae296eb13b422a84ef0f9207d48f086d896df3e7c5a64b6b812a3272029cb7b09da11545ac826b0be20ecc8eb8629054e09447c18b6500e246fc029824928152d969b380691fdd2d1636e85f1287511c671383691e19065e1b48d388023065c084819708e200442fb8b45021e37c41b48eba968b065c0878471168a37dc1b48ec0969f1bec8f68102968b0a8c30f819709de2df20cbcb75002217dc2388b451a5600ac76e81b704a20a1c6f890c301c202fc38687090e4a2d1c768819706361b640b2811b16ca3624984811f1d8a1b0459c4197832e0a8a5a3c0370fd12d165ba847100220a1c5a7831716de37dc6978b1f81c202fc384802b013e06dc375826310711b560728007817e2c7c38680070da911c6238810908e200442fb8b7b06be0d940838c391dd911c65b5836b002206dc2fb847109de2dfc5a28f95168e1b7436c864f0d0211bc133862b06f609fc5ab8d5c96ff11c40878b7e8ab315645ab4b7f88e213bc1b582a30c3e2df41b28e0296fb1b741df86808e67045c5ac8629054511c65b580e3050e02fc38687330df60dac00885f7002e2dec7ca8e15168e2df45bf811918520c6c04d86dd0db2193c131806300ce3e641f88dd11c1611c4a2a4b7f8bee042c5bb4b7d88f2480c34086290dba0c6c1514b7b87722de61df847e96ef0d946fd4b71815e034a5b5c36b002217dc5b884ef16d60454151862916b22dda5b5cb6b1a112dc65b88b75820e2dd25bbc3651a652dd61518b738c5200325b8c36b002234242fb8cff16df2d3c18d8b6b8db21b7432784c10d012d3e1518629169d2da6120923296cb005c36e86d90c9e21cc346930696bf047c6384b4f877211f2008c01116be) (ReplayFast.packedGroup 6 0x2062a58080963b11342258a2491bb041402047718ee202640508c3c8ee3309c04e8de2893b0f6c7b9446d8ee232440488c26881f103c24e846c8f772dbc64b449d813a025c5fe446d9852024464b440f813202840498c00822339c41b08e8c80830104a4380070222046458e88dd077e11b41388d29050e3aa46f58d8301421eec207446d80ae0c4405792fb25da052c24e846c91bb237408c4b47968e3a7a58ec00716d62c74143827103d12c765b581110082001c143827116392d3e2088454963b4bb44518d2895db0dec6ab47e395da30143f18cfe95db2c745768c6318da31a4158889495db2c445bf8b4f15da225460682b118112d3e6018cef169e33c25bfcaed18252dbe42f8e0496d7044408c804111bb130446e4b5f823a04846594b559cee0d8474a47bb8e1a038475b8c451b0600cc90587bb037238cc14f8e7888db040c230846d28a52d3e1f793168fd34a0c3f48d671c4e37dc06c80a703721bc23f4d283005603845cc80bf299e065c38681b90fd12c7e66c811d1b751f8e6718c651a06341409587e2963b2dd4631812118f12c4607380db19cd23261a7815c914737ac65b8eb5024a2322088c041290e001c14382710222228c8df83e7077e3aa46f58d2901c22c4405f48a38082001ca43811104e20a1c1df866f1bd634a40f492ed0f92228c5cc411182162f3c0884b0f95e62e624afc09319b119be8d891af195905d62b5946c82230aa4151827d03163dbc85c4041a90e488c23c92030c52119408886810cf619bc18d8311053e1b640208057174a040c7f7815127da50ec3a781a50b4a05d2020c287000e521c23c84650222196c90186810cf6117c069866f06220a7c18d86d90216188423f9223002e09c458e83b912be0e541c988c90ba6046c44d86bf161e010401e4b1d9922309c67b8d571bd2373c048837a92bf349c6908c0b19ca342c5c28029013200cc58e403d81c2257c47a80bf007a32d464f87bb0e192c760d99042962f2dfc5af8c628efb348c68f8c0b07de1df2587c95f1922355c8d8837a92bf232447a8bff24163202088d487000e2c3c138806b05be257a016cd111a1634846058ce519ee34740d3802d01320442588c70b241d2c3e46e866e9193038405f8fa911912c0e6488d570256379a579d399158523d630d811d1aed1df66908d1f161e3394635877d1a3923260b287718132024c5ff44bf9a4a302c63584bf1a3919be23f8393217118066948d83188a2ccc0248cb68bff0ca4a2743f1a62617cc44d43778c0216042ff429d9cf237ac1b08e9683d332dc6f58d291b06024c08e8b9880e3098c12d88c8800f0a7400388f50cf2488c337807107e218a457981e9062e0a9c0c08377110a117c3b88fef01de14747cd437788ca19bc12890970be61b241bb857b1f051bf66168d091666359a0f4d40b07e207a4579829d11ea119431480070cf2488c337807104a2043c2f986c9212e0a9c37e837683d30a7400388f50cf207a2579c29d11ea001c33c83f104d607a2488c51b15ee24421f8c29d11ea001c33c83f092233c946a98dc9163a3cd247ac2df0539209608782a6853b001c1e1829c902f426431990748ee317c4a4c91888dab33fc675811d18e919a66958c47197a2e6c6c445419a5e364c6258b9b1985137e12890bb054b0da41b28df6853b001c14e862905460ef4087847e853b0fc40034071800e0f0c00380710cea1bd40f441d7a6363fba038c0710636001c05e8071062e502c03882a5053a1b54346800711ba19a401c846508c6189418b831b0aca09442f986fd04c6137c2a0818503ae009a37ecfa10af23e0a26fc905104a242a152c00709be0a92124c0e1170d075e0eb90c104911b56038831b0db101c600382a30c5201c427780bd000e155e15184df8c520fc61de847a84bf2c0c4994095812a325a0f4c3bd08fd02f633986dc80e30ef423e403988f6205c315401188be034a003c007007204240838105002201c42fb81b71a96316404d878d06f636ea038c28718c2355404d8f311e6e3c341f781e900ce1be4385840f017a372c052930c8023001c08281070212004401c807104be17dc26f85570cee014c36d91171ece0fc404a809b02ce04e460043f1a5a206dc2fb8263120a15c42b3837b11ea24446108db507e2475c1d88da88aaf137c12f85f7000e01c408281070072099c0db82870aae0dec6d986d51841155e0db837b184207a46cb44df84be06dc2fb8007002201c40828107021200e41288d331a8e304c0f484df0cee014c36d91171ece4b4448285710ace23d448883f123ae0ec469e44df820a304c0148ceb161e351499686f900c601240808c7484bf001c0088071020a041c084803909be1bf4051825f00a6445c7b3855704ca0dea2abcd9b1b8630941f781e911e1097e0088039000e1bf405184df00e204140838109050e11e45c9846308ca1c3437d85570066029c12f877118b60994974477181462ccc033804707de2e2c1bd81a91cc5097e051825f25d2316c0f48f028aaf028c6cd8c2503d2155a038c109261601c4439868b0db91bf626f8105020e04245f58c571dfa3cac038809b03d236e47ae8b330e1a011c37d806707e23c74006838906f611945c581a91cbd137e0828107021209445878c17162e354469b8d4903d20fbc03386f90dfa1ed43b8807119e6)) (q (ReplayFast.packedGroup 6 0x38e000804109da038c1dc845504e211ec18b93290c4218a40a282a681c709bc0eb80e316f600a4000804109da13942778287043607ac1de847b0c3a18941358ff5104a1b7c1f841eb96a62b9c58c80e115f22dbc5f841d78052014c00081eb03ad131e05e80ca83d707ac137429f970a0a120f5c053005207ac057821785be210c06941eb8082014c0f5829f0052000427282df0cb6210c33d864f0ca211c41d889110efe17d421d85ad1f92147a0f5c0e3054e0c5c13841d788f6187490340e38052014c000861f0c5211ec1de9206805309bc020802900a6038c27786d90d1a1b743368001007217cc3468271028b1894101818103ad038e02080291049020608b9333054d00a6029804109de1b7433686d900021394314827f053209ec14d847b010200a413892a9174a085c3674029808213bc02980010db21b7433a862908f6020440c829907720a6c13d827f0cb6139420780e3028a09bc10d80290a962e1426384b9050a1ecc08d8b17209a040c360804716ea018c63781eb18cd0a1682c84b880530004029804109de1b7433a8299053618a423d83b90db2020440c80e3028a103c10d8029182634cc63a86d515f63432014c21b00022e14020805309de1b6436e862908f6020414d865b0762131c25c873d0f6e00a41348284898f2e1460a8c7716c633b20a2c40f10a233d46028cfb18ca34046838ce303d601240d9932d23d1038e137804100a613bc36c86dd0cea0004314847b01020ee4207881905360a6432d828704360ec48eb847101c6038405f870720b6197c263855719ae36e40a28c56898f1c443d184b9098e189c0d38e608cbf038405f802b05521c443d1870d0972230466989b118a9189e61889b11941155e0d981ad1c51131e0d981ad1c550aa61bd80cb0062321a071cdcd16862e1c06540818c4e1a34138826f00d207ec10485f30b5e0de498c405380a601042768115054618a45ac800108f6187c154811309ca13bc143827104de4584101821b0762131c33f83bd220a11c45b386230aae038c60c8d4f1a9631ec6978d431aaa344c01480eb0101188e313862325b24c049aa40e381c64a0c2ab80ca81c7038c0728ee08aaf155c32f806a8aaf02740488cd8898f1b741de8680819700ac95640538002014c1dc847b0c52131c13840538002155c46e82a30552187c314867f08f60ef40658b470fd2014c6974b478c4e188c138805704de080c98c837925b11fa62ab804100022d1c46e82a30c3e19fc314847b077a032c91287e896cf11c405e8e6903563ba23f4c2870ac60ef45cc811b019e1fa2065ce1d1bee032c71345578002010427786dd0db2193c34088dd0aad2d1e08b93330551034692a80b702ee034259bcb3719ee37a49778dcf15d92ade67b8dd51bd206b4576495f80ae05440814781835a0dea3bec09d014230b237ec17500d51b7e10193e08ae702844af453581c6038406c8d5880030efc020810900010e1e68f8ea71ce22d1c6bd418b81ba0e0a05ec5750ae615b455b40018002130416f400187860002029c3671a7100be64e8c2d00921bf2000c001062e001c01784bf008213bc157402f80020c5c154804108ea077c277828704020abc01780531dba38647988d4b18b2039c2b181b900124aba029c0530ac602f46978c191aaa1df469f40bd81c202fc38686fb16e641fc76794651ded014e6168d09013a2daa000c04109de02f4029827108ea001c143810d1d5234a46f580e1017e1c343c086fb188a3a741f68001261d02f6138804109de001c36f80bd1a5209c4003804108ea1b7c27780bd16ce0a1c5c4810f05460aa413e818b1d5214d407080bf0e1a1e0405e8c451d3a0fb41c34b89817a37aa5b3c041000e045c25f46df84e2010423a84ef000e2dec3b88b6716fe03841578c451d6e3aa473c86df1d392dfe68f8d27181634543be8d1a96cf1dc46f18de11bb633dc7d18b67184d2dee086804096e731441b38c4a96df26c405f4b6b9c4e37dc6168e0f1c3206e45b3c0e307052d1e0dc837a93631c1c386905b0df62dfc8e948dd821e01023bec0e70dbf06e41c1454b980e06cc60b42b3856603221d2c8811172225c45889b1112901062a5804102ce0e940c086de874b0c5c1d246f988c611945c58b648a97010418b811900d20e940c08fef001912fe6f58e8b06ce39e21d2cb73054d0abe26086dc844b1b6436e864f280d040675a848b1b050106020810116f6010413888dd290e001c14382af08f2117c98583a5044a11fc1d8877c844b001c5a3847908be4c2ca43828717461c1c386871120b61bec3d184bf1c5e059c08d813b17264c0c5678b8d1712089474644bf995e32d464080e506f615d425c43a59816310c61f854b174603942ba8b66855f01043c68007008209c4a4388dd16de0e941438ba7023604f409d83b5097e0abc5e786f8968f024404e8cac855f2e6c5a387071902329c6558713055d2d1e5cd8b93168e3a9c0dc8e708df32dac37c870b1eba360a5d3c16700810e966218c450f1a152c0dc81ad036630dc61a8c2f074a014a5d1cf5d017e03946be44bf9a3e348c1f784be968f1c34014809117262d1a5cdcf5d017e038c6b94b938e0e1c3482d86fb26062dfe2238e2e96df041c020454b8a96302a5a3cd7b01b22d1a5b5ccb71d5239fc759454b97fe30f460e809706f5) (ReplayFast.packedGroup 6 0x1408c81e7062a1b3c2f98080807b00f402085f71c1630a46ae809b015d00d60e982af04d20f0c01a428586d6098c334426989de0c5408c423185ea18aa040d40b08120f944bd89f7287e01aa020cfa30ee202046ed403d9bd238346158d65174202ba01ac2af09de3d9c35d86bf03a61a3408c80170d3e02dc98d8231077611f4230810302a24fb41df840f006a502c016c0dd070e0104016803c84770ed421d4231802e1a34954826d11922c6c44d41d783ae07dc70b4217a53e01aa0fbc1f7117e15ac45e41e9913a07a445641ff960e146495341f78ae252ba0f5c023020507a626d88b883bb036c0738d8883af1e1c12f88b100d622742cd88a083a7130436e8f6709de042c9a790b88163027c0508e7106ce02c20c6c09f2589034602783eb239d01760688e6e806b00d402e403980723aec1b48e708087096c43d40359f46010c01a418b9bc62ddc6f84189990e217c6cf4031806600c20bac4191da1051604f866e82531d3c08bc5f321b9017602e8cfe812b025433740e384c6220204ac0a3012901fe0db81af036a01fc71c40dd81c22c42068c5f71d9902be7d1837b015e02fe06e8cf8815f0dec1c183bf19fd02066138de11aae062c6f14041888a2dfc1bd80411839018e03f806280830dec1c18d78807b1114020803c80ff4a1c59f4063836206e4718405f95ea10b202eccf70bee341a021cb4d0bee2bb2020c0a11ae6029c98492c51672047c3608e6c807b34542fb8d2c80730d9c1b58e80803b0074081403586f63572018c037006a35ba016c043014206c40dc8e491ada39046198ca325e61c949e8400780560dec003828d1b1a320c60f8e7f006241aa004c1ff031209b418f927f03a617cc178824e800f0dec0158c1b18fe35a41f78031002a1baa002c007008200040048005005a00e401e8a23050e3abc6948ea91bd6039405080bf17321c4408d87a3033612ca01cc02d000201042778818805b00140008041005a00f40848038807b13b422a83b90856156c23d4039805a0014004800100821394003828716f61dc47578deb1a52360c05392d517321204245848d02363ad475084330a3900b60008041000a00b401c84ed077211ec2728455085618745c792e680730104084804109de1b74327868d000a002400084e5000e00f402e811b021e015c01c80d102062df4a06842c80bb0024003804100020014346864f007a1dc432d84e5050e017408780390cea0344031815302a21d3c238805e80c7015c143865b00ba040c7b4940d2466017e5cc8ab68073015c327868d054618a401c405d9a420a7c67b403d89da045c02791bf0df200e601c8583263100b627786d8800b0104084803d005a0104276800508aa0024000800708520a1c8298deb1a5232dc02e812503ea3ad202ec0931731011e6f58cb7023a360a01ec03d005a00145ac861d241100f6016804109da001422a84110012000400382870e6637ac6948cb71b0631145ce811d0e0e416c981402d8002017c23d818d08be034c020800100be11ec1358463031a13b400284550822002427284ef000e0a1c36e865b005a19d4086846d007a043c023805d024a23d43608ac280bb32045af811f0d8232aa023c0471a42302c6358b8526061c0c3da84b8808f0a1c0158ba301c21c1c386870920b601745c580f901de011a02ec05d196a1d8c652405d80624c0c61d8c35188606b496040478e1a1bec383905b00ba040c0ef804700fe018c5ff402d80820004016805f8772001202ec88300ba345c381870b174501760818883008e01fc654403d984e33dc6488d57174601248f887071f1e416c6ef861b260500160208001000a11ec312800700120a1c01e80410002001423d826b08be118c314818d000e002433784ef050e1b7432d805d0cea034c46e82a7021a02bc5c592331f5e011c592821b0d82017c68f8b0f1bc5017e0408af300be2e645c2408199ee02045d140af8cde2adc05780e31816346c6888b851a4e06b41c140e39746038438687110f4612e46578ead1ca230fc0d68268815f3a8c68f8ea71c9e03940d682a880bb01040008005005b11ec314810f05450016003800900820a1c1c08005005a00f65cb8d29021a07a4451814f093d00b602084ef0db2237401683bd0762475c238402d877a0024003804109de1394276800108e62dec46e805d048a0e0400286d90d1a1b74327862b04fa4484337828727b220649778b37041e00b4112942f01de332435e80ae805b0ec43378395005a00f41d2405d8702001436c868d0dba193c315827f22421b0435f805d077a03bc1c080050d1a193c315827d22424f6440c92ef0762083c21d88c9199202be0ee85af072a174a02ec35100ba040a040cc271362324202fc2851d561cac657405382523344704811d1b4d00260208109001100a6573817115f100260298001008213b4272802901c609c41378317030e08d411b93672336020402b8fef08f60ee4137823b046a0ef41d8855f07020014138936700ae3fbc11b823103be0a1c0a2829b0406002430c81f706f2017c1ed8437010a02bc36684a51612354c7978dc91cce3ce43be8780801319ec3158b5315ce2c645fd8563001203842634145a6ce015c7f782a724aa4e9430f8217174a1b24254843915ee24440ba8f38810308d427684e5010208245b2862308f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c17c845522220a8c14d8b2f144900d664a8e02804700441a18023006a01fc08681ff02a6473c21984310a1e4c94976868d1fd2005c1e1810522ea09c48eb810b00020a347c082e128d6007c0d180b107062cfc1bd82dc80ff0d0c011803502a6473c00881ff086610c4287932f09e61a34086810b216e1a9400081cb0a5a0f0c8eb807e81a705bc2d740358786008c086803481674c64153404185b60e9201ac3bf016600d41a18f6f0022008c9768041064203b4287828500de0414138800101a503b602086c5016600d41eb851d076a10f2020c035002203b201ac3430166008c02892ed0d1a0efc85b810500821b0c01a80f70a1e004487b80cb81961bf40cb820d1e6103de87b834300821a340118051216e1b0c01a80010022042c80584f300fd00d600b80b7006901060118343216e0414008810b077e02cc976903b01ee045c28780fd076a0eec0f386c90be60104029857303ad045e08b947481ef04148058051242200d410080f705ae014c0f440b3802205541df80b301db0eec10a40b3868600440aa903b0a22008c02884f3021642dc80580ed000200d403fc2e10dfa0a2a01ad2110306435a011c02309da0efc01a802280eb042401ac3bb0811008e01a8343077e4bb4008868d000201fc0118f6709de4c141708271002e43ac1e1807506421b0c05b80b30a1e257c069c47306f102ce28e84d3001901d687583c3051a40ec1c3402380461b0c01a83bf00221a3403a850f01664aa44af82af016d02ce1df803500ea008c03f81eb0a1e1b14361868d08e101d61a1800105c24c1401186c500fe00d41df92ed00221a3428e90d109aa42340fe840f063e077c0fc829e8083014c1068f211e620aa42ba807480474c141a1801120760f0c03f8001006a0efc97684f305c2034c267846f08ea043c28e828b076a077402080230166151c37e41dd80a621ac2a181f681a7046418f81df01a617c436481178c3a0032069d0d1081e014c10682a280ff0d0c00083bf002214640aa813d02a640ec1e1807f1ece13bc170827121d6045c0d281dd022101fe09e8343077e054c207801102aa144428c8001006a4bb427982e101a6077c138831f022e01fa069c54100d60b4406940cb8dfa389a021cd83023e3a5a01ac0fd068600d400082e0806b03c428e93050be24bb4008868d006a11bc97a810f1f02438c13780430d8608c2021cf812076076440180530346073c02182b2806b0d0c1df9305002204641788313207609c41e18395051a0b5c065803507de0f92239c28d032e011c2fb8472897f090486a447d92a2250426d893285673a5c6c18e55056634a2152d0bb054a011a238c89b076a21aa1a1c3c308e108b61a1822c88e72c7c70c44718022193c84e42a399b2316402482a2887701bc1384117a076045a1ebc3d7228910a6137917504e1101604f8b44842b4e4c0f386c8828b174410a4095828a0252145cf0d1aaa3ba414580d287e30afc99d43eb86ce3b8a1f2c06b0ad628ca1efc23701190e9626f84be872b311463085f718b10e1e37e803487071bf46e542dd85ba34a21bcc06b1162220444687d1112d0b766aa85f71a950b5e7968eb30bee3cda157c3c305ad0aa66dd837b1a950a8e6dd8d4b1666316214fc601005e0dac2a0429b888e0f7a146cf971bd50a2623084d6850b03f4a0c42699d0e37740908d74848b005416e422186be377210ec63f0c8218f44ec420d913a111c45041fd899e4c1408c416d82da2b720fcc20703f107ae1da85a683170f4c9b440398072062a0a1c59d229903762cc9472807b037401e402d8c6a2692008c00516a20044016816681a7269c4bd806b1332426c4c6402d802204f401640af841a07f2031c59d158900b626080110dba3d9c069800507860efc13883bb21ee02bc0c881071ea616642ce8a5700c600b44d2814103d63bf2031c6dd269e001403186fd163a050ca2e41eb9db60d9475341438442343c1bd8d6c828326b42b889aa81a700440b383c30022050c0a0868d01a619aca1d85a10ab1034e008814302821b74277801701a61b3c0f0c61d2249034e34686b7242e12ec069407f83c201fc93441e1863e517457e825f04b60bec9d9407f80fe3b141ae8eba83bb091437e825f28161c52088d269019704441b583631d8902f60f0821d02e1004600880cb0de900b60ee80bd1a660a3471e40118776079c00b802d0d1a11f490b801083bb02f414582891a19074e55f84051571032e25e8b71005902fe31a94d6817b38dc695828f1d75007e00f81ea805b00b42608005017a1b747b38190817b0eec26083c321ca1b72057c3c321c900b600284c105b600b2040c0af010101fe1b083671dd9017608f811d199d010602b8ba508620764596402d805a074c26086f5023100f629a80bf19c5001e00380ca805b0f0c1df802c806b2d541b1836b1d9100b602084c10dba1a7c18a83bb09de15240e98035007a02bc35c84c10d1a001400b847d016e11845d2802d00fe43dc057828503ba02bc37e805c808313040204035800a130416d803480bb0dac02e40638afe018a02ec05d07063122031c07f017a018c73b41dd84d20772031c07f00c509a606d80e71ae617dc6c840af813e1dc2040c7710146026c614403589821bd41df803480831b747b38270806b00d426081d3055e3d9c13883bb1ece) (ReplayFast.packedGroup 6 0x4572365c2c706560db2362c195065609d415f93728d8718b43d2452f8c9a14ba35bd03f075d1ace27990408bc317841cd87990fbe108445b8134868f13d434385e1068d19be0e081c5119919ae87393ca8cc349142fe8061078a45f21f9c44707e517d60e2833f2395074e0e98aba8aeb41948548ac68a9f187423d44878646121a2a6c62d0cc1067e2eb856b0a9e15340c98399033d121e3168486868f0e6c29384591f720d1c2fa87c300e606ec3ef8575049d156e71d94c50ab519a63b5828c890f09e4243948a8ae715e42b98560890f161469d84870eb62b5a32fc32515c9189e31893b08c4b521484446238b421f0a242c2e9277d0aae9e582ab090918863268195065640d409a461b88ae11e230cc2bf29c11806372881f144d17d61e68fbf11a1082e31a820a8b5b15940184403880652fa2d3cf051b3a122c78542b18562125a2d0c5b71095166e0bb8e7c8b0718b40354575832604d22b9c3b12509158e31a8633133d157e95d83788ab70ca494986b28ab313d452a45578c3e19f22a9c06b0dfa154a2a5c183049234022a4c1ab036a39520fcc1f904e1151e7f78478831f03247ae832b031e1c1a2a0c5b522d10d66092812a84430d646fc82211bd914d63b08e8b06ba3a5a296cf0b06d23ad226fcfef2272009a26bc0a7254913564788b01120d134e4fb8a3b015a2712268c5bb0c664d6a25fc0a728c511de30e847688db11b425f44c78bea1d7a25fc9eb22ae2312236c9eb067611b2239c8fb11c511c62b58a108097013402587e488db0d1444c40558b5e0154930443da3ea42e221dc5d928fe1332218c27705f65052214c5b50bb24712081c103155d103e31a90fa839b0734013435b88c211e21acc40f06b60d646ed440fa72e0d946ef4405800a241a1f4c3cd0f7e525a1f2c6e509990e8619789bc872b0e4c23f438f800a284a1c3d2fd1a7102960528a168707281c30b89de86f32864179c61713e10b765508a0f015a279a16bcaaf142602b44f542b3a84e281a157c63b065209dc8e48f4885531b741c7402f805e27da152ca1306522aba151c2c7137d0a7e81b929a853b52c43f6429b9272273c4c3908f14c10a3619287b8851715e494242859eb22a1a12ac5bf161508e680d86a0836321c442688370362211a118c5f303aa2c54127422f8b6a3f7411e42158b6a1ef208ec22f047216ba068cc9901a2370408e8cda840f16d47ed823c831f416c567407f831e51c2020c04100fe52820fec0930f2d07de050872a83e717643a6412b81c204aa0f5cc851bfd079e04e83a081530cec05441e18b76205a0eec5b904a9075e2db83e883630c1c0f9419782a212fa0c1c0e1170905be2db93de8007037c001412b8132253a081ca5b088e28ea07bd4490c36320408f8c9081a304840928c8881973a4c9d08dde814b185c4f740a3907a0a7204dc8591d39020634882f280eb1744031840c80a34edc29d40319fa63f64217402f940e136c50b4023a43617f2003c5b30b722412000cb710002008c0088081006100060008007087600c2000c0110046000401880a500ea001c0179111077e0f0c02890b716924844065407f824a048464640758022008c867826f006300440038075005e042c0184075877e008c0088f63000e193c068802f00ea11cc0858679054901d600880231ec6001c32780d1076a00047b188a1165e2a9454e403d812e028c65b403185be0e92000c4c10022008c017800700020b6c085920104de0e92017c105000f2dc4003400981320192003c03109da026c03a80310022008c3468017000e10a4052400780224a0c03f80310982008c822809b00ea09bc138821b218e08cc1da83bf03be046400082df03061f8c207802f0a82002401e816f000d026e01884ed00fe01d4008802300621a34822801714c61b3404d81190002438c86882f122ea0c7a04dc011004613040188a630d9a01fc822811900020b84178831f03be03da03fc16700eb0044011920104de130401884ed00ea03bc07881190022008c900904500020b7c18f81df01ee054497b808a80eb0efc03a80308083359c712812b193900c602080d500620044011807f01034bdc1df92a9047501fe0088023008200c4052809b0982444403f83bf08ea0f0c0408270814b0f7c863808c81034a14065407f8062026c02084c10022008c888845504de09c486382371ece000408c8009040e4e1c1e180ca80630efc02080d50082026c081807f01021304008802307860a3416e90d121c6015c97b85f12042090416f8b3f076a10e401884d1014a518a03fc04101aa004426080230786040c02090d121c6015c7ab92f70512408412080a503ce0b7c59f83b1006201fa081c04101aa0f0c008809b004608ec1da804108e608340c140a5814a040a04dc04102cd01fe1ca82dd00fe026c04e8ea880ff0dec5988d9280830044011920104de13040cb801100fe04240008040832f01fc08c8011004604ec0f086ca80ff0044011807f25ee0544a3e40f781ee0a7a03fc10f0002008c00883bb03ce1b1c5b88599032e3d5407784550022008c1da920104de022ca17808100fd065e0118011077604540f3813b0d95060e6dd8c591a963c847978b2919b105be0d881ab1c59045e2da8fdb29ad03b60768b0281ef101423640ed96be4e2c6c040b1a10246aa03fc34d063e)) (q (ReplayFast.packedGroup 6 0x444403582ab12950fce1dc84388707193c3e882f501e60d42058c32501620a32174c321064a1b242f98888855f3dc419382e910810a767b88f4105fe13ec8d940bd85fe07143fb86050c12290c33440a58a2a0abc052850d0a2e13cc05e829d0706295422f800b08f246842778a351fe22ab21c1c329295a209c1c18767065200144cf888f0fda2a7c7b3890487070e0c1f944d5800a23621fac00513050fce19494ad104e1b8ca4683f307ea0bfca6b43f594b20f341718005285a156a1f9c6330c6e00144d3429d89e6145c2868515014a0abc05e8a8715060ca4a5688270dc60a7454582ff054b18cca6b429d8a1a0abc543832909e652b44138767000a17944cc40bda91a02f45268a87065252b441588270ece0a744cc888f0fda0f8454588fd0b2a4cf48968a2d09b20fca14ec005150d02f605e829d0636496214ec005291a0b8c1528aad0a62061c48340bd82360b8c05e8a55054a268c14e8aad1566402214ecf67053a241a05ec0bd07ea3d9c36c832900d652b441588270faa223c52c884309aa159430b44d580160e5c27690f487eb260c1fa8f67134e16fc7b2897b09b2002c1cb90f487eb16d42db89a7267a25ea05ed48d017a260c46c83cd06520bf40e085b9239502f6a468329295a20ac41387910f321f543b3888f0fda1f641f085950b1223dc00584ef21ea0e041cb88f109aa0c741fa80bd083d0abe052851713e20abc55a838380d60bce2778872855f0bfc15789a9278218d481b882129ae2aba157c005155d09663448fbc814b145c17983830a2e143428a80a5023618ec12c855f130613bc19482ae8abf096424084f30abd17967b387ed11f9157e056865b05c61cf44ef855f079a179212cc65b04b11796356882b0f321794168833f0e1e17da3ecc9a70fda242a30bca39155a134e2db93bc8707145c1718379015a14544e680ad08be143428b84f305c61ab44f789df1faa134c27690fd29820b72052c51705c618b405286310cb61454286851705c61cf431782e305ba180c303865b0c2e0e0c1bc855f139a431426c87f88bef415c2fb470f8126028420f46cb85f610d619487d8848727147b38a29146a10d430d824308b200144bd936101fa23ba30dc31524b1090e5148645146a0b2c7e9882904861606002897a848709d4342824326c2241221ac9f70b020b2c51486450c3610d4a2f870f0d961ac2387c8f3104e1d9c38744358b020b2c5148645145e13dc35888270ece13bc21a88f30e1f42244e346cb8a0a03cc44f461b93ee00142c0c58114520b2c4be86451fa6209c3b391291ece23522c0c2cb1ece28d451486451fa6209c3b3923711e10abe15784af04ee0bec318861b0b250b2e1978329066a26ec078889082fb0d14323863504ea0c2415f82cb0d96443484c86970b023f443a68829105e03143a9875d0ef247041498a371ed606bc0b4817d0e1e4d42365c3450c8e206c40a88210eba3d043bc9193230204847b542cb857e0c2431a92db06da1604932877484b30c6c26e425785fe07148178f710ee61da43e6875d04f20c94365862d29160b2c12c82571f591fa632987e88e57060442f43578b861a5a0e8c1d106ae256c2b8895c83a325643958956839b07440e648a1891a122c76a46f587361bd244dc5250c6e198a1d0c3290741220e9c089bc90f703845c148718c82464242fc653217a2b8a038c07111fd165e27a859690b31f043279240907b251c12d8a928083438c02042998ca619fc14c883c90a313fc069c4fb1149005e00b80d283f3005c0fc4055802e015208ec0170239020600b8080909b005c983405f802e017a057c017015d0f5600b83d4893f005c24f43fb802e0fea21bc017086d212e00b8ae0907b005c9c2483b802e456a412c0171135206600b8ff6902f005ca104803802e45d2211c01708451fee00b92d8816f005c05b47e9802e43ca3f1c017242d1f4600b87fa8b5f005c2d7462b802e18aa3dfc0a11da50bde17f82f68f7b12e48368f5c8f730d1493b40b58c2a02d23a0c1d91fbd1b5687180528d2b13fc2df466b8cd61b52155c62d2922206c3e686830bae15ac15586948dab18f436a42f78e820bda098c32d02611b562eb94808beb005c13d927b2269064636a8190867f0bec19f443b89ee10ea2f3c5e70be90a7e2f3829e855f0bec157407f8bba01fa3cbc2fd15d116fe26d8fd5203a180c1e4860d12c613122d4c5bf0b510b2e32082ca8cc71934331478185fe20ea05ac6492705007605a801c8deb13d459545318b8614c203fc3251f69005e03f80168177029c96a407f80fe02ec37a407f80fe02ee26080ba8eff468c47588da80ab02bc02a477d87da113a2afc55f00d51dc621584548a93152459e4763912a0cac444420d841a22d23b0c4bb000117de31d92490cc9152e1de92c8830717dc78640df8306037a001c0330005092657e83290205037e124854b01be338a3afc1b714551d36197864720c2497239ec06b135225a405689728e670ca4a18472b8ad615c44aa471595fe1b720c8c965058e2652069c1910b92034a385c51124021a6436e46f98a321b7e11292f68dab0afc16889da8d8b192c2f186c48c4309d415f8620867f18ec16882770652494c8fd429f867e0a7c3dc46b7876a1ada2c5c6310b1501462d980508877116421d46cd8ad60b1c1958ac90c12) (ReplayFast.packedGroup 6 0x18445d864f0da213bc7b38005014643ac440888d04aa22c2030c0610092010c44b83290bb23f444138767015e3d9c44040af865244a2030c0af1176012445a85d90086225c075888101c6070417e81d70f2e16e496e9245113a01843f783c509e217347e040eb9ece0122057c6390146183c024809b0086225c36884ef1ece526c8758881111a16a445840a38136012402188970fce1b44174409b8092010c44b806b1ece220445a93a31129012645a8005111a010c44b88b923ee20547b8830327822252021c0fd115a012444680431ece0c4c2fb88b9113a22d444a83090c3247dc1058889102a13cc8098f41270222ea021c049111a02bc035863111020b6c44a88b526c229049d888bb116222cc32a861b0136010c36e82a9020e028a057c881112a012444680fd115a02bc45388b526c222ec32780eb11720c54368900a81d722549b088bb0c9a116415f82750d0e18d491c91f70ec6206c40a916f0ffe403427980db8b2249e2057c65b009203e407a869108be194c3f4800b01020bd414080af111a22041838895057e22d49b088bb23c2083422a82d91d7502be27684de813722d444a8049111a01ac16080f901ea22e4021830d017e076452e881b1fde009c45887cd0722436c2c5404d879210ea024c0051169010e45c8043000a22341908309009222ec1a588950c322222024d3411129010e31a8005111900f6489800e802b03ac376400f807a003c0b38dea801f34a401e800f1d5e00546c184bb01a9005600a8c45013202ba00ac03d0086473c0868d2900923d8406a8d83002a4c940268eb4802b00f4021810d239e01247b080d51b0634a400a8ea900bf028497e4049807a34a400a80491d52028496280a71ef6360a024c03d172e010c0868eb302164cbc00a85350d4a017c20081e88087003c7578cb70092010c75a841702a501266948cb701261ab400a86fe808734a40078eaf25da360c0538cb70126026a007cd29001e010c06d80490a69010e04c80431889036e00a87c901b50126694810b188a026400a804901b74bf46c140498216311404c803d002a066c82b4043807a024c65b804f0e11003e01e800f09023ad424580d51b05003e257800f0d5a4a8c0218d83021e19a2021c015020100f601e80491d5100f601e81551d5e010c6c1848d07663a8201ec1570e361e8c0aa8eaf007a37ac0218d8301b612ca0abc0431b06046c08041558092054e1df8ea8815f036c0ab80ae8093010c6c18d29014e00f46f580a102364b12023c48920ad010e021814b196d010e01e8deb008605346c181551d6a024c02340439a52010c392904d0e46416c74b80f301e200f46f58093023614d4087810b1d6631140248acf00ca0c940c783e7088600ba021c03d1bd603840218d83029e054a021c03d1bd601cc08d80c101b6057429a810f021634a40218eb3188a3aa473f86f71435063e01e82d90145054e0fe8eb4807b00f409e8eb482031fd4694403d9a5204e465b81531d5200f40808eaf0f1a360c38b83b51d41054e08083bf1d5d040609c8cb70f1a360c3968d28815f00540b2409b802a4b12033d1e71cfd013602b80db002a029c96291ef01321c1c622871302161fd424785351d4205442134047a61234a2007ceaf002a3ad40078d830916135c694400f9ef63abc07480151a52013465b809325fa4b140238d83001e3aa40a781f71d6901360a9814b1d6a360c24584d6808f03c40238d2902163a2c077801517320a1c1478e331f3a1a9ca164047988a011c75780e9002a3acc04c81650e4a41347548e7f20ae32dc0a9814b0201011e75780e9002a311404c8d29048a4bf41f38d83029e052c75a8cb7169e0d62021c015264a055465b8e970a6a042c0c78c44802b046c0af91e3008e360c0908eb500ae1c240198d29014e518c8f18d831a52029c04d8c4502be011c0908eb5264a3aa408d80570e12010c5ca8b91002a3acc0878e8b015e4d44386804d07da3a7405783bd1d6d013637d878b00ce113c229806503c6176c026837c815f06cc0d68e3316d2395200ad1e31b0634a4053809b188a065c15e815f008e048475a93251d52046c02b8709023e2e545c884d902320be41b6877707de00549a8879d0e1a113c22986fb0bb6079c03285b90095026e8f18d8302423ad40af80470086046c5cb932f160e42cc9658241047e34a47508e55059a069c71980af216e0f9c1fd809a859b478c6c1815f0236011c69480a702423ad402b87090066518a0cbc15f074a065c0858c44832f478c6c181211d6a057c023811b074a010c69480a7021e3acc73c93251d52015c38480330d5a0fbca318549059a065c8ee92fe8e130284044842b1d511ab60708d288cd31f2429a465d8916415a0bac175197e3b6420a8ed482eb05d465d8413197905d620b81748c2f22846c545f7862603c403781670fa5179625e94a68b1317cc364415782ae1c922afc9eb0646284a2adc2b70cba124a224c3b323ad095e243825685ab112416a836e86af170c1ab874703dd039632980e509631f8c06740e58cb6002c347868d090250a45f984b10f661c2458980e51d06033a298c5031269143622f884a890b478419085f10b6a3ffc4978ab105fe20548068f7109090aae49e9041287211642798889124e0aac416864f24e224bc2c28635000a2472155c9272932))) (q (q (ReplayFast.packedGroup 6 0x1f043ea924122b23fb4925897287df000450943ed8c9e19ec872928507d90a2e3278579051619ec87283ed800222645008a1d141223a4185818882b70e9c00e83ed142217cc32786c926264334346851d08be12f40ad83ef16690fb62f9801d219a193c36493130d1a0fb428e845f097a056c25483ef87624b221f6c3ed0be6505c4ff43ed803a193c98984810c9e1a34426819713f60e6c6d88043018e26fa00ec01d142e01ac7b384ef21d6110c4738a0f12e62904509401d8d260e9c503806b07da285c4fd862d20ee00721f6c06b142e281c02a801d07cb18b45658042803b00741f2900b142d00764ff941d22f60f9450b831b003a14321f2c06b0d260f9c31689ff22f65074829802f140e010c4fd83d3a13e2054806911a878b16dc3ea85a108e24ef21d3c46109ca00321c1c5ed24f90d961218a3a828305044d2435781da37cc1b281ea845f17641174305860a07041ab437d911e1d6a1acc6d10d490d2688a840a863316d4316831907361f6c7e3866b0dc61fcca6b836512890c36368853c859b09b400742ab84f20b9a14cc25b001d0a3e7fc9185075a09040ce8673094611ac24e40238bb2008a144c5b321f105762e6815c848b14b471242398c9e19ea117d2dd0fde0ff2030c0d5019e01841aa415b82b6127a115c50b0cae1a3c2588afe844b407c2748461002211e20ddc3430c9e1b4433f419f8a0e13f454b415187864612094c07b047102560948151012a03c450982fd120d04a6138812882a302540dd8151142a4fda0a8c26d037601540a88095033e03c4508893111d206f40ca86c512ea0c6c16641bb833e0c8c28c8055293a054404a806b0cde0b1c9d3415184a250f4094c5190251025628c809520a6478422f865700220534253409580aa13bc112815103764fdc000813b0a320154a4e8cc50d520b6c1a7826d02360254a1e82171cea39cc6ed814d0cba35ca0a8c1bb02a24fda112c1bb078211220ddc5f103760d3c042827121b906ee2f88519000208ac0dd8225000a11dc11792e68457167402a82250d5208ac117c51900aa527416d800101e209b40cf943d00d6085c73a8e73029a35cc2458a6d127a41444ff422b80021464112920325cd0896277805483770ec41f941b5864648ea0cfc1b513d6015428c94090c9e195431c834f0be203c44df806b13d21a247b3819f0b72237a0dac51900aa52740dd81b5125601ac4b582d101e22704a028f6711c106d60dd80550a3252740788927137e06d403541bb800a27aa0dad3f512d1015628c8225002e2ab4122801700aa284a0b9c5e3051d015600b824502e603cc4f58a8726be0bfc7d89037104201543f58a27153628d40d3890680ab4d7c26c84db146a17c434683d300aa2a6a0b9c017129901562e483971cfa015420640178a3217c434681bb061a0bfc00b8173045608bc7b18349124e25244a082ab0c66245c560893d036a232a117c2890a3208ba144c22b0be214640dd830d02e60a22115c519044b48041a7822482e7096c115401782e6094428c801702530d3c0428128802f05cc12d81bb061a0bfc14c85190be21a341a4801705550d262f8838328750aae499894108fa121411e8fb305550a660b9825b061a06ec37c83210513249c035827905fe16d431690fa82e714640b9822f86421b7a0b9c1bb061a0bfc0b9822f10421de41b685f10a3208ac03582c705a20a2400289188513146436e9200845f16d417f92e100d508ae17f85b50d1217740e28325045505ce18681bb05fe16d434485190be250ec19081730bba0714115c22b0d2e181430480b1051a01cc3b587d50fca4fcc1e28fe0845707142ee8689103a20543a587d51ee208ac9f993e700e6111421f417383760c340b985190be250ec190864f27da0a641a483430d02159411784d9051211f2117c2ff047a08bc40a858f0bae3dc48178928869317c4346801685330bfc15e836d0eea1d9c371881082e714642f8943b0642193c9f682ff0b6a197c76f857905323dbc15e836d25c61dd40b986e30fa211f4558401787a600140d38016861b146418683490c9e4fb44a84349861a146436e920112a10b562188775100e0dbc1b682d504ca099c5c1430d843606ec4f78951000a096c1f889a685d318c43178005135d062e037818a802f005c73e42cd834a393214cc64f230a0004340428f8c9606542a841bb800a091450b82450a320a3c0dd94d1142106ee12289bf051e06ec035428f8a32193c4df897327da186449741bb8ad625cc8709432833f067c7e387f3010a0a3c4a281bb29750a3e29385d70ad6067c3ed8fc71e961fcc1e28fb6848b0d3437c423fa72a450a11cd4a90f1207a62ed83c7088e107a0f3c0e515fd078e91f928c837348fc4dc41b58a2a17441e984690b5e1c5406681cc834f01bc27683970315066e4bb892112da265c4c486e71365065e1da83b70cf5063e17c86a328590626a1c84db0c01055e1e6815682bb17642dc826303824b7417e87970fde19820abc2ff055e0c9c40a881129ae1db430383e482ab12941d890f480bb1eec02e818882a713bc11c8011227904060da81b90bf503fe3188307223d03ae19683231131038e38086a0815f21cca2140a3897a0a6204dc0850a2a0d2407f81d90e820e9c24e40618cae1f8a024c5f320420d2c5a04043916a012404d8043112e) (ReplayFast.packedGroup 6 0x1ec43d98785209a01141ce8ef70026021c77f8009012612b403540099c060f9c1ff800918a1024e0438eff0902011c78280e10f1a380c07484b30f621e140228ef707461edc08192c7013e02640498e8b18a2072466641038ade061a043c48101c2011c782878d1c0603a40278f0b09661ec43c283a3008a3bdc3db878b01420f14228856d030d011e3c68e03010e1e3470180471dfe02840a54047897a1e3470181650296027c04c8093008e3a2c6288ccd02a20f040e48f0d0206154a0b2c78d010e380a0a5c49b1df612040a5878d1c06013c0fd8f0a8297046c070878d1c060594394814b0e0a3332070cb710f1a380c0278f0b01c207ee02181270f923bd2070c11b09021e3470180e11e0a07ec0ac8efe83f7046c208878d1c06011c82b40e181c2052c66641f593be281c19d8a8c808f2f0c04f809901263a2c6288ccd008e4a9c1fc84010ff505660509056827f06a472d411388ea3bda070c04f1e161064045c3b51df5013e3c6804e810f038469c404f83ea12647828e0309020564050809901263bfc62882191999011e0278113010e022c8f9811b08563bec7858047027e34e46ce848f1695011e0e4800f009e044c04591f31df610ac78580870236380c04f83bf008e3c12089c3b903f6380c0898b7883f711542158f0b03f6049c0908ef50f9236720fdc085008507268df81df009e2f0c5a481fb041238fc21192a70782086c11a8f0d07720ecc72d8ef71df605a499591db2429061e1de8f0c8257042478441038b920e5c7b784ed0782409a01bc0371772040c1dd8bae806f2c1401b8b21014e4b540818baf006e2c84246812a8207040c0c3414f9fde18aa081c7830e2200dc5908f5d160900de3c68f7b029e2eec0a58aef006e2ebc59d8103030e1cdc39281fc806f3dec01b8b810f1a053459d8363175500de1dc803682b3478c82b412b87622eca01bc3bd07622ef41dd8bb3006e1e3459d4037960a2ed40508037020614a4293802b02562b6c0ac8aef082a0e7c3c286e103664ccc5ad41598a56013c0ac80d5160e120411a873f16d905665dc8bb50142046c0ac8047177504ae5da812b15de052c7bd412b882a478c09541878a5214941c2410382062cec0708b0482071e3459080d9160901f619a832d13e101ce7b380730206295451a8201134601f40e481870c662a6a03ec1030402268c18b8f6708aa1b6403e4201820628d40788a1314aa01cc2a08f670c6a487440a8f4103922abca46925d13d507268bd870b14de41dc543410384a203c403981c90a82040c51285db040a20743ea82010bf9081605f858084032c7451285db01e227dc42a88570392150408d89c5064608b43ba888f0b01040e12880f100e607242a08f670236080442d89fb10ba081440e881510421f548068f710ef2081c58e8103045a0c8c4e6422d86da0dc407381011705040e2ec85d70206294c8bd834f0e161d3c52386b31499081e2fe858f205e2732102c0bf07e9080612885db088e0c7410387f109b61b8c05f800501e62662039c0f11ece11541288a39155a285ca348a59063a16dc34485db078e1fcc3f887ef0f2608045f680731e960be4172807d069e3c52100caad14721b6436e864f22f61c2c9f68a73151613cc22c884507320e6c0028aa7134e158454f852f13dd01ce1288f67155a0c743f7879301e2285c08d821b03be3bfc102822d00e608dc0f48f1509e60ca49008ab480fb03c47b3811b04a201f477f81c914722ab455a8a59063a17643f78f4124ba27ba0e4cf67285a0bfc1c7407d8436077c1288afd02060924a34948d0a820bfc3b28ef5039208cc11b8e5b199a05c404b8c5100fa08043818e3f0e621cec22d92db234d08b662c817119b102d611680c70a060e6c05a43e58d4243ac2e7890487a7175c92843c58142104c963435f8c620ca416889b4867b0cf41e684fd22f21844302860b0c264ea20f1c5f1103106e60f181b883df0d7c0f743a786460afc9f143478156132a00dc01b16b90a8e27c927885170494663418988ca0a0c3154061862a4d3a017ca87003b13fc021400b801600742f9868d142e1b440358a13005e1ae40308f67000a0e9c47389731482283c2e3882480c300741f3800b142e00bc35c84f30da201ac50985f322f614644ff89fb15fa3d9c002863f078e0f14473897308362034a4f8a41142215944878a0e805f1b440358a13137e054c017834f0e9e3d9c0028a1111ce189c4b9402f93fe1b4403582a3137e284c02180c7044a001450380d505b613e46c7400b803a06244ff800b0cae17cc367917b0d1a1a4c0308714801706244ff917b00861a4c1f385130a1627ec503802f08be0a2c0058a13068e18d41f64347a13e20743c888c3070211ea145c62d07a50626349818900d60e9c50383e5213613d402a89fa83130a2c0218a1303120e9c50341898d260624002942c8517284c32785c10d2617cc1f3834f0d3201549f68a07005e27ec279834711a2188c508415b88f2491c23f401d803a193c989804302b6414c4ff85f3003a43340ad850f140e0a2c50989bf141e226c1f6c00512e50a2e2f9801d219a056c28790530c9e1b2419084f326261a3414583ef0cf614fc412428b80860fb42b2828b142227fc503864f0d0e116450983fb137e031c1f943fb88b20f24a1c84c52912285a1f9c5d70f86)) (q (ReplayFast.packedGroup 6 0x9d419794bf02ca20a4130825d0ea61d7407f837b15ad026602f880b125e0b4402b8007140e48a450880cb01064a2404c89be8197017c02b8a07137e509c04cc307080615a202fc65b204a0de202bc0f3000f001c00fc46109c60032003c0070cb6007c36d400780ae0be400f80430cb60a1c7b384ef204a43ac0c1800715422434520816c800f010c7ac8335141e001c50940578cce007e32d82871ece13bc00f93fb120e0c1c02b831510ee3d4c9a791871536166451a829515460b6c32a94d51c69015e00f8f67120e0c1c0218a1304ee0c9c848883f15361da42e3896113d5007e00f8057062a1d84277835b227a11e423f92030a3a119402f86c11eaa0ec41dc895f10d5017e28e85f1062a1a2ca3a869f1049015e02b816709de10f200fc0570c620a1c0b3865b02a63d9ca3d876109de007c2e380cb0c72195406a847707621bf416d82170702017c04c8a6a8197007c2cc84ef1ece1b1c34f90b8803f08943b084ef1ece010c3458f531eaa0c5400f40578ec213bc7b380430d1617340cf934f208a0c540d48107003f007c9018547104a015c2f986bf04e2502c06541a9a69e0c543b09045033e173434586b90d7a20920cfc4e906b5067631e816a8313196c8124187865248ea0c1ca8300d63d9c47e8a41150d00ce43583a9006504ae343812a82db01ac50f8327136e245455e9091143d001e0b689f3000d01c61368071001d05ee136829882d715ac1e9415d87021114915923106ed040619485d9239a1abc922837106da1fbc1e6810101ce1efc2fe401583ae05741214007920a001c3178571052e060c19a928b243e405449b882b104e099c13282d120f21d9c46988330a76005439a81c702f605ac173418390fa0d7c43f417f8bde46dc0ce83aa82eb05fc0f6416d84c629042b8921f045e0cd444541659e861ac2069c0d3033e293c4288a6481a722bc06988c682bf192437a40db84ea18c43438641018e1164438875b07b2036c3fe4157822a11e20a8cf6d05d504c613c832d08b213e42de871d0261053e2f9826e824336146f781211d8d052e23d826b08fd05162bf809f8caa1572001c2ff0c5a09e419182c70c82121ca458d3b0eb61dd440382b706de0db499f809f036e000a0a0c63105f61904163832308b20b5209fcebd0d823ae209cc00b125d04ae13c833908b23dd415184592905048e2d2816d2586084a08cc2bd05f20d9c110411391260b1c45441058be63f2a02fc05f1b16363c2448d86820708849cb835d06c639aa065c0cb020604bc0938c90820732cc0918de681d318bc32094c681c345b44078ad081b3006437040bb8cea4f6a05cc06b015b237c05688e680c7443c0378062813348b4874402f955e27b401740418612026201ccf6701ba498c05c83210072187432786570caa010416f9013159a042489a8479077e000411d806b13d60ed4163817501760a6a020c03901ba02e432b8b610d760d348098041008500e606e8f670d8e00e436e40bb83a2074c05d806b130e297c8958a608073083c06e80b905ea00e406c818105b100e606e80b9069a059c06e81cf0286051405c82f5069a404c07083c1076e3dec871843906ae083401c40e182321a44315846f0d01036634880f9029d02ee9a181408173511c89140a78a4a18dc13a879481331b4c00440979ede0f047f44093a4fe1572045d0011b2500f6136803c810f0c7c3bf800880cf13f40ab405f8182185a027c6910be9011e3178a70808b1a4ca16403f804a0e0a01ac691031100ce1a58230802703e40134009808e3c140048d9d006a169c2468efb00264b2c6664013808e3c140048d9d006a123477d8033012e004a019c033006b011c78280091b3a02ec69c4033808e3c140048d9d1a72029c06c8033091a3bec05c870d006a4b0401f40358012367469c80a701b202e438887a3008e3c1425c80351c06011497c80c8808b196c1648102806b00246ce8d39014e4b140af80471e0a00246ce848d1df6169c08d8035023e10cc77a804521a9011e69c80091b3a0efc77f804f008e3c2c02f8e030272333404b87170115017e08d805e809f011c78580091b3a059c70181210085011e1df8eff0012367469c80a701b2011c0278acd020a333462880670255013e0238009009e046c8718034809f0efc77f8e0301420382023c04f260a0efc77f8047260a021c074404fa60a013c0438093027e0264089413f9a7200246ce8035027d0266043804f0126380c1df8eff1a7200246ce8099027f0324161810385be3b02074ce0301c300241c38d9c813300246ce8d39014e036408d811f01723bd4386810d008a1e2c62884110ef9024e70183bf1dfe00246ce8d39014e036405c92fd00d61c3408c811b006a0b4c3c591cf1d821044170800508a1021e1df8eff0142021c701404f809e021c0048d9d06f634e2043c3bf1dfe025c0b381471999013e1df8eff1a7200246ce80331c06028425f404780123674701811f1dea00d4954800f085a090472d81a902423c2c9658efb264610440508d3901b200ac1d28f3b0cf2060a022c3df048204fc007403f87623bda004c00916e1004e1d98efe8013002477d84a10f1a380c0238f0501d212045e187e300263bfc25987b50e4e1e3470180e9007e286a009c00907663bea004c78d1c06011c78280e9009e120407083990966) (ReplayFast.packedGroup 6 0x508a02ac4ed08a900f6002801f800e021a00ac00700a9003600386d90079001e003800d1ece241a003c01f000e01ac1798014803f3d9c00684d4802b00540068f6711f1003600a8059001a015c002801f14fd015e00a8059001a016c02b89a880b729d400f82f30231007e27788752935003600a84ef003e003402d80cb00b605ac18a934f09de3d9c85c80f102cd016e2778005063628041ac827b1ab5007e02c801500be028400f805b222e059c049405b8132263200fc05f05fa070434484ef1ece02540568153015e098c2ed80e30156040400f83cd00b6263200fc01f00c2262a080c98f000e29e2071c0af0b723d9c04a81530bb607043448a2908aa0f1ca4984470fe23d2c1708191173d02be0358007132502b60028a6e814313bc006c45f0019017e277865b01420bcc32786d101c60c84875805f04c606ec15e898d0eaa29aa02fc0ad1325016602c86ab002a017c277831b015e29ba02fc6ab00be04041798a6e820340940a0405f85fa0ca402f80431346001c3f6806b0ed21d7453780a515fe27ac060807d8c8e464a02fc01f0509016600a80050202017c03e800700b201aa080c0050d564094179898d26c2275a03ec0050d5601f202cc4ef00b1017e355805f04c616e400f8973133221240e082fd03ae040208cd02502c90286277831b06b201aa049c4ef1ece0c6c85c40619ece007c0c18061208a1b4454a8903151e28340fa936280fb3d9c50c88e712e6024c509405f9ece06c200ac481003e13bc0b680150636445c002835906ca2a1c55783c909ee27aca5f882707b249e200ac16d09023d9c00f815b002a017c48688e711fa241c030804d06c9017e00a816d02b605d400f830700be2a1c5098aaf0d0e116418a861b0c8a00dc54d811913d5017e0b68175060e00540ad8481003e098c2dc807d030e19142ec8fd3006220ac41790790e8a1f543bc88131f9e0db41b882cf0142017c503884f26a61164377804d0f3e0fa4227405f84c60c1c30d806100be0d940bc94451ea1061e183801f151a28643438459062a186c01b8aa113e2193408c407d82b605d40c38a1901e201f20c3d361066a010c07889be802b05b40ad85ff02da056c0ba8f67003e00544838a87155e13ac91b401582da13bc0ba815b0902061c00a8056830f09dc7b3801f121a0bbc47e415b82ea13bc7b3864f0da20d648228f5521d6038c17c85990b620c8486684f30196061c0218095061a062454d876102b506267b3801f0a4a095447b88cb11fa241c46f83cd0bb609620c3c64f0da2038c190835905f243ac7b3801f030e0f9447e889b11bd032e2778359062a1b4487590451ece284c0658a0f0ec21dea0c3c01f03820954541876f146105d627789a302ea1d84368815a82eb007c4cc84ef13463d9c46c8481135200544b98061009a25ea0b6c06b000e3d9c0b6800511b205d418a8141274625a20bac06b000e05b4002934f24b213744cf81750f9a23b44b4417580d6001c00f899912f60f247b388d90f821fcca498983012a0a8c021416d80d618fc00384ef1ece007c4d18a870636445c35487f90d0e116426e8a350b622a6c1e4816d0f82133427a84f914aa0254021416d80d618bc2928f670ffe09cc15382a11f4215949d58552823318dc3ab41038442040c08c836106d639ea0b5c96f000e280a02bcaaf04c6015c4f8416592f2001c510415392fe001c524414180d6001c4b940ff9e521b0478940eb80020d6a065c97313ee283c4739087027102b632786d104aa2a6a03ec07d0085027607589ea8133001c0354093a6c226fa032ce2106c20b7c7714053a1aa014a025c2630c8e0cbc2ec938110561f547e7882f0ef220a43ae874526c20c2c9a0804b102612dc1b88609038606fc16282c301420aec375904d0e5e01940ba405f93ce4d84002899e80b3098c1178187002a159415e85e48097098c2dc85d90d0a0dd425b93810c8e0cbc162882b10524d5c3a287d50eba1814304881327123f3c15d809d15e2012c377920480af0afc0da4007800e03c4168805900ae0a1c003863114263d9c04a88e713f6098c2dc8a410bb606745078a110bd619544878565249e26fa02cc2d100ae001c04981df00b245eca1e933b247a249a02cc0070cb613bc07982d101260c0413b86890c62026402f80ab0306154c056805904c616e40ce8a9881573dbc1cb93f880bf026414380570126077c2f5865500be02aa04cc28700ae024c0ef8301038209dc31880990bd61954055890f0aca4f0c4eb863f293e201c3b382ec8157001c32d80f305a2024c18082770d12060c05580ad8c6229bc54d863f08b22002055c09314824e8c4f3409980ae001c04981df012a0a1c32d84ef0d6e03cc16881c10d120b8c318940501320d3c16d821d01562a8c52a8a6f0abe0e6c76140ab84c616e49d1816b13d102664a08935129a24f449985971295024e02b800702363d9c0798837107223f448393f5119645ec47c814111bd017e0498e7c80af001c08d863100be18ec168805704ee0bec19f832924a6164c3a8877305260db4055818c80af3d9c02b8189015a017a02bc65b204a015c02f80cb0566026418389bf05ba52fc2e38a888197017c405892f05a2015c003811b019626fc9a98275065e12040418a110bbe3fec3a6882916961d4c07f40cb860e017c168863b137e)))) (q (q (q (ReplayFast.packedGroup 6 0x8d200ec05502ae011418480f100ba039407f801d042a02444be40ff8612055c02a899881cb25ec26d899880bb015402e40918b7e268a044c2d9214d015617c804500aa02440ab830b01e20224584851f01ca2b7c20240e59ed244d407a80f900b209ec3488109048a09ac202820315c644548648181023a19c42a783db1991022602282f9012203c47b480f90ca642fc395832101110246022830b0bee1012044c0550616237c48681570616191c47888fd09b60074801405d861226a402ac65b02ae011418482f901fe13640a7804303c6266411a8849108e268c4b485f70b6a0cb44bd83c900aa263432694391596031c27c87c30f821f1c30487910eba1ea4390902b056e408c0d58367058a410c099844d01220fda02ac5f712d2268c021869101ca2474809834b25be015407c81090112517424f805c81cb1434139897b00860cb407284f30a2604a44c140e595fe12b406080e507320eb40b989a083c70114023830b15c62214202414f81e2011207fc04501e2078c11a804501ea03fc43980d681ff0be4184804503c617dc0ab8999008625a4196816712f6136c02380d109e603fc70382d90ee20d9c65c814e81a3404c87180d081ff25ec26d84f301fe5174289898d28722b2c06387c11b421b0492040ff81fe3cb20f1c04515be075e1858404832315f41c5854282af03f4022414f87d63882022c04505fe284a022c0050089040e1a891e080671b042cf80330c52459a019c103008e03c42ce82130d82133c3468035010218ac0ec80f909da009c030839106fe4b2428e8425086600ca081c6c1008e084c04081d9006a09b408480f909da009c030839108f619dc0814141801236543608d9882433d6c40e881b102a1d143a98f7103de48da08fc0c711c903a67838dfd160e0a2a070c11b1ef61f1206ec3370aee0aaa069c621142102d60a780dc811737946bf811f1d21011e089864f0426187c05a918d0236011c257864f0cae1874069808b05b60354a0686d48117046c54082171bee3b2c08f808a81a7055c16f8009150208d205ac11b008e12bc32780d30cae187435d80d508f60b7c1d88a81042e3b5a023c0b50226193c03580d30c72011c0cf80c7058e0cb456880e10f5e1824913404781a6044c27c864f00d6195431c862d213603844f489c502421534023856501d10486069864f00d6044c27c909b0c5a03844e2865513d2116431c8807100a1b8c3d089090922237c1cd81e3139902d632a80b501fa2a1205ac0b502420d040df41218226193c03580d30c7218b40a080c7058e0cb4090916d100a1d6415c81950682503c4cc41418682277a05ac64f00d6034c05a819f139a0c644f540b5816a06440a040b581a6044c063864f00d618e40df815b0a0602d41cd8ad902a6125410685f3069607543d590ff0bc20f1c0b2419182260cb4327806b058e034c06386390c5a199440287590f420ae456b81950c2a124ca068530828318e4069864f00d6044c09080fd1331048611f8f48822703c402140e99ede279a069c65701a623e4078861f01d21aec8c640e98c9e01ac32b89d7058e034c47c865500860cb41a4834b127a29bc16386cd01d2050453b9343061e2642069c0f10242193c32b811301a60af4540819081a7195c0b586550c9e195c0eb89db14f624fc1968253037a034a0ebc6570c5a075c49183310541075e31686570f4a24f2089c1d71126221c45481130d85048632786570c3e0d2c9ff831101e2041c16d8191200204841548d2f1696364a154c65720020484765832d13ad048632b86b913ae010c196812085434434185825321250a6e3ea874504c616542c683cd07a24e248278fce816b06542f180b4852313948f241ef8382170c18481ef05210a5e13a93d281a7034c30487a484330864004405780ae05b20c2ca870ab229ba0acd43d001d053611682cc80c7176c83c87d50a7617e49e48177088a094403141379536241c56a81c280cb046c03281370ca605341e0867a829b3884799848102b23cb209bc1371b8901966e28065029a3c5a032c13700c902ce0c280b281a7178c3259374800f001c0694041800e0102096c00702590a5600382e88373001c0dc4017800e005a0cdc00703350a4e00385748093001c0244285800e20f2133c0070e150986003847284bb001ca344255800e50b2124c0070551090e003847c8483001ca65423b800e534a11bc00714d108d6003942a8467001ca284231800e28fa117c007215908b60038912844b001c8584221800e428a10ec00720c5086600386d68427001c36e420d800e2a7a104c00710d1081e0038866840b001c4e14201800e27920fec00713b907ee003894683db001c49041d7800e22aa0e9c00710c1074600389fc8393001c52541c7800e26220e1c007155906fe0038a8a8377001c43741b7800e28120dac00712ed06c60038a0a8353001c548419f800e27ba0cec007134d06360038aa68313001c55a4187800e24b20c1c00713a105d600389f482db001c50b416b800e29ca0b2c0071471056e0038a5882a7001c4a84141800e29f208cc007149d0406003831e81c7001c4b640cb800e26e2057c007132d02b6003899c8143001c4d94099800e272204ac007119d024e0038900810f001c4854061800e174a02fc283004d016e33b922280b3001c36c4057800e) (ReplayFast.packedGroup 6 0x1a5a04ec0a3002a0b8c055811b038627ac04e9149206e032441082f701fe136c04b8a3482f327ac00a80a309fe05e48c08097104e1b8c07fc1c301fe2a6a0bcc015014613fc0e191811faa28d2091c6831eb61bcc40a411f8146070c84c88310245005608f804302f245ec4a6804301e2010c0bc80151426028c0e180c9017a29520bcc04302f201ac07882d682f3047c25e8179214906061898059029d05e608f8059077a210a08fc11f0085048e52280971579047e05181c314de032422c811f146a136c0918aaf09ee40a4372881f0301048e0e180a3023e28d426d8a6f08b2130c00a818520521b9440f81c30146136c0648180823f29bc0e18097153618cc0788a1313d6028c48b81c28147048c50980a314de27ac08f806b090e070a08fc11f024703f4543411f9426028c53781c3003a27ac08f864f150e1f440bc827d04fe048c04e81c309ca03ec8a490d7206e539454d41799346048c02189eb0c9a031c15f81c313d609e4091809d06fa0ada08fc9eb024611b4051835500b2010c08f8a6e824703cc543411580b20022051ca8713d603f405181150426519a08ac0a301e608aa051c0590386007400480a305c627b2051caaf03860b5c509806b15a6028c4d140c9838616ec2a08097153502ae00e81c280db13b4036409789da02aa046c11510e501ee3298ae308ae1332029c0471fe900963278589004a09bc0074025804a014c537802500a6193c2c4825b1279009681d80251546014c000864f221240ec012818d1546014c000864f0d9217c404b85a30b3201ec8dd80c9049a1f0a03dd03b004a193c36485f114a6025c2c4804300f60cc40468cd08193294c54288d109b204b433d83930782101a012c09700a6193c36485f10baa45942798589207603240e1815b00020e6c0128f110472159440487e11f8e1e6c3f981dd010e048c2fd85870842089c0d241238be2166410f82231cba33540ff812282bf159c106402580a6070c32786c90be216642c4903b259e0ebc1db80250322068410685670d690326327819702f2025c32786c90be2032452a800503c50326029864f02be13640d5903b22ca13cc0bc835b28ea046c32480970b120e6c40487e10f5a11e422b84971a8603240ca81a4835705e4029864f0d9217c40008a5507360f0c79341a5834a39720bcc64f0aca42720afc09700a6193c36485f10baa16942c4903b02be3c5c0d5817907363c8c96783af19ba009411381a11cc906ae79b83b71e460e6c52a85b503ad057e04b864f0d9217c42ea85a509da15040af81ab14aa075e0eb88231399078e38c898283af1f6c7e386e30fe6446434d86430bf6077452882f91306094410888f6835720243ed86e30303007434d415f80a6193c2b2815f000219ea0afc64f0d9217c402981790aca459433d84af02be2a1c28889f9008505e62b28a55000208e204bc0530c9e1b242f8916509e6162481d81790002252c49a839b030220243ed87e107b21e6c422893304720edc04b88d11e4613844a0409780a605e4000864f0b121b242cc85a302a640ec4a585f1126a060440487db0f9e1b8c8b284f307361f843cd8845126617542da8fc70fe617e422281ab1292136404b41aba23218cc9c892208303159411c41798c9e16244a64053a2ca145c021817922ca145c32786c90be21624029810910e505e68b285170d1a127a0b9caf70a363b9a0acc63302f20c1202ec05d010d055e109800e829f007400441338696420c8c540ff803a4262070c01d29ad02e62da869d1185026e02c9453001102061c9943b0b46166483e810d098211fa02ec09b11e1011602a8043008a243400e805d0102086418880b88103117c32984bd15c6488c4738f5911f9017648688d902fa237a02ac0450d1a010c02e87e904e6020400e890711ce16d4002832700a9020602188df065a195c22f801d01fe4b7c040834b21a2059c070411d80920d2c991810481ff0074021805d11be0cb434687e904da03fca1e82f51cf503fe32b845f0101017632b821300ba09247fa815880bb084c202801e805f23f4017805c81230424935405d81fa017400e88df06a220dc41c88cb0086239c0e28fb104ae1dac035874b0c9e5134a1e915311ed017600e804508ce142c32b90070092432c46f832111ce23c413c85c1052207c402ac40f11b1011602188f911be011420288d8808b450c3ad86e323ee241a017c0f311f900761848055003a25ec022830b02ae015402e801d005e23c200ec30b0122101400e409b89b623f2048c045003a01740ab802f85fe445419080f1000a2b7c44284d915c618e40178a8720062aba00ec5c1003a017402a8157008a0c2417c89a501ca18b484f88151e8226a44cc863b15563d94a1b937f131a260c48e809b0085017602e81e30469017602a830900ba02444bd801d008a011c11984f306122694316815700aa039484f8815201a3ddc4cc4091803a017410b80ff008a0c8400e830900ba2694316815700aa0394023811d0122183430a845902660f2484f881b102a1d743e6900d0cca132425784f312d2512c4c64133861201544bd4091803a0c244d2862d00aa024208ec30900ba055c4cc40ff803a0c2402e89a502ae015422b89990c5a02461f1897a80bb0114023888515c5015602285f703ae0174022401d80aa011400e805d8bee)) (q (ReplayFast.packedGroup 6 0x240dc873313e501562fb806f0ba245dc1098251001210bc0dc40538b6626942b8806d019213b403782f900aa43a429d838102ee102403a844504a20ddc3f987f10f9a1b8c029405585f216cc2b887cb20f2206c40680538d2e4cfc07140518b6626942b8806d019213b403785d1009e05dc7d5853b0f961fcc0288445221e10249cf8143077a09449d5894527922612028c9a50ae216cc0bb853b0f961fcc7d5805105120ddc2ea85dd04a2051480793ab123d013e2b8806f041e500441a825102b9012631b820c801f077c1318271001d011e02c803c807308b40a9808702da015c0cf81c5045216e406e818c806b06647b0402d87360ac409a4025937a259c43c89d4802718b4016401181e2010c0098025006a09b407a80cf0626059c00890e302a6053c00e86c103d500d61a5801380260c4c138802480670a0402f402581fa02040128691002a00d41a585f300a601240ea80c50e86004c1098761062600e48c581330502068c019851d076210dc2b08060807300d4089834b00260c4c0408025002a00e401982632002237c02e8055065a09846d04039810200d4024834b009e00d408980530426196c1a58013002a1d84040802525be400408380df011600e41968d771a321ef47474039938a277c26d819e806b02040468039026e010c00a800f000a020405d8035021e03da01ac047006a033a01cc01500220094046803909e6001404a40398626043401c408d8102010c04683130026004401282430102034400486c10072059c07440d1811a0c4c0098011004a090c04080ed01f213cc0b387c901a103e618980130102059c70f40ed80220094121808d06d20c4c0098081001e1b040218eb10072059c5838de5024a32c2046c011004a020400a81370486054c0218927119600741968e8500420c4448e40818236044a012c0f1008600941a58033004a17cc2fb940d0696004c02480fd01021a441eb9001102e17240878107002a01ec022826303f2022a03dc1bf033e05ac0a5819c804b03f40088153002a023401282130bee004404083e7003a02ac40e8815201a03e402a80431282249c49a80ed05360cb427e807b0042247207cc015015620548068011069a00cc076c941126a234449e402581da00941a685f704da04dc00740ed8bee09b4a1e815681030054040821300a617dc136940b02ad020607e808101da4b7c00a800109b20e52076c081011b17c440c80f10022010c00a800502a6249c465891d065a0082040c081011a044c08d80150d2217dc136940b21aa0bd43f48b610a3a059c07640818226046c019851d010102361a5804901e2013e28e80338066023407c804e811b0234029821301f321cc05dc10f00250236078808d23c202ec22a80330026004412f81370222055c012805b0486043c752408d81e200cc138808d0426055c0298136811b023400940bb89da011c05d86c910e6084a05dc4ed0026042c53140338626004e00880470226046c00981cf222a448c14180fd00661b243678109042613cc04a80bb0a3a434412780f9162a15ec0bf40bb817600440898013222a03f434880470066042436784f3012a448c14181d907b6131c0ce899912f644ec4cf40bb808e004408980fd00661b24109865b0d9e13cc00a80bb037e277c4318865003a02fc19682bf027e206c41091f90cea2f3c3ae877902c2058c7798eef22861d7c1b640bb802a00440898013222a03f434880470066042436486cf09e6025410991230506073c08d81d9023a067c19682bf01f205e49c6851d08aa097458a8ec5075602ea0bcc51307b6131c0b5814b9136083208ec01d0c6a02fc01b820b104227143bc832d057e198c1b68a2904a2478408e4095923a054c4a08933003a082a019c5f30be2054c4938941126a00740a7832d09fa1af477840218c6a4f72009c09527fe0a0c0ec801303b202549ff828300a6084c010817901fa4ffc1418053042601242f98015006617a440b83db1992052a0bcc027002a0d0c1c48b26812b09b4089811b002204dc04a8e7b065a249a04ac011002a007404a8307000a07b209bc015045a098c022410983b2448c14183d480230ab400a825b02264be400840f7846a1b040bc4011826e004436081410226046c10d80f701da0bc45838039046a09a207bc113023604dc109869110750046089811b002204247bd80f68213044c08d821b21c5004609b8015002203e407a81070212076423f8389004d05e608d816704d1052e1a190828283001400a4137843600541378298823f086c0bd4117803a045a082c01d1ff903fe072819c819318b414a40c586960412059c01d054902ae00e823c8147014ca0e409d85f60e9a00dc02b0035025e329828e809f011c1244015813a284c04b80ab02f2005408d81c30d2209ec1888a81054e00245e78177042627ac32d866d009e1fa441d803508c6076c07c8fa5004e02cc051811f02962af440e838120f21ce2051c3210156002400a80a30d82031427c8a6e818b050469a8f01018e031425a4097802a025c19689ea812f268c055809d038618d4064881b0ea603fc4108779102a403400a80a3142621b44f582bf04ea470414b8f6b06da05840b181af012e28d41e483470de1025e04b85f7026d03fe0e186350146136c51a8a13012e17dc4f591872381032605581c30192) (ReplayFast.packedGroup 6 0x24744a98ad3124d013e08d821b010a00a404684db0216013c0b8810f18bd013e0878cdc8053086c0378029100500de0028983003a02fc40a8f71005e4654194832313a500be079801d0022005c002802f006e260c4fd8635017e09dc40a8f71051a24d48bd8a47122e273201bc017149900be002801101e6007402b802f009e206c40a8821006e1d4c7b88779011a01bc2e88999140e18d413b828d1282072c04e89de809f47dc4cc40378022207440d87d50eba0c74a548251027226644a085f3069e45ec0e589df048e299c191804e805f176c008801d0d060404017803704c6266450386351eb604840ac81c124de20740bb8a830b8a15942a2808c80af176c00280110d060f3402b91f7015602cc07084db0c0a02344b9899f00da3dbc46c85651ebd015e1e685db000a004400e85b50d06207402b8101006e1f940398079017a07044654079925e06f447340738b6a0f342ed86830fca00448bd807311ce25cc4ff863508b2048c4df4073838223e446c84590c6a161446f4057903a01cc046806f00ad01ce0ef87d50f321e441e685db0b6a046c22394a909a6136c98a83f70aca0e040b8841f083a13cc1cc91d700f217cc1a78073240101e64a58289250a252202bc005001217444108779102a3dc440d8753002200742da807922f6015a03cc005001218d42e888210ef2206c3a980110b6a01e44ff80bd127a072c04e89d680f3205480683cd09ea49e202bc057124e02f44df4073a876084a034c4670d560f7407e850904aa026a02dd18d0642054493c40578c6a186449793b50139013e326939a80370624005c01b01e605b40cf800b02d6006c03a8043018e013c22a815b0a06015c80080950d82499c0b54057a00236da027c3410035010604a8db70d8236ea00dc1bf0016006c0b584f909ea010c00b815a8037002c0b5819f011a010409c801b042609e43268459011a0f240a98323009e031c15181310b7a1f1c3ad871e809f0c8c2f9864f011a010c00b834f27da097422a815b178e176c3128005010e072c039808105b20442020c19f02da096c1f880608037067c046801b02da0104021801702a60d3c191808a8083023400d8043002e097422a816d0bba0f242db8bed000a095412c401b879205b419c864d018e013c095806b10b20a8a005c01b08aa09740058099011a16dc020806900b6010c1a88057065a05b45e38a3d02a5016e005815302da096c04c819f00b6470c11d818c80d30f1c1e4811880b7016c00282d880b71a341a187e90a964f62020d4670426016c079850b1db203ec0218351011e3b14048804080af080405b81828037002c00b81028017001404c917b0036090428991e10642414c04b8043011a002c10e819d031a017ca09864b00d21da200dd17b0036142c05181e70425006e046800b22f6067c0ad81bb008602640df80b5000a09e419183c700ae0954a0982af0ed61da43b687510f321d7437281e9099a0f3c03c86070c1a11742418297056e0ad40b480c3003502de102833d030d02d627e81be8133067c15f8060811b059404c808d1475000e32082c70c5a007413c83231a76000c243948b0eb61dd440382b506de4cfc0d681631645026600a801113ee026402f827900860c9c2da801d016a43ea04cc0f3013202ec07088151ee200444fb8005016e4b9449940bb802227dc31a8005016f246c07287808133026405ac6350b0102668bd8a2904ce00444fb8a2d122e271204ac339018e367a046c0150596025402180f10119025604680fd012a52b441386e3000a05948fb897a812b13fc516408d938a27dc0b2814115a625ea045c45504ba3c52040c1470292092a03ac075283e01d427380eb002901d61a0801500ea0014a2e407581e6005412e85b500221e1c143830300ea004c40a8f712782017a03ac01509ca0d0c1ad404d82ea08040fe804d013101a63ae924315fd004e009869680cf0c9c8804061800a067202bc0570339017e02180150022067c0a089bf12d20c9c2da805d8c6a440202bc99900ce260a02ac445225e5172029c63512d101460af818c809f13e422c863f04f204ac06383390b7a1d6c3d3855a808304bc0938c92804f0504011c015062600440278041002206242fb81650bee013c07e806b0c76176400886db0b6e06fc1e4805106423f4441487cd293e18ec07a8313039e1a442b285710ad608340c685cb250a484c1c8919d004e088412e8069004609449314051837e18ec318801101e2010c117819f05820d1406d89b51e3244740b585650ad614848c2812c809f06741898213029d002603784ed009e014c02b8009070210241e08059077e19ea004c05700aa094400482f90bee01442d9805d0aca07840da80cb065210bc01887f30c061f2c29c405d809e130402982d90d01015e02783430bee01b427688732342115c0ce89730ac625a42c2898c80ab014c276806f00aa01d40f2838d0b5602dc0e6405589da00240bb82f9009e014402a834308fe0e04268819c80ab013c029806f09da01541de83c10811015602c90a080a7013c26084ed240500262fb804f00a601640c7800880a7014c27683430c9e1a342fb806f0ba202d41ad8825027604f4a1d405389da44da028c06d133d013e036899f00da269406484ed0bee15c42d98053009e01440bb853b0f961fcc02a89a50426))) (q (q (ReplayFast.packedGroup 6 0x1405682010d9606c40138275001a20a43ae833500b22baa008c00f00c200040218003001a20a43ae800b066a1aac348802700b2067c13a8aeb21e20632007c0050006000402182551eb205b2006d381033d002e005800d010d002e0058002801b0004001804500171aac02c800e800700140008043001a017c1968011001616d402e8001002e16d402f80431092211c00189a5003603fc17b89988037010c1a08075045611544c180d5131a140c0638040802f017c0218009008a4044374859b0ac5002e00680110016006c000805f00860cb40ce82bf05f64d1ca0987691ee21d4c3b9815306da098c04385d100de072c036804901390046006800b02da000402f8011011a25cc00e8043065a18d48fb8619057e008440d8821125e01143a9877903964f92008c00100be04e430c8972801b06240058001008616d44d48a190c6a019a005c0010022002c00e8059022a003c1898044801700440c440018002005c00f8189002e016400f800d029a002c0028023034e17dc0a9820d02da09542d985e68047003402b801700b2007c0a68005011a16dc0ce815304b6067c01782d90c8e008c86485ad0aad003600f801700b200a4078816d000a007c01280f10036095421a819e8017005c07980050016003402c802981e200f2006c58d0b2a007c012808d07920034056402583be021400b811b00b200a2006c0f1002e007c54681b105f6497c100400b8b1a161c2ca801701e6001400f800b011a0f241e5828503f602b45468333001a024c01281b105f609dc99d87dd0d5e0a7c05880e703ee12aa012c0ef002e03cc00f81fb050a4324100861f00661b1401f81a8801b007c9b082008017005c00f800d09da0e4c0c54001803e00140008189033e03c40b682550869000601880250056007c0a98001003e004400584ed26260e4c23b4031803e004400580250056084c0798225000a00c42f9834f02da067c0ce816b037e0c8c15f864d08b200dc889809f041a064c053403784aa05ac0ad821309da1adc0c6839b1dd63b0c080867500da01447874031804a007c0a9402b803e45ec0a94025800a007c12d8025002200bc0ce4025804a00ac10d8005003e01640068031000a0222018c02302d900ae01280f304b6086c002801f00b2003401593f526760af4853806a80570c9406581c7015a00aca594025806e009412d8005003e00e4078821b03360744018820480730a4c10d82e303360bec1f8855502e900de0128005003e004412d821b005e066a018c3f101a606da017c16d07e2067a012c0250436007c0178011001619542f5803904b6001400f800907e205b2017c0250656086c002802f0426085c16d811f1d96008c1a9402f804a0cac12d821b000a007c3288059001a15cc16c867d0aca00bc15f80f302e500be06580af001219141188030804b086c002801f03fa060c071802502ea3f9441588270faa1d9ca5492e5011a08142fb800c804b007c00280110bd608140128193013d00ae19281c51056209c3ea876729520f840384025838a0c9403f87490ece0f840ce401f800a007402394d7006e20547a0802b270203c400f829d137d007e00f8065011a13b400e804729ae20742da8037102a3d04015938100da279c03185650ae203cc01780f10096220c01289e30cb202940278afe80cb03cc01b804700560074a6b88151e824e047f889de809f033416c8b5680970074a6b88151e824e040258a11053a2782025c01d29ae20547a085b5205a041427d81f48057007c025804f02360074017804729ae206c3a988210ef200dc2ed85b5103a1f542fd811708960c7404680f100de174422284ed088227c414b82bf2382027401583730366214c43d404f8096011c00f80f3005e2a3400e94d710421de440d875304b6013c26d808d01e201bc2e889531432072c04e89f0809f096c00f804f011a03c427680f3005e2a3401b801d008e535c40a900d11a2016453a8a19097602940aa80c100c9013e079802f151a00dc00e804729ae205480688d1079a077c40e87d50f321e442ed85b50236111c05c84d307ee0e042b28171250a10741cc895314ea2a848db85671551012e01789a8803f03c4017801e808f00bc078804b008d007e02c801e809700dc025802f000a18d4027807180120232027cff11351012e31a8633006e00bc079811b151a0014027897112ce4e0441587d500e2235ca49804a80e300bc0c0404f8c6618d4002899b0b06182430185db003a16d429b842906521d9492988d71fa616543c787ef0012172c415808d0f32111c0b78171083e10742798501073212b44c54037805e03cc00e8037151a176402c8115009e180c31a8005001e235c189800912e203fc3eb404f80f200bc00e811500b203cc01b8a8d0b6a535c40e88150e963d049c0804f00ae01c47e981f3020a0c4c322807301023fe40c9892500fe220a040d3530a6e24ea027c0f3005e00dc5468079009e00bc0798037151a03c41d0404f803a535c40a8f4127023f4c322804f0106275203cc0f3005e00dc546801d00f2535c40a8f412702272a03cc635000a2602039c9430a66284202bc0f10e65013e00e85b5268204144f04037800a03c4017801d006e28644b980bf102a3d049c089be806f00bc00e811500b216d41718037000a003c00f804f284a015c299917e80af) (ReplayFast.packedGroup 4 0x1c00185b50002010c3dc88270dc6007400980ab09b221cc00180010086001c00686ab06aa05f4005900108aa01544b980951319003600380010086000c3dc88270dc602ac26c801d066a1aac1aa817d00163d8402c8115062e40048af898c800f000c003800502da0674365819e800f03f4000804300060034414875d10561f543cc800500160cd42ec86ab0022001c00b8481001e08040568209040e04643238a3723261b2c06181b10bee02340948077063a134c422826501b1003e00b80030d560004008800b001e009c29081e6802f00040218003001a209c3b388290eba001400b80190036007c07180a90369007e8a194130409006e0579413036d006600080030d560044291800500860034414875d002e001c41587d50f32002c19a85d901ea17dc06b808d0076006c05781fd03a6072451b82bf04ea191c0948077063a134c42282b704ca006406186e080370cd401383c9001a20a43d4875d10561f7c2ec864508b2016c139807b0ae6067c8a1918f038e00b405040118002010c001800d104e1d9c002800b0d56004400d80e3282608142fb804c80370014008819d0002010c001800d10521d748a1816a802f010c19a8201046e01f4056401180060034414875d000a004410080ad146e064c7fc81a900061aac00580010086)) (q (ReplayFast.packedGroup 2 0x1a44fd400f800a0034003801d0002010c001833500a607ca004c005001a001c00e800b0002010c0018335001e00240f984ff13bd002631a8008801f003400180070002010c046869513bd0036003800b0002010c001817d0f72209c37180ab001a001400480fe801b001400080430006001c0be800b0012) (q (ReplayFast.packedGroup 1 0x2c35581808003002400680070002010c0018335000a003c2838505002225a44e689d70c6a2c3401a40118012003c001800100861414283800513fe) (ReplayFast.packedGroup 0 0x5400180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28589 : (runProg 6 (evenMask 217) (s28589,get4 s28589 0) p28589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5555 u120 120),Z1114,Z1114⟩,⟨Z1966,Z6725,Z1966,Z1966⟩,⟨(R Z2885 u64 64),Z7451,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4914 u48 48) u112 112),Z304,Z304⟩,⟨(R u121 Z1279 121),Z5816,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6905,Z2189,Z2189⟩,⟨(R Z3102 u122 122),Z7646,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u77 Z639 77),Z5170,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1505,(R Z6118 u74 74),Z1505,Z1505⟩,⟨Z2418,(R Z7077 u74 74),Z2418,Z2418⟩,⟨Z3384,Z7760,Z3384,Z3384⟩⟩,⟨⟨Z895,Z5365,Z895,Z895⟩,⟨Z1712,Z6453,Z1712,Z1712⟩,⟨(R u53 Z2721 53),Z7235,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z5585,Z1135,Z1135⟩,⟨Z2003,Z6758,Z2003,Z2003⟩,⟨(R u121 Z2940 121),(R Z7485 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5005 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1336 u122 122),(R (R Z5842 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2235,Z6954,Z2235,Z2235⟩,⟨(R Z3205 u122 122),(R Z7672 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z712,Z5206,Z712,Z712⟩,⟨Z1553,Z6193,Z1553,Z1553⟩,⟨(R Z2451 u112 112),(R Z7113 u74 74),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3467,(R Z7822 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5398 u48 48) u112 112),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1789 u36 36),Z6510,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u117 Z2742 117),Z7261,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4175 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1172,(R Z5698 u120 120),Z1172,Z1172⟩,⟨Z2028,Z6825,Z2028,Z2028⟩,⟨(R u57 Z3003 57),Z7544,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,Z5046,Z493,Z493⟩,⟨Z1398,Z5862,Z1398,Z1398⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6990,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3247,(R Z7696 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z737,(R (R Z5285 u48 48) u112 112),Z737,Z737⟩,⟨Z1569,Z6318,Z1569,Z1569⟩,⟨Z2599,(R Z7156 u74 74),Z2599,Z2599⟩,Z3527⟩,⟨⟨(R u53 Z1032 53),(R (R Z5427 u91 91) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z6566 u64 64),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2761 53),Z7287,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3737⟩⟩,⟨⟨⟨Z228,Z4613,Z228,Z228⟩,⟨(R u32 Z1196 32),(R Z5743 u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6883 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3073 u64 64),Z7625,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5098 u91 91) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6006,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2379 106),(R Z7036 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3323,(R Z7726 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z764 32),(R Z5309 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1612 32),Z6378,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,Z7198,Z2663,Z2663⟩,Z3579⟩,⟨⟨Z1079,(R Z5483 u91 91),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z6634,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z7426,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1118,(R Z5562 u120 120),Z1118,Z1118⟩,⟨Z1972,(R Z6735 u74 74),Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R Z7460 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),(R (R Z4930 u48 48) u112 112),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨Z1299,(R (R Z5820 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2194,Z6913,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7650,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R Z5175 u48 48) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u32 Z1513 32),(R Z6138 u74 74),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2438,(R (R Z7081 u64 64) u74 74),Z2438,Z2438⟩,⟨Z3413,(R Z7765 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5371,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u106 (R u100 Z1740 100) 106),Z6469,(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u53 Z2725 53),Z7242,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3883,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,(R (R Z5673 u48 48) u112 112),Z1151,Z1151⟩,⟨Z2011,Z6787,Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z7495,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),Z5026,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5846 u48 48) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2239,Z6972,Z2239,Z2239⟩,⟨(R Z3209 u122 122),(R Z7677 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z722,(R Z5217 u91 91),Z722,Z722⟩,⟨(R u32 Z1557 32),Z6210,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7117 u64 64) u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,Z7837,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5402 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z6528,Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z7266,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4287 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,Z5722,Z1178,Z1178⟩,⟨Z2034,Z6837,Z2034,Z2034⟩,⟨(R u57 Z3013 57),Z7562,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z514,Z5065,Z514,Z514⟩,⟨Z1403,(R Z5869 u120 120),Z1403,Z1403⟩,⟨(R Z2319 u13 13),Z6998,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3259,Z7703,Z3259,Z3259⟩⟩,⟨⟨Z741,(R (R Z5292 u48 48) u112 112),Z741,Z741⟩,⟨Z1593,Z6330,Z1593,Z1593⟩,⟨(R Z2611 u122 122),(R Z7161 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3538⟩,⟨⟨(R u53 Z1043 53),(R Z5452 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z6578,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7291 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u78 Z262 78),Z4643,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1205,Z5794,Z1205,Z1205⟩,⟨(R u121 Z2123 121),(R Z6888 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3083,(R Z7632 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z564 4),(R Z5111 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u13 13),(R Z6030 u74 74),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u78 Z2384 78),(R Z7044 u74 74),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3341,(R Z7732 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1620 32),Z6402,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2668,Z7211,Z2668,Z2668⟩,Z3593⟩,⟨⟨Z1090,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1090,Z1090⟩,⟨Z1928,Z6666,Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z7432,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1124,(R (R Z5567 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1977,(R Z6741 u74 74),Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7468,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4954 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,Z5830,Z1310,Z1310⟩,⟨Z2210,Z6934,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7656,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z5184,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1532 78),(R Z6158 u74 74),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2443,(R Z7095 u74 74),Z2443,Z2443⟩,⟨Z3420,(R Z7781 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5385,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R u106 Z1746 106),(R Z6489 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2731 53),Z7246,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4125,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R (R Z5687 u48 48) u112 112),Z1158,Z1158⟩,⟨Z2018,Z6801,Z2018,Z2018⟩,⟨(R u57 Z2950 57),Z7510,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5036 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z5850 u48 48) u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6978,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨(R Z3234 u64 64),Z7682,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z728 u13 13),(R Z5231 u120 120),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R u32 Z1561 32),Z6226,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7128 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R Z7842 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z984 4),Z5407,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6538,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2753,(R Z7277 u64 64),Z2753,Z2753⟩,Z3725⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4407 u120 120),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1182,(R (R Z5732 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z6847 u64 64),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z3027 121),Z7573,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5072,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u32 Z1407 32),(R Z5958 u74 74),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u77 Z2330 77),(R Z7008 u64 64),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3291,Z7712,Z3291,Z3291⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z5296 u48 48) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6346 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,(R Z7168 u74 74),Z2639,Z2639⟩,Z3563⟩,⟨⟨(R u117 Z1059 117),(R Z5462 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z6602,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2789 117),Z7405,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),(R (R Z4669 u48 48) u112 112),(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R Z5799 u48 48) u112 112),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z6892 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3088,Z7637,Z3088,Z3088⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z5131 u48 48) u112 112),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u77 Z1476 77),Z6070,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u78 Z2394 78),(R Z7050 u74 74),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z5332,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6414,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2677,Z7224,Z2677,Z2677⟩,Z3613⟩,⟨⟨Z1100,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1100,Z1100⟩,⟨Z1942,(R Z6672 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2846 117),Z7438,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R (R Z5571 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1995,(R (R Z6747 u64 64) u74 74),Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R Z7478 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4975 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R (R Z5838 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2222,Z6942,Z2222,Z2222⟩,⟨(R Z3181 u64 64),Z7661,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z5193 u91 91),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1544,(R (R Z6168 u64 64) u74 74),Z1544,Z1544⟩,⟨Z2447,(R Z7109 u74 74),Z2447,Z2447⟩,⟨Z3428,(R Z7795 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z940,(R (R Z5390 u48 48) u112 112),Z940,Z940⟩,⟨Z1765,Z6494,Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z7254,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4163 u48 48) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1164,(R (R Z5691 u48 48) u112 112),Z1164,Z1164⟩,⟨Z2024,Z6819,Z2024,Z2024⟩,⟨Z2999,Z7520,Z2999,Z2999⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5040 u48 48) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1366,Z5855,Z1366,Z1366⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z6983,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3243,Z7688,Z3243,Z3243⟩⟩,⟨⟨(R u77 Z733 77),(R Z5264 u120 120),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1565,Z6306,Z1565,Z1565⟩,⟨Z2581,(R (R Z7136 u64 64) u74 74),Z2581,Z2581⟩,⟨Z3500,(R Z7852 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z990 4),Z5417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6549,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u53 Z2757 53),Z7281,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4499 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2095 57),(R Z6873 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),(R Z7587 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5081 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),Z5986,(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2348,(R Z7026 u64 64),Z2348,Z2348⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7720,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z749,Z5300,Z749,Z749⟩,⟨(R u32 Z1607 32),Z6358,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2659,Z7191,Z2659,Z2659⟩,Z3572⟩,⟨⟨(R u117 Z1067 117),(R Z5476 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6618,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z7421,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3784⟩⟩,⟨⟨⟨Z296,(R Z4719 u120 120),Z296,Z296⟩,⟨(R u57 Z1248 57),Z5804,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6898 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨Z3098,(R Z7642 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R Z5158 u48 48) u112 112),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨Z1500,(R Z6100 u64 64),Z1500,Z1500⟩,⟨Z2414,(R Z7071 u74 74),Z2414,Z2414⟩,⟨Z3375,Z7752,Z3375,Z3375⟩⟩,⟨⟨Z882,Z5339,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6430,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z7230,Z2694,Z2694⟩,Z3619⟩,⟨⟨Z1104,(R Z5528 u120 120),Z1104,Z1104⟩,⟨Z1954,(R Z6710 u64 64),Z1954,Z1954⟩,⟨(R Z2880 u64 64),Z7444,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1115,Z5556,Z1115,Z1115⟩,⟨Z1968,(R Z6731 u74 74),Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R Z7452 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z322,Z4919,Z322,Z322⟩,⟨(R u121 Z1280 121),(R (R Z5817 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,Z6906,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7647,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u77 Z651 77),Z5171,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1507,(R Z6126 u74 74),Z1507,Z1507⟩,⟨Z2419,(R Z7078 u74 74),Z2419,Z2419⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩,⟨⟨Z897,(R (R Z5366 u48 48) u112 112),Z897,Z897⟩,⟨(R (R Z1734 u36 36) u42 42),Z6454,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u53 Z2722 53),(R Z7237 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5586,Z1137,Z1137⟩,⟨Z2007,Z6761,Z2007,Z2007⟩,⟨(R u121 Z2941 121),Z7486,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z353 4),Z5009,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z5843 u48 48) u112 112) u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2236,Z6957,Z2236,Z2236⟩,⟨(R Z3206 u122 122),Z7673,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z713,(R Z5213 u91 91),Z713,Z713⟩,⟨(R u32 Z1554 32),Z6194,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2453,(R Z7114 u74 74),Z2453,Z2453⟩,⟨Z3469,(R Z7829 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z5399 u48 48) u112 112) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1790 u36 36),Z6514,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2744 117),Z7262,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4179,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1174,Z5699,Z1174,Z1174⟩,⟨Z2029,Z6827,Z2029,Z2029⟩,⟨(R u57 Z3010 57),(R Z7545 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z499,Z5048,Z499,Z499⟩,⟨(R u32 Z1399 32),(R Z5864 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,(R Z6991 u64 64),Z2295,Z2295⟩,⟨Z3256,Z7698,Z3256,Z3256⟩⟩,⟨⟨Z738,Z5287,Z738,Z738⟩,⟨Z1570,Z6322,Z1570,Z1570⟩,⟨(R Z2607 u122 122),(R (R Z7157 u64 64) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3530⟩,⟨⟨(R u53 Z1033 53),(R Z5429 u91 91),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u100 (R u68 Z1864 68) 100),(R Z6568 u64 64),(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2762 53),Z7288,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3738⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4621 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),Z5745,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6884 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3074 u64 64),Z7628,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5100 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6010,Z1447,Z1447⟩,⟨(R u106 Z2380 106),(R Z7038 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3331,(R Z7729 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z766 32),Z5312,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1614 32),Z6382,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z7199,Z2665,Z2665⟩,Z3581⟩,⟨⟨Z1084,(R Z5485 u91 91),Z1084,Z1084⟩,⟨(R u117 Z1917 117),Z6646,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),Z7428,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1119,Z5564,Z1119,Z1119⟩,⟨Z1974,(R Z6736 u74 74),Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z7462,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z330 u67 67) u72 72),Z4938,(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨Z1300,(R (R Z5821 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2196,Z6914,Z2196,Z2196⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R (R Z5176 u48 48) u112 112),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u32 Z1515 32),(R Z6142 u74 74),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2439,(R Z7083 u74 74),Z2439,Z2439⟩,⟨Z3415,(R Z7767 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5382,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u100 Z1741 100),Z6470,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u53 Z2726 53),Z7243,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3884,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R Z5676 u120 120),Z1153,Z1153⟩,⟨Z2012,Z6791,Z2012,Z2012⟩,⟨(R (R u121 Z2945 121) u122 122),Z7496,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u1 Z396 1),Z5027,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1343,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1343,Z1343⟩,⟨Z2240,Z6973,Z2240,Z2240⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩,⟨⟨Z723,(R (R Z5218 u91 91) u120 120),Z723,Z723⟩,⟨(R u32 Z1558 32),Z6214,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7122 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3475,Z7838,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z978 4),Z5403,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6533,Z1805,Z1805⟩,⟨(R u117 Z2750 117),Z7269,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4355 u91 91) u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1179,Z5723,Z1179,Z1179⟩,⟨Z2040,(R Z6838 u64 64),Z2040,Z2040⟩,⟨(R u57 Z3014 57),Z7567,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z515,(R (R Z5066 u48 48) u112 112),Z515,Z515⟩,⟨Z1404,(R Z5871 u120 120),Z1404,Z1404⟩,⟨(R Z2320 u13 13),Z6999,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3260,(R Z7704 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z5293 u48 48) u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1594,Z6334,Z1594,Z1594⟩,⟨Z2623,(R (R Z7162 u64 64) u74 74),Z2623,Z2623⟩,Z3540⟩,⟨⟨(R u117 Z1053 117),(R Z5456 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1881 53),Z6594,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2786 117),(R Z7292 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z4649 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5796 u48 48) u112 112),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6889 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3084,Z7633,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z566 4),Z5113,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u13 13),Z6042,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u106 Z2391 106),(R Z7047 u74 74),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3351,Z7734,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5323 u91 91) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1623 32),Z6406,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,Z7212,Z2671,Z2671⟩,Z3594⟩,⟨⟨Z1093,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1093,Z1093⟩,⟨Z1935,Z6668,Z1935,Z1935⟩,⟨(R u117 Z2843 117),(R Z7433 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1125,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1125,Z1125⟩,⟨Z1982,(R Z6742 u74 74),Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z7474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4957 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1311,(R Z5833 u120 120),Z1311,Z1311⟩,⟨Z2212,Z6935,Z2212,Z2212⟩,⟨Z3158,Z7657,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z693 78),(R Z5188 u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1534 78),(R Z6160 u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2444,(R (R Z7106 u64 64) u74 74),Z2444,Z2444⟩,⟨Z3422,Z7783,Z3422,Z3422⟩⟩,⟨⟨Z917,(R Z5386 u120 120),Z917,Z917⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z6490 u64 64),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u53 Z2732 53),(R Z7247 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4127,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,(R (R Z5688 u48 48) u112 112),Z1160,Z1160⟩,⟨Z2021,Z6804,Z2021,Z2021⟩,⟨(R u57 Z2951 57),(R Z7511 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5037 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R (R Z5851 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6979,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨(R Z3235 u64 64),(R Z7684 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z730,(R (R Z5251 u48 48) u112 112),Z730,Z730⟩,⟨(R u32 Z1562 32),Z6294,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7131 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,(R Z7845 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z986 4),Z5410,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6541,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u53 Z2754 53),Z7278,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4419,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1184 32),(R (R Z5733 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6862 u64 64),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u121 Z3028 121),Z7576,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z5074,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R u32 Z1412 32),Z5970,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u77 Z2334 77),Z7017,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7713,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z5297 u48 48) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6348 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2648,(R (R Z7171 u64 64) u74 74),Z2648,Z2648⟩,Z3566⟩,⟨⟨(R u117 Z1062 117),(R Z5463 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6606,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2805 u120 120),Z7409,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3776⟩⟩,⟨⟨⟨Z281,(R (R Z4671 u48 48) u112 112),Z281,Z281⟩,⟨Z1235,(R (R Z5800 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u106 Z2167 106),(R Z6894 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3095,Z7638,Z3095,Z3095⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z5134 u120 120),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u77 Z1479 77),Z6074,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2401,(R Z7051 u74 74),Z2401,Z2401⟩,⟨Z3357,Z7739,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5333 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6418,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2679,Z7227,Z2679,Z2679⟩,Z3614⟩,⟨⟨Z1101,(R (R Z5499 u91 91) u120 120),Z1101,Z1101⟩,⟨Z1945,Z6680,Z1945,Z1945⟩,⟨(R u117 Z2847 117),Z7441,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z5576,Z1129,Z1129⟩,⟨Z1998,Z6750,Z1998,Z1998⟩,⟨(R u121 Z2936 121),Z7481,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4977,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1316,Z1316⟩,⟨Z2224,Z6944,Z2224,Z2224⟩,⟨(R Z3182 u64 64),Z7663,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z705,Z5196,Z705,Z705⟩,⟨(R u78 Z1545 78),Z6174,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2448 u112 112),(R Z7110 u74 74),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3430,(R Z7796 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z942,Z5391,Z942,Z942⟩,⟨Z1782,Z6502,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7255,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4165,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1165,(R (R Z5692 u48 48) u112 112),Z1165,Z1165⟩,⟨Z2025,Z6821,Z2025,Z2025⟩,⟨(R u57 Z3000 57),Z7522,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5041 u48 48) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1367,(R Z5858 u120 120),Z1367,Z1367⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6985,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3244,Z7691,Z3244,Z3244⟩⟩,⟨⟨(R u77 Z734 77),Z5277,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1566,Z6309,Z1566,Z1566⟩,⟨Z2582,(R (R Z7144 u64 64) u74 74),Z2582,Z2582⟩,Z3501⟩,⟨⟨Z1023,(R Z5419 u91 91),Z1023,Z1023⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6557,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u53 Z2758 53),(R Z7282 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4525 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R (R Z5737 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2100 57),Z6876,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3052,(R Z7596 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),Z5086,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5989,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2356,Z7031,Z2356,Z2356⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7721,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z750,(R Z5303 u120 120),Z750,Z750⟩,⟨(R u32 Z1608 32),Z6361,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2660,Z7192,Z2660,Z2660⟩,Z3574⟩,⟨⟨(R u117 Z1069 117),(R Z5478 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6622,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z7423,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3786⟩⟩,⟨⟨⟨Z301,Z4904,Z301,Z301⟩,⟨(R u121 Z1268 121),Z5808,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z6900 u64 64) u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R Z3099 u122 122),Z7643,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z5163,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u32 Z1501 32),(R Z6102 u74 74),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2415,(R Z7072 u74 74),Z2415,Z2415⟩,⟨Z3376,(R Z7753 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z885,(R (R Z5356 u48 48) u112 112),Z885,Z885⟩,⟨(R u65 Z1698 65),Z6442,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2700 100),Z7232,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3620⟩,⟨⟨Z1105,(R (R Z5535 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1957,(R Z6712 u64 64),Z1957,Z1957⟩,⟨(R Z2881 u64 64),Z7447,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1116,Z5557,Z1116,Z1116⟩,⟨Z1969,(R Z6733 u74 74),Z1969,Z1969⟩,⟨(R u57 Z2916 57),Z7455,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z327,Z4920,Z327,Z327⟩,⟨(R Z1282 u91 91),(R (R Z5818 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2191,Z6907,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7648,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R Z5172 u48 48) u112 112),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1509,(R Z6129 u74 74),Z1509,Z1509⟩,⟨Z2420,(R Z7079 u74 74),Z2420,Z2420⟩,⟨Z3386,(R Z7762 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z899,Z5368,Z899,Z899⟩,⟨(R (R Z1736 u36 36) u42 42),Z6456,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u53 Z2723 53),Z7239,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1143,(R (R Z5656 u48 48) u112 112),Z1143,Z1143⟩,⟨Z2008,Z6762,Z2008,Z2008⟩,⟨(R u121 Z2942 121),(R Z7487 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,Z5010,Z387,Z387⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5844 u48 48) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2237,Z6959,Z2237,Z2237⟩,⟨(R Z3207 u122 122),Z7674,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z714,(R Z5214 u91 91),Z714,Z714⟩,⟨(R u32 Z1555 32),Z6202,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7115 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,(R Z7831 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5400 u48 48) u112 112),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u100 Z1799 100),Z6522,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u117 Z2745 117),Z7263,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3716⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z4187,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1176,(R Z5704 u120 120),Z1176,Z1176⟩,⟨Z2030,(R Z6828 u64 64),Z2030,Z2030⟩,⟨(R u57 Z3011 57),Z7546,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z505,(R Z5053 u120 120),Z505,Z505⟩,⟨(R u32 Z1400 32),Z5866,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2316,Z6992,Z2316,Z2316⟩,⟨Z3257,Z7699,Z3257,Z3257⟩⟩,⟨⟨Z739,(R Z5288 u120 120),Z739,Z739⟩,⟨Z1572,Z6326,Z1572,Z1572⟩,⟨(R Z2608 u122 122),(R Z7158 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3531⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z7289 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4623 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1200 32),Z5752,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6886 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3075 u64 64),(R Z7629 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5103,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1449,Z6022,Z1449,Z1449⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7041 u74 74),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3337,Z7730,Z3337,Z3337⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5318 u91 91),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u32 Z1617 32),Z6394,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2666,Z7200,Z2666,Z2666⟩,Z3589⟩,⟨⟨Z1087,(R Z5486 u91 91),Z1087,Z1087⟩,⟨Z1919,Z6654,Z1919,Z1919⟩,⟨(R u53 Z2820 53),Z7430,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1121,Z5565,Z1121,Z1121⟩,⟨Z1975,(R Z6737 u74 74),Z1975,Z1975⟩,⟨(R u57 Z2921 57),Z7466,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z332 u67 67) u72 72),(R (R Z4945 u48 48) u112 112),(R (R Z332 u67 67) u72 72),(R (R Z332 u67 67) u72 72)⟩,⟨Z1302,(R (R Z5822 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2198,(R Z6916 u64 64),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7654,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R (R Z5177 u48 48) u112 112),(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1518,(R Z6146 u74 74),Z1518,Z1518⟩,⟨Z2440,(R Z7089 u74 74),Z2440,Z2440⟩,⟨Z3417,(R Z7768 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5383 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u106 Z1743 106),Z6471,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2728 53),Z7244,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3885,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,(R (R Z5680 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2013,(R Z6792 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2947 57),(R Z7500 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5029 u48 48) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1346,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1346,Z1346⟩,⟨Z2241,Z6976,Z2241,Z2241⟩,⟨(R Z3232 u64 64),Z7680,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R Z5220 u91 91),Z724,Z724⟩,⟨(R u32 Z1559 32),Z6222,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7126 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,(R Z7839 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z980 4),(R Z5404 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z6534,Z1808,Z1808⟩,⟨(R u117 Z2751 117),Z7272,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4393 u48 48) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1180,(R (R Z5725 u48 48) u112 112),Z1180,Z1180⟩,⟨Z2046,Z6839,Z2046,Z2046⟩,⟨(R u57 Z3015 57),Z7568,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,(R Z5069 u120 120),Z532,Z532⟩,⟨(R u32 Z1405 32),Z5895,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2321 u13 13),(R Z7000 u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3261,Z7710,Z3261,Z3261⟩⟩,⟨⟨(R u77 Z743 77),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1595,Z6342,Z1595,Z1595⟩,⟨Z2634,(R Z7165 u74 74),Z2634,Z2634⟩,Z3543⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z6596,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z7398,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3756⟩⟩,⟨⟨⟨Z264,(R (R (R Z4659 u48 48) u112 112) u120 120),Z264,Z264⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R Z5797 u48 48) u112 112),(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6890 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3085,Z7634,Z3085,Z3085⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z5114,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R Z1472 u13 13),Z6050,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7048 u74 74),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3352,Z7735,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z5325 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6409,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2673,Z7213,Z2673,Z2673⟩,Z3595⟩,⟨⟨Z1097,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1097,Z1097⟩,⟨Z1937,(R Z6669 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z7434,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,(R (R Z5569 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1984,(R Z6743 u74 74),Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7475,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,(R Z5834 u120 120),Z1312,Z1312⟩,⟨Z2214,Z6936,Z2214,Z2214⟩,⟨(R Z3179 u64 64),Z7658,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R Z5189 u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1536 78),(R Z6162 u74 74),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2445,(R Z7107 u74 74),Z2445,Z2445⟩,⟨Z3424,(R Z7786 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z935,Z5387,Z935,Z935⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6491 u64 64),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u53 Z2735 53),Z7248,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4133,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1161,Z1161⟩,⟨Z2022,Z6806,Z2022,Z2022⟩,⟨(R u57 Z2953 57),Z7512,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1363,(R (R Z5852 u48 48) u112 112),Z1363,Z1363⟩,⟨(R (R Z2266 u36 36) u42 42),Z6980,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3237,(R Z7686 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z5261 u48 48) u112 112),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨(R u32 Z1563 32),Z6298,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,(R Z7134 u74 74),Z2560,Z2560⟩,⟨Z3495,(R Z7847 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z987 4),Z5411,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z6545,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2755 53),Z7279,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4485 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1186,Z1186⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6864,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u121 Z3036 121),(R Z7577 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z5076,(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u32 Z1413 32),Z5978,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u77 Z2336 77),(R Z7021 u64 64),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7715,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u77 Z747 77),Z5298,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6350,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2649,(R (R Z7172 u64 64) u74 74),Z2649,Z2649⟩,Z3568⟩,⟨⟨(R u117 Z1064 117),(R Z5473 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6610,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z7411,Z2806,Z2806⟩,Z3778⟩⟩,⟨⟨⟨Z289,(R Z4679 u120 120),Z289,Z289⟩,⟨(R u57 Z1239 57),(R (R Z5801 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2173 106),(R Z6895 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3096,Z7640,Z3096,Z3096⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z5135,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u77 Z1485 77),Z6078,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2412,(R Z7068 u74 74),Z2412,Z2412⟩,⟨Z3359,(R Z7740 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z859,(R Z5336 u120 120),Z859,Z859⟩,⟨(R u1 Z1663 1),Z6422,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,Z7228,Z2684,Z2684⟩,Z3615⟩,⟨⟨Z1102,(R Z5508 u91 91),Z1102,Z1102⟩,⟨Z1947,Z6682,Z1947,Z1947⟩,⟨(R u117 Z2848 117),Z7442,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R Z5582 u120 120),Z1132,Z1132⟩,⟨Z2000,Z6752,Z2000,Z2000⟩,⟨(R u121 Z2937 121),(R Z7482 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4995 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R (R Z5840 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2225,(R Z6945 u64 64),Z2225,Z2225⟩,⟨Z3183,(R Z7666 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z710,(R (R Z5201 u48 48) u112 112),Z710,Z710⟩,⟨(R u78 Z1546 78),Z6182,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2449 u112 112),(R Z7111 u74 74),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3462,Z7806,Z3462,Z3462⟩⟩,⟨⟨Z956,Z5395,Z956,Z956⟩,⟨(R Z1787 u36 36),Z6506,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2740 117),(R Z7256 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4167,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1167,Z5693,Z1167,Z1167⟩,⟨Z2026,Z6823,Z2026,Z2026⟩,⟨(R u57 Z3001 57),Z7525,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5042,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1394,(R Z5859 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2271 106),Z6986,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3245,Z7694,Z3245,Z3245⟩⟩,⟨⟨(R u77 Z735 77),(R (R Z5278 u48 48) u112 112),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1567,Z6310,Z1567,Z1567⟩,⟨Z2585,(R Z7146 u74 74),Z2585,Z2585⟩,Z3505⟩,⟨⟨(R u53 Z1027 53),(R Z5423 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6561,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u53 Z2759 53),Z7285,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4527 u48 48) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R u32 Z1193 32),Z5738,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2102 57),(R Z6877 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3068,(R Z7617 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z554 4),Z5087,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z5998,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z7033 u64 64),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7722 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z756,Z5304,Z756,Z756⟩,⟨(R u32 Z1609 32),Z6362,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2661,Z7196,Z2661,Z2661⟩,Z3575⟩,⟨⟨Z1070,(R Z5479 u91 91),Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R Z6626 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z7424,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3787⟩⟩,⟨⟨⟨Z302,Z4905,Z302,Z302⟩,⟨(R u121 Z1270 121),Z5809,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6902,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R Z3100 u122 122),Z7644,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z5165 u48 48) u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u32 Z1502 32),(R Z6110 u74 74),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2416,(R Z7073 u74 74),Z2416,Z2416⟩,⟨Z3380,Z7757,Z3380,Z3380⟩⟩,⟨⟨Z887,(R Z5359 u120 120),Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z6446 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u100 Z2706 100),Z7233,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3633⟩,⟨⟨Z1108,Z5540,Z1108,Z1108⟩,⟨Z1962,Z6716,Z1962,Z1962⟩,⟨(R Z2883 u64 64),Z7449,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1117,(R (R Z5559 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1971,(R Z6734 u74 74),Z1971,Z1971⟩,⟨(R u57 Z2917 57),Z7457,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z328 u67 67) u72 72),Z4928,(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨Z1288,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1288,Z1288⟩,⟨Z2193,Z6911,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7649,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R u32 Z1511 32),(R Z6130 u74 74),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2421,(R Z7080 u74 74),Z2421,Z2421⟩,⟨Z3412,Z7763,Z3412,Z3412⟩⟩,⟨⟨Z908,(R Z5369 u120 120),Z908,Z908⟩,⟨(R (R Z1738 u36 36) u42 42),Z6462,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u53 Z2724 53),Z7241,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3882,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1146,(R Z5659 u120 120),Z1146,Z1146⟩,⟨Z2010,Z6781,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z7488 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5022 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5845 u48 48) u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2238,Z6971,Z2238,Z2238⟩,⟨Z3208,Z7676,Z3208,Z3208⟩⟩,⟨⟨Z715,(R (R (R Z5215 u48 48) u91 91) u112 112),Z715,Z715⟩,⟨(R u32 Z1556 32),Z6206,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7116 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R Z7832 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5401 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z6526,Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R Z7264 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3718⟩⟩,⟨⟨⟨Z175,(R (R Z4285 u48 48) u112 112),Z175,Z175⟩,⟨Z1177,(R (R Z5718 u48 48) u112 112),Z1177,Z1177⟩,⟨Z2033,Z6833,Z2033,Z2033⟩,⟨(R u57 Z3012 57),(R Z7556 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z512,Z5056,Z512,Z512⟩,⟨(R u32 Z1401 32),Z5868,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2318 u13 13),Z6997,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3258,Z7702,Z3258,Z3258⟩⟩,⟨⟨Z740,Z5290,Z740,Z740⟩,⟨Z1573,Z6328,Z1573,Z1573⟩,⟨(R Z2610 u122 122),(R Z7159 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3534⟩,⟨⟨(R u53 Z1041 53),(R (R Z5450 u91 91) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z6577,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),Z7290,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3741⟩⟩,⟨⟨⟨(R Z254 u14 14),Z4641,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5789 u48 48) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z6887 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3077 u64 64),(R Z7631 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5108 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,(R Z6028 u64 64),Z1469,Z1469⟩,⟨(R u78 Z2383 78),(R Z7042 u74 74),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3339,(R Z7731 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R Z5319 u91 91),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u32 Z1618 32),(R Z6398 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2667,(R Z7201 u64 64),Z2667,Z2667⟩,Z3591⟩,⟨⟨Z1088,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1088,Z1088⟩,⟨Z1924,Z6662,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7431,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1123,(R (R Z5566 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1976,(R Z6738 u74 74),Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7467 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z333 u67 67),Z4951,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1305,Z5827,Z1305,Z1305⟩,⟨Z2207,Z6933,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7655,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z5182,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨Z1531,(R Z6150 u74 74),Z1531,Z1531⟩,⟨Z2441,(R Z7093 u74 74),Z2441,Z2441⟩,⟨Z3418,Z7780,Z3418,Z3418⟩⟩,⟨⟨(R Z915 u66 66),Z5384,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1744,Z6486,Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z7245,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3886,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R Z5683 u120 120),Z1157,Z1157⟩,⟨Z2016,Z6794,Z2016,Z2016⟩,⟨(R u57 Z2948 57),Z7502,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5034,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1347,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1347,Z1347⟩,⟨Z2242,Z6977,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7681 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z725,(R (R Z5228 u48 48) u112 112),Z725,Z725⟩,⟨(R u32 Z1560 32),Z6224,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7127 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z7841 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z982 4),Z5406,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u67 67),Z6537,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2752 117),Z7275,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4395 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,Z5730,Z1181,Z1181⟩,⟨(R (R Z2052 u36 36) u48 48),Z6846,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u121 Z3026 121),Z7572,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5071,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u32 Z1406 32),Z5954,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u77 Z2325 77),Z7003,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3263,(R Z7711 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z5295 u48 48) u112 112),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1599,Z6344,Z1599,Z1599⟩,⟨Z2635,(R (R Z7166 u64 64) u74 74),Z2635,Z2635⟩,Z3550⟩,⟨⟨(R u117 Z1058 117),(R (R Z5460 u91 91) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z6598 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),Z7399,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z4667 u48 48) u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R Z5798 u48 48) u112 112) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u106 Z2163 106),(R Z6891 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3087,Z7635,Z3087,Z3087⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z5130,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R Z1473 u13 13),Z6061,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7049 u74 74),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3353,Z7736,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z5331,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6410,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2675,Z7220,Z2675,Z2675⟩,Z3596⟩,⟨⟨Z1098,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1098,Z1098⟩,⟨Z1939,(R Z6670 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z7435,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R (R Z5570 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1986,(R Z6746 u74 74),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7477,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4972 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z5837,Z1313,Z1313⟩,⟨Z2215,Z6940,Z2215,Z2215⟩,⟨(R Z3180 u64 64),(R Z7659 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z5192,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1543 78),(R Z6164 u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2446,(R Z7108 u74 74),Z2446,Z2446⟩,⟨Z3427,(R Z7793 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z938,Z5388,Z938,Z938⟩,⟨(R u106 Z1755 106),(R Z6492 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2736 53),Z7251,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4161 u48 48) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R (R Z5690 u48 48) u112 112),Z1163,Z1163⟩,⟨Z2023,Z6818,Z2023,Z2023⟩,⟨(R u57 Z2955 57),Z7516,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5039 u48 48) u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1364,Z5854,Z1364,Z1364⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6981 u64 64),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3242,(R Z7687 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u77 Z732 77),Z5263,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1564,Z6302,Z1564,Z1564⟩,⟨Z2576,(R Z7135 u74 74),Z2576,Z2576⟩,⟨Z3498,(R Z7851 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z989 4),(R Z5414 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z6546,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2756 53),Z7280,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4487 u48 48) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u32 Z1187 32),(R (R Z5735 u48 48) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7586,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z5080,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1418,Z5982,Z1418,Z1418⟩,⟨Z2342,Z7025,Z2342,Z2342⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7717 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z748,(R Z5299 u120 120),Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),Z6354,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,Z7190,Z2658,Z2658⟩,Z3570⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6614,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),Z7416,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3780⟩⟩,⟨⟨⟨Z290,(R Z4695 u120 120),Z290,Z290⟩,⟨(R u57 Z1242 57),Z5802,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6896 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3097,Z7641,Z3097,Z3097⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z5141 u48 48) u112 112),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨Z1495,Z6094,Z1495,Z1495⟩,⟨Z2413,(R Z7070 u74 74),Z2413,Z2413⟩,⟨Z3373,(R Z7747 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z864,Z5338,Z864,Z864⟩,⟨(R u65 Z1689 65),Z6426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u36 36),Z7229,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3617⟩,⟨⟨Z1103,(R (R Z5525 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1948,(R Z6686 u64 64),Z1948,Z1948⟩,⟨Z2878,(R Z7443 u64 64),Z2878,Z2878⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z5583 u120 120),Z1134,Z1134⟩,⟨Z2001,Z6753,Z2001,Z2001⟩,⟨(R u121 Z2938 121),Z7483,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4998 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R (R Z5841 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2234,Z6947,Z2234,Z2234⟩,⟨Z3199,Z7667,Z3199,Z3199⟩⟩,⟨⟨Z711,Z5203,Z711,Z711⟩,⟨(R Z1548 u96 96),Z6190,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2450 u112 112),(R Z7112 u74 74),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3465,Z7818,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5397 u48 48) u112 112),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1788 u36 36),Z6509,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2741 117),Z7259,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4171,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1169,Z5696,Z1169,Z1169⟩,⟨Z2027,Z6824,Z2027,Z2027⟩,⟨(R u57 Z3002 57),(R Z7530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5044,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1395 32),Z5860,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u100 Z2276 100),Z6989,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3246,Z7695,Z3246,Z3246⟩⟩,⟨⟨Z736,Z5282,Z736,Z736⟩,⟨Z1568,Z6314,Z1568,Z1568⟩,⟨Z2598,(R (R Z7151 u64 64) u74 74),Z2598,Z2598⟩,Z3506⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6562,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u53 Z2760 53),(R Z7286 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4539 u120 120),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1195,(R Z5739 u120 120),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6880 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3072,Z7621,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6002,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7035 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3321,Z7724,Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z5308 u120 120),Z758,Z758⟩,⟨(R u32 Z1611 32),Z6370,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,Z7197,Z2662,Z2662⟩,Z3577⟩,⟨⟨Z1076,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6630,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z7425,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩,⟨⟨⟨Z303,Z4907,Z303,Z303⟩,⟨(R u121 Z1271 121),(R Z5813 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6903,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R Z3101 u122 122),Z7645,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u77 Z637 77),(R Z5168 u120 120),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u32 Z1504 32),(R Z6114 u74 74),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2417,(R Z7076 u74 74),Z2417,Z2417⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z888,Z5364,Z888,Z888⟩,⟨Z1706,Z6450,Z1706,Z1706⟩,⟨(R (R Z2714 u84 84) u120 120),Z7234,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3635⟩,⟨⟨Z1113,(R (R Z5552 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1963,Z6719,Z1963,Z1963⟩,⟨(R Z2884 u64 64),Z7450,(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28589 ok28589)
