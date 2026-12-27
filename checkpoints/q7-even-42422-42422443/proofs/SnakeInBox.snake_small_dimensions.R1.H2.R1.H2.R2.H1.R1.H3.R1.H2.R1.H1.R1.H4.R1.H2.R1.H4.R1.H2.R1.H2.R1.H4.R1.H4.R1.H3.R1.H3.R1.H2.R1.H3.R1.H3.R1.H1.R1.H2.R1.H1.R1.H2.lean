import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543814188) (lf 90117) (lf 90117)) (node (lf 12550774955) (lf 14362001492) (lf 12550774955) (lf 12550774955)) (node (lf 103367511432038939215151126) (lf 9372081032898448162936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 9932603412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2885787659) (lf 125353386082358) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025317) (lf 8412679166894570913844) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376087639) (lf 124807857881120) (lf 6376087639) (lf 6376087639)) (node (lf 2056379) (lf 127553684439066) (lf 2056379) (lf 2056379))) (node (node (lf 5838921751) (lf 1080990363466727526) (lf 5838921751) (lf 5838921751)) (node (lf 12752191664) (lf 981886979388588090) (lf 12752191664) (lf 12752191664)) (node (lf 66527500755045) (lf 1044959921408114758) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 114361021104176) (lf 3522861) (lf 3522861))) (node (node (lf 158331889188880) (lf 981879282807242796) (lf 158331889188880) (lf 158331889188880)) (node (lf 6241787973) (lf 1035947767908483156) (lf 6241787973) (lf 6241787973)) (node (lf 8389500973) (lf 693632410088325134) (lf 8389500973) (lf 8389500973)) (lf 3293529))) (node (node (node (lf 1204363) (lf 1144008871808172039) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 136354072559706) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 124804099473422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 855766396733489174) (lf 16980549813) (lf 16980549813))) (node (node (lf 11611021453) (lf 117656804573262) (lf 11611021453) (lf 11611021453)) (node (lf 1515577) (lf 8855473082258443518004) (lf 1515577) (lf 1515577)) (node (lf 14832836817) (lf 16845668388) (lf 14832836817) (lf 14832836817)) (node (lf 115457101795695841518534718) (lf 12751192096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5973155865) (lf 1144050653250650119) (lf 5973155865) (lf 5973155865)) (node (lf 109964384813188) (lf 8412697184591615311930) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789388489) (lf 15235514460) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277113) (lf 990899676335603772) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 9298140892434703007788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644900102929465358) (lf 1144046255204073556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 9529720846) (lf 16175194343) (lf 16175194343)) (lf 3359079))) (node (node (node (lf 188423) (lf 14630838362) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 837768490630168628) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 1022439171136667668) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 990874387568099350) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 136348502523988) (lf 5436219409) (lf 5436219409)) (node (lf 33539064422427) (lf 117653516173366) (lf 33539064422427) (lf 33539064422427)) (node (lf 59930430971941) (lf 15235153968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 747687702123823140) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868939) (lf 810742494550982700) (lf 120409073868939) (lf 120409073868939)) (node (lf 1035945575395639430) (lf 117653516222542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 936825693675978764) (lf 892971) (lf 892971)) (node (lf 3260741) (lf 120959567364166) (lf 3260741) (lf 3260741))) (node (node (lf 92370185240710) (lf 136351522422836) (lf 92370185240710) (lf 92370185240710)) (node (lf 5704933395) (lf 9372026971011221946454) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 114358739402766) (lf 132507057660081) (lf 132507057660081)) (lf 3482023))) (node (node (node (lf 1384583) (lf 98961684070407) (lf 1384583) (lf 1384583)) (node (lf 1482805) (lf 9371783757939645825076) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 1044959918186889238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 855768595756744730) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 1035947769988956250) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 1026940568519524406) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 124809065988156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 8117450188125295378468) (lf 3211553) (lf 3211553))) (node (node (lf 2214780943) (lf 837764093925867564) (lf 2214780943) (lf 2214780943)) (node (lf 14027399365) (lf 1135026961187029070) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 5682263785514463297550) (lf 1958091) (lf 1958091)) (lf 3342673)) (node (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 51133264076869) (lf 9298194966416557129828) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 972858889278324756) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 837764097616855084) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 16107044948) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 1022408384273760268) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 8117540251321749930004) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476770955) (lf 138546787041285) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296319140) (lf 9371909858729212428340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364418639) (lf 811040) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675216444) (lf 999890383049900064) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 963853893275631750) (lf 1117024657037197317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 1144016568389845050) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 1044959922079203408) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 936849882932019256) (lf 3375413) (lf 3375413))) (node (node (lf 87650737709102135901454371) (lf 1135001672419541036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12249124504285802479684) (lf 1144034160575987796) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175177901) (lf 8117261024846317568014) (lf 16175177901) (lf 16175177901)) (lf 3440987))) (node (node (node (lf 1597587) (lf 1089590) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 136354743648356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798001593970114710) (lf 16845488142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 990874387567869974) (lf 8523817079) (lf 8523817079))) (node (node (lf 9664848006) (lf 139646433083399) (lf 9664848006) (lf 9664848006)) (node (lf 66524279119913) (lf 9298239976024551850036) (lf 66524279119913) (lf 66524279119913)) (node (lf 14899970256) (lf 1022425978204897318) (lf 14899970256) (lf 14899970256)) (node (lf 1148555360443678910) (lf 990899676335603744) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393365) (lf 1144052852877934716) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 15571116136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440955) (lf 14764703804) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436579) (lf 9298194935630231552044) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436465169) (lf 8412697199984778100822) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385)) (lf 3506535))) (node (node (node (lf 1237127) (lf 16107217008) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 981883680853508148) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1022401787874983958) (lf 1794139) (lf 1794139)) (node (lf 1144050661371723990) (lf 8191210135125922136086) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11879456909) (lf 139646433132551) (lf 11879456909) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 138546787237942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076771388835266596) (lf 1130512370469748792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 6789194542823244169252) (lf 3260685) (lf 3260685))) (node (node (lf 14832328845) (lf 7896017206044386557996) (lf 14832328845) (lf 14832328845)) (node (lf 5973286983) (lf 136347495596110) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 7674584201973245181964) (lf 909355) (lf 909355)) (node (lf 3391821) (lf 120960775323736) (lf 3391821) (lf 3391821))) (node (node (lf 126455045701766) (lf 639030) (lf 126455045701766) (lf 126455045701766)) (node (lf 102157552558725185994768402) (lf 8855464095949909688410) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8892402629997261095088) (lf 122055320911886) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3424627))) (node (node (node (lf 1384581) (lf 1026919677798285319) (lf 1384581) (lf 1384581)) (node (lf 33538930286629) (lf 1080962874132250676) (lf 33538930286629) (lf 33538930286629)) (node (lf 1810525) (lf 124804904779802) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 999883785980084250) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7748434236364146507923) (lf 1144034161046044762) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1117018059967332406) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 2056252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 8117540260117842952228) (lf 3178789) (lf 3178789))) (node (node (lf 6375612431) (lf 8412553061706957799468) (lf 6375612431) (lf 6375612431)) (node (lf 15638077641) (lf 1080990361923141710) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 81373390077966) (lf 2056363) (lf 2056363)) (lf 3473749)) (node (node (lf 11879653541) (lf 131953878499386) (lf 11879653541) (lf 11879653541)) (node (lf 102762974726248130400632900) (lf 9298276031209849946212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 7231862348601457147924) (lf 2007251) (lf 2007251)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 94567060373548) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 119861129461846) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441649815) (lf 1022421578413490188) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 7231817313704694988822) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624270987) (lf 139646903238710) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 9150566944242804670516) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070935) (lf 1022413883442593828) (lf 14967070935) (lf 14967070935)) (node (lf 139105000128748) (lf 12348489760) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214797335) (lf 1144046255673950320) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1080966172667183162) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 1022439175700070488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 118759604551736) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 8855401020266358947884) (lf 11476983971) (lf 11476983971)) (node (lf 44535523139655) (lf 1135032458745249876) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399366828) (lf 828740400520101902) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3318163))) (node (node (node (lf 172037) (lf 1089614) (lf 172037) (lf 172037)) (node (lf 1062944631225090188) (lf 138553901154406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426865689) (lf 1022408384810631188) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 6789140491931134230550) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731791) (lf 119855827861588) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 102259816349750) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843875) (lf 1022438072832983078) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 999913472794427424) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 11543363628) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 9371972912422530613306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178813) (lf 122058542137406) (lf 3178813) (lf 3178813))) (node (node (lf 8412526037914533249156) (lf 9372062976718496792620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716465226540187664) (lf 9371927891819419615318) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992432) (lf 999877188910546958) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3391851))) (node (node (node (lf 335879) (lf 16912523388) (lf 335879) (lf 335879)) (node (lf 3959840803) (lf 1144013269854765108) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357895706) (lf 1130494776001740822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 8560226081394077073430) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1543675923) (lf 1026938371845161046) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078634) (lf 131948912214070) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134705812644037) (lf 1044959920468590648) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 8560118002699601379364) (lf 3227925) (lf 3227925))) (node (node (lf 14765211796) (lf 9371756731943835041836) (lf 14765211796) (lf 14765211796)) (node (lf 7047028805) (lf 1026938369496236110) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 9395732492) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359055) (lf 127558113624156) (lf 3359055) (lf 3359055))) (node (node (lf 3825541159) (lf 15301640246) (lf 3825541159) (lf 3825541159)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 6789077440436839301140) (lf 974965) (lf 974965)) (lf 3252619))) (node (node (node (lf 1646737) (lf 1135006070465789957) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337380) (lf 981883680853753908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389369941) (lf 15234973722) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 96767358402586) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 1080989263955099748) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8523341879) (lf 1144040757645852726) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 1022431477776384068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 6375563287) (lf 94563637772332) (lf 6375563287) (lf 6375563287)) (node (lf 647243) (lf 1144046255204073550) (lf 647243) (lf 647243)) (node (lf 7584194661) (lf 7010438366023221690382) (lf 7584194661) (lf 7584194661)) (lf 3424599)) (node (node (lf 15637815465) (lf 688206) (lf 15637815465) (lf 15637815465)) (node (lf 1761367) (lf 9298240003512342544486) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 96766955749396) (lf 2023635) (lf 2023635)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1135001673023848492) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 139652339056726) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976533143) (lf 16845471756) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 84672461881366) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 8855464075059188760628) (lf 34638307680295) (lf 34638307680295)) (node (lf 139652943790294) (lf 1130511269615927332) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902529118) (lf 122052099407904) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825410069) (lf 1135043454465704056) (lf 3825410069) (lf 3825410069)) (node (lf 6778593349) (lf 8855401027962940342330) (lf 6778593349) (lf 6778593349)) (node (lf 128108608659625) (lf 16846094424) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522871) (lf 999903577189630012) (lf 3522871) (lf 3522871))) (node (node (lf 55528894308389) (lf 8412697176895033917484) (lf 55528894308389) (lf 55528894308389)) (node (lf 52232238784527) (lf 1135033558256894036) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 936826793187606542) (lf 7584211023) (lf 7584211023)) (lf 3424613))) (node (node (node (lf 1220741) (lf 14362386518) (lf 1220741) (lf 1220741)) (node (lf 11216124826914660876304) (lf 139654083887216) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 1130511268542185492) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 126452897726548) (lf 3288473613) (lf 3288473613)) (node (lf 16711622825) (lf 1116994970222805046) (lf 16711622825) (lf 16711622825)) (node (lf 1892579) (lf 16845684774) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 14764703776) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 125355869110316) (lf 14698111123) (lf 14698111123)) (node (lf 963880284776317062) (lf 9372026955618059157562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 675616912067182604) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 122058944790596) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 12080283700) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728595) (lf 8855473100950141190230) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 104463134605326) (lf 132507192074417) (lf 132507192074417)) (lf 3375473))) (node (node (node (lf 79791760605869320014184452) (lf 98965106638900) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12148170899) (lf 8043618184630142189620) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 1022435872735952918) (lf 122610379350171) (lf 122610379350171)) (node (lf 113643491687329514818043960) (lf 120956346138646) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403094675) (lf 1144031961552699397) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 981902372551442486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 124807320944700) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 990882084149493796) (lf 3162391) (lf 3162391))) (node (node (lf 2214813719) (lf 1035922479140749356) (lf 2214813719) (lf 2214813719)) (node (lf 13490512069) (lf 1135024762163740750) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 118756651761676) (lf 1941707) (lf 1941707)) (lf 3178833)) (node (node (lf 7046766629) (lf 16912449590) (lf 7046766629) (lf 7046766629)) (node (lf 48933972369477) (lf 9372026973210245202010) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 693635708623208468) (lf 974931) (lf 974931)) (lf 3449251))) (node (node (node (lf 7379454317793767374980) (lf 1144013270459334708) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740197) (lf 1116991671688134708) (lf 101716973740197) (lf 101716973740197)) (node (lf 2072797) (lf 124806381305888) (lf 2072797) (lf 2072797)) (node (lf 1007675) (lf 104463939911706) (lf 1007675) (lf 1007675))) (node (node (lf 12147957909) (lf 1135032459349426276) (lf 12147957909) (lf 12147957909)) (node (lf 12752191664) (lf 1144050653250650166) (lf 12752191664) (lf 12752191664)) (node (lf 9076843046387410583718) (lf 1022431477910601798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309863) (lf 127554489745446) (lf 3309863) (lf 3309863))) (node (node (lf 4228046863) (lf 1116987273641574444) (lf 4228046863) (lf 4228046863)) (node (lf 14698504387) (lf 981902372551442516) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 8117243010447808053262) (lf 8389501029) (lf 8389501029)) (lf 3178841)) (node (node (lf 3959791659) (lf 16107044942) (lf 3959791659) (lf 3959791659)) (node (lf 52232775720983) (lf 9372081023002843512934) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056371) (lf 936830091722719252) (lf 2056371) (lf 2056371)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 11543830572) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 14630469716) (lf 12550758563) (lf 12550758563)) (node (lf 103367511405016791359471638) (lf 1022395190134030348) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 7674728321559367811092) (lf 2007157) (lf 2007157))) (node (node (lf 1812062219) (lf 126452897726518) (lf 1812062219) (lf 1812062219)) (node (lf 134702591025301) (lf 8486466143189543338036) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364451407) (lf 124808529051680) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072701) (lf 828752495148040224) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 1135033558861054054) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1507504) (lf 1080966172667134010) (lf 1507504) (lf 1507504)) (node (lf 66528037642343) (lf 15235334214) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211569) (lf 118759067680816) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 1026915279752036396) (lf 1335331) (lf 1335331)) (node (lf 5436383245) (lf 1080983764853276756) (lf 5436383245) (lf 5436383245)) (node (lf 892973) (lf 7010456380421731205134) (lf 892973) (lf 892973)) (lf 3342681))) (node (node (node (lf 1335435) (lf 1144008872412823596) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 138553095848026) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 882787994900365334) (lf 16443547829) (lf 16443547829))) (node (node (lf 774698310208405636) (lf 125353386082382) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279136309) (lf 9150620987438333214772) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060556402896) (lf 1022413883576811558) (lf 122060556402896) (lf 122060556402896)) (node (lf 140204310257855) (lf 891820483057057824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10268893333) (lf 1144050653854679160) (lf 10268893333) (lf 10268893333)) (node (lf 1026930679425286276) (lf 8855419042361449857082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 15235530846) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309881) (lf 13288128572) (lf 3309881) (lf 3309881))) (node (node (lf 88255274414894044227608580) (lf 9371927868729675431980) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100949364644899552838074382) (lf 1135043453861691476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 6789140487533087719438) (lf 17114734831) (lf 17114734831)) (lf 3408231))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (node (lf 16174686377) (lf 98961281433652) (lf 16174686377) (lf 16174686377)) (node (lf 16711885001) (lf 1044959918052671508) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 999881586957058070) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731956877) (lf 138547391594580) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 119852807864374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 124806918275128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 7674593222366639472676) (lf 3293449) (lf 3293449))) (node (node (lf 981886983751221386) (lf 6862999537914772619308) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1646665) (lf 119852807913550) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 999876089398689804) (lf 909411) (lf 909411)) (node (lf 3162439) (lf 122059079008326) (lf 3162439) (lf 3162439))) (node (node (lf 1035920284480454790) (lf 138550545711156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107619411) (lf 9298276023513268551766) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 118756785979406) (lf 132506789224625) (lf 132506789224625)) (lf 3506545))) (node (node (node (lf 1646727) (lf 98965106884660) (lf 1646727) (lf 1646727)) (node (lf 31339638579221) (lf 98961684283444) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 10067140630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 882790193923620890) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 14161207443) (lf 14161207443)) (node (lf 1423171021246464044) (lf 1117012562409111606) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892455) (lf 127558583386172) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 8560172045895129923620) (lf 3244321) (lf 3244321))) (node (node (lf 4228128791) (lf 837764094328520748) (lf 4228128791) (lf 4228128791)) (node (lf 14564270277) (lf 1144034160575987790) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 666610812324053006) (lf 1958059) (lf 1958059)) (lf 3162451)) (node (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 51133264076821) (lf 9371981942711529554020) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 990873288056242196) (lf 2023669) (lf 2023669)) (lf 3391869)))) (node (node (node (node (lf 548883) (lf 837764092583575559) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 16643981396) (lf 26941055131685) (lf 26941055131685)) (node (lf 135804653084887) (lf 1022413881831981068) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 122055723565076) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624254603) (lf 138547391594550) (lf 13624254603) (lf 13624254603)) (node (lf 1098979476296319124) (lf 8412697181293080428596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376054863) (lf 1859616) (lf 6376054863) (lf 6376054863)) (node (lf 114852565098911132447113276) (lf 11140382752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117657945956486) (lf 1117024657037197319) (lf 117657945956486) (lf 117657945956486)) (node (lf 13624713411) (lf 963872580610719802) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 13959454800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424565) (lf 990893079265771576) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 1144008871808499756) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688330010636) (lf 1035953265466703956) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16980484325) (lf 8191048001141289992206) (lf 16980484325) (lf 16980484325)) (lf 3473755))) (node (node (node (lf 1597603) (lf 1105974) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 138553766936676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 1022399588717477908) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 999881586956828694) (lf 8121147495) (lf 8121147495))) (node (node (lf 9597698182) (lf 139647037456462) (lf 9597698182) (lf 9597698182)) (node (lf 66524279119897) (lf 9372026952319524274228) (lf 66524279119897) (lf 66524279119897)) (node (lf 14899937488) (lf 1130512369261789222) (lf 14899937488) (lf 14899937488)) (node (lf 1148555360443547838) (lf 13153894432) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877013) (lf 98967589650476) (lf 14563877013) (lf 14563877013)) (node (lf 56630151028807) (lf 8855464078357723643962) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803241) (lf 16846225512) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473723) (lf 14898937916) (lf 3473723) (lf 3473723))) (node (node (lf 125906229502117) (lf 9371981911925203976236) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434513) (lf 8486484176279750525014) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 8191183109130111352846) (lf 62129856913489) (lf 62129856913489)) (lf 3228009))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (node (lf 3691421747) (lf 1035926877187260468) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 124804636344342) (lf 52232909905947) (lf 52232909905947)) (node (lf 2039929) (lf 104463671476246) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 139647037456468) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 139646433083446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134706081112293) (lf 1022431476971077688) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326221) (lf 8560081973902582349860) (lf 3326221) (lf 3326221))) (node (node (lf 14832279693) (lf 8043591158634331406380) (lf 14832279693) (lf 14832279693)) (node (lf 7047028807) (lf 138546787287118) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 91268860657676) (lf 811083) (lf 811083)) (node (lf 3440973) (lf 122060286967896) (lf 3440973) (lf 3440973))) (node (node (lf 1384489) (lf 688182) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 9150612001129799385178) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919390896) (lf 127552879132686) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3473779))) (node (node (node (lf 1646725) (lf 1026919680147488820) (lf 1646725) (lf 1646725)) (node (lf 33538930286613) (lf 1135006070466002996) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869909) (lf 1022408385213284378) (lf 6241869909) (lf 6241869909)) (node (lf 1121531563521802424) (lf 10335027226) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 1135032458745249846) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 1022431477373730878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 120957285662756) (lf 3195173) (lf 3195173))) (node (node (lf 6375858209) (lf 9150422824656682041388) (lf 6375858209) (lf 6375858209)) (node (lf 15638143177) (lf 1117019159478976590) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 675618011578810382) (lf 1663147) (lf 1663147)) (lf 3490133)) (node (node (lf 12416524453) (lf 136351925076026) (lf 12416524453) (lf 12416524453)) (node (lf 102762974726248130400632852) (lf 9372063007504822370404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007219) (lf 7674584206371291693076) (lf 2007219) (lf 2007219)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 963864884028997639) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415255) (lf 1130511268005314572) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 7674539171474529533974) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476885643) (lf 139647037456438) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9298140896832749518900) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114587355) (lf 1022418281489170468) (lf 17114587355) (lf 17114587355)) (node (lf 139105000128732) (lf 107756703416352) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3825410071) (lf 1144046255204073479) (lf 3825410071) (lf 3825410071)) (node (lf 14161633475) (lf 1116994970223018042) (lf 14161633475) (lf 14161633475)) (node (lf 108807456308923179341512744) (lf 1044959922616074328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 120958627840056) (lf 3408183) (lf 3408183))) (node (node (lf 12013854883) (lf 9150548925446248644652) (lf 12013854883) (lf 12013854883)) (node (lf 52232238784583) (lf 1144039658134208596) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 78069352366094) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 303109) (lf 1105998) (lf 303109) (lf 303109)) (node (lf 1062946280693858444) (lf 139653412798566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12691760790363645214744) (lf 1022413882368851988) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 738672806287671318) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473615) (lf 125351037140999) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 102260219002934) (lf 12416622761) (lf 12416622761)) (node (lf 811075) (lf 1130525563401519142) (lf 811075) (lf 811075)) (node (lf 3227907) (lf 13959299104) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 11543412780) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 8855473085556978401338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 7231790286609372577804) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195197) (lf 8560181070686570725444) (lf 3195197) (lf 3195197))) (node (node (lf 8412526040113556504708) (lf 9372080991117006307372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16174948553) (lf 8855464093750886432854) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 9529950222) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3457387))) (node (node (node (lf 598023) (lf 16912539772) (lf 598023) (lf 598023)) (node (lf 3959840787) (lf 837768491972378676) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 124804636573718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164312) (lf 114359276273686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 1035945568885194759) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 136347495596086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705812644005) (lf 12348842040) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077))) (node (node (lf 14765211788) (lf 94563234922540) (lf 14765211788) (lf 14765211788)) (node (lf 5973352521) (lf 1035945568885194830) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 104463000387596) (lf 1958125) (lf 1958125)) (node (lf 3440975) (lf 127558247841886) (lf 3440975) (lf 3440975))) (node (node (lf 7046766631) (lf 15435874358) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 9298194960918998990938) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 7674521155976508391444) (lf 958547) (lf 958547)) (lf 3375481))) (node (node (node (lf 1384601) (lf 1144013269854748677) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337364) (lf 1026919677798547508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353243) (lf 16845586458) (lf 16980353243) (lf 16980353243)) (node (lf 1024123) (lf 101165404979226) (lf 1024123) (lf 1024123))) (node (node (lf 83418980840614172431630340) (lf 1117018059967332359) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325179) (lf 1117024657037197366) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 1044959921273897028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245))) (node (node (lf 4228079631) (lf 963864884029276204) (lf 4228079631) (lf 4228079631)) (node (lf 745547) (lf 1135043453861691470) (lf 745547) (lf 745547)) (node (lf 8389533805) (lf 7231799294908138962958) (lf 8389533805) (lf 8389533805)) (lf 3473751)) (node (node (lf 15637881001) (lf 14630469710) (lf 15637881001) (lf 15637881001)) (node (lf 48934106587207) (lf 9372026979807314968678) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 7674674278363839266836) (lf 2023603) (lf 2023603)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 1135001673158066220) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 125358956118106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 135804653068439) (lf 1022399588314824718) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114405) (lf 747680004065984534) (lf 16712114405) (lf 16712114405))) (node (node (lf 3020038157) (lf 1035930177937129530) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855654) (lf 9150611980239078457396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967087321) (lf 1022431475628900388) (lf 14967087321) (lf 14967087321)) (node (lf 14093884496544902529086) (lf 491552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 1135043453861691399) (lf 5972893717) (lf 5972893717)) (node (lf 6778691653) (lf 9150548933142830039098) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803303) (lf 1022439175968505948) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178809) (lf 12751192124) (lf 3178809) (lf 3178809))) (node (node (lf 55528894341157) (lf 8486484153190006341676) (lf 55528894341157) (lf 55528894341157)) (node (lf 52232104501263) (lf 1144040757645852756) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 990869989521358862) (lf 8523735143) (lf 8523735143)) (lf 3457381))) (node (node (node (lf 1351813) (lf 14362402902) (lf 1351813) (lf 1351813)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (node (lf 16711885015) (lf 1022425976996937748) (lf 16711885015) (lf 16711885015)) (node (lf 7986667575) (lf 8191183113528157863958) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957261) (lf 131950455947348) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 1135009369000722486) (lf 16711622809) (lf 16711622809)) (node (lf 1859779) (lf 124806381404208) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 1044957166320730144) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 136350985551916) (lf 12550627467) (lf 12550627467)) (node (lf 1035937878814244998) (lf 9298276008120105762874) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 82472767504396) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 10846928731713944436742) (lf 117659824472116) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5839167571) (lf 9298194958719975735382) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 107761669537806) (lf 132507191877809) (lf 132507191877809)) (lf 3408241))) (node (node (node (lf 1106053) (lf 837768495663366196) (lf 1106053) (lf 1106053)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1022438071759241238) (lf 122610245066907) (lf 122610245066907)) (node (lf 136905775456473) (lf 8560289131788860375062) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 1144031961552699399) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504365) (lf 1035945568885194806) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 124807723647036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 11006345252) (lf 3211543) (lf 3211543))) (node (node (lf 2214813711) (lf 1116987273641377836) (lf 2214813711) (lf 2214813711)) (node (lf 14027399367) (lf 1144031961552699470) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 120955675049996) (lf 1941675) (lf 1941675)) (lf 3211601)) (node (node (lf 3825606697) (lf 17046683702) (lf 3825606697) (lf 3825606697)) (node (lf 48933972369429) (lf 9298276025712291807322) (lf 48933972369429) (lf 48933972369429)) (node (lf 974899) (lf 828743699054985236) (lf 974899) (lf 974899)) (lf 3473785))) (node (node (node (lf 1138699) (lf 9060335670) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 1135006070466052148) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826911) (lf 124806918242336) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 114359544709146) (lf 2072827) (lf 2072827))) (node (node (lf 810731505810817156) (lf 1135032459483644004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12752191664) (lf 1144052852273938486) (lf 12752191664) (lf 12752191664)) (node (lf 9076870067985174806694) (lf 1022435875957178438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 8560118009296671146032) (lf 3326247) (lf 3326247))) (node (node (lf 6375530511) (lf 1135001672419491884) (lf 6375530511) (lf 6375530511)) (node (lf 14698504331) (lf 1080981565829988436) (lf 14698504331) (lf 14698504331)) (node (lf 893029) (lf 8191029986742780477454) (lf 893029) (lf 893029)) (lf 3211609)) (node (node (lf 3959775267) (lf 16643981390) (lf 3959775267) (lf 3959775267)) (node (lf 48934106488855) (lf 9298276037806919712880) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 972858889278554132) (lf 1859795) (lf 1859795)) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 810742499852582956) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 15301640276) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038389123694614) (lf 124803965255692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389599349) (lf 108861583835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597722763) (lf 131950455947318) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 8855401024664405458996) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087631) (lf 124809065988128) (lf 6376087631) (lf 6376087631)) (node (lf 14020088513050675347548) (lf 882795691481792544) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 83573018345606) (lf 1135033558995271782) (lf 83573018345606) (lf 83573018345606)) (node (lf 1597507) (lf 1116994970222968890) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 16845946950) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 120958090969136) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 1080958476085788716) (lf 2617548835) (lf 2617548835)) (node (lf 6241787917) (lf 1117012562409111636) (lf 6241787917) (lf 6241787917)) (node (lf 16175177957) (lf 7231817309306648477710) (lf 16175177957) (lf 16175177957)) (lf 3359067))) (node (node (node (lf 1597579) (lf 12080685108) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 139652607492186) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076770979996205891734) (lf 1130494775464869902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 936831191234117654) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 79174434898054) (lf 136347495546887) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524279136297) (lf 9298194940028278063156) (lf 66524279136297) (lf 66524279136297)) (node (lf 122060556402896) (lf 1022418281623388198) (lf 122060556402896) (lf 122060556402896)) (node (lf 140203773386943) (lf 936856480001851424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393367) (lf 1144052852743716988) (lf 12416393367) (lf 12416393367)) (node (lf 125357547602052) (lf 9150566947541339553850) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835899593) (lf 16846143582) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 990910671452045372) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499043) (lf 9298185928430976794668) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712209) (lf 1144050653250650196) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 90169483231246) (lf 17114718439) (lf 17114718439)) (lf 3424615))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (node (lf 16174686353) (lf 98961684086836) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 15234924564) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 10066821142) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456911) (lf 138547525812308) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 125351037091894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280644) (lf 882806688678707256) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 810742496161595436) (lf 10403094669) (lf 10403094669)) (node (lf 4899528773) (lf 125351037141070) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 9395503116) (lf 1007727) (lf 1007727)) (node (lf 3227975) (lf 120960238452816) (lf 3227975) (lf 3227975))) (node (node (lf 1035920284480454790) (lf 139650057355316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107586627) (lf 9372081014206750490710) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587536) (lf 120955809267726) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359091))) (node (node (node (lf 1187973) (lf 963869285364187188) (lf 1187973) (lf 1187973)) (node (lf 33538661834773) (lf 981883680853704756) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224362949183415074970) (lf 15234940950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 936833390257373210) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 1135026961791287386) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064114732) (lf 1135026961187029046) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 57731273252903) (lf 811068) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 107763145932836) (lf 3277089) (lf 3277089))) (node (node (lf 6375612439) (lf 7896044227642150830124) (lf 6375612439) (lf 6375612439)) (node (lf 15638012101) (lf 1135032458745249870) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 7674512145478718750734) (lf 1859787) (lf 1859787)) (lf 3375445)) (node (node (lf 12416524455) (lf 125356808634426) (lf 12416524455) (lf 12416524455)) (node (lf 48933972254741) (lf 9298240002412830916708) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 999880487445200916) (lf 2056437) (lf 2056437)) (lf 3416479)))) (node (node (node (node (lf 548899) (lf 94566926155820) (lf 548899) (lf 548899)) (node (lf 24741897609229) (lf 16912449620) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 1022418279878557708) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 693636808134836246) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403045515) (lf 138546787041287) (lf 10403045515) (lf 10403045515)) (node (lf 9002839869819446395028) (lf 8486484157588052852788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523604055) (lf 2056224) (lf 8523604055) (lf 8523604055)) (node (lf 14020088509751603462204) (lf 11811553312) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117657878806662) (lf 1135039056419192944) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161584323) (lf 981886979388637242) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 15235416144) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473717) (lf 12348522552) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 8043744281021662281772) (lf 11476967587) (lf 11476967587)) (node (lf 12249124504285802479628) (lf 1080989262411497556) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 15906676909) (lf 84671925010446) (lf 15906676909) (lf 15906676909)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 12483338298) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 139653278580836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882133) (lf 124804502126612) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 1044917583901622294) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 117656804573268) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 9298276004821570879540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14765719760) (lf 1022431475763118118) (lf 14765719760) (lf 14765719760)) (node (lf 1148555359906676926) (lf 936857579513495584) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14564139161) (lf 11543167020) (lf 14564139161) (lf 14564139161)) (node (lf 47834057990211) (lf 9150611983537613340730) (lf 47834057990211) (lf 47834057990211)) (node (lf 9150666052579048063176) (lf 639588115048153100) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 15570108476) (lf 3506491) (lf 3506491))) (node (node (lf 6641602578041397330052) (lf 9372026947921477763116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7583965257) (lf 8855419057754612645974) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 101164599672846) (lf 62129454063665) (lf 62129454063665)) (lf 3309929))) (node (node (node (lf 1630343) (lf 16644087928) (lf 1630343) (lf 1630343)) (node (lf 3959857203) (lf 1080962874132054068) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 1022407285433204758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295513) (lf 107762206408726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14027202705) (lf 981902375571374166) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 117653516222518) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307766132933) (lf 1022435875017654328) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 828752495416639524) (lf 3178773) (lf 3178773))) (node (node (lf 10335977612) (lf 8412526040109193527340) (lf 10335977612) (lf 10335977612)) (node (lf 5436416069) (lf 139646433132622) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 96766418878476) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 127557845188696) (lf 3457357) (lf 3457357))) (node (node (lf 2751782949) (lf 14362001462) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 9298185953719744233562) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367650955440) (lf 5682272796012252938260) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3506547))) (node (node (node (lf 1253521) (lf 1035926879402246196) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 1144013269854961716) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605909) (lf 1022421579353014298) (lf 68725718605909) (lf 68725718605909)) (node (lf 1121531562716496056) (lf 90170288537626) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 46732801122323) (lf 1035953267681312868) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705591) (lf 1144039658134208566) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 990896378270679102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 6789194543922755797030) (lf 3227941) (lf 3227941))) (node (node (lf 1812127759) (lf 9297996777246626889772) (lf 1812127759) (lf 1812127759)) (node (lf 8560262142083443769540) (lf 1117024657037197390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 6789077437138304417806) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359063)) (node (node (lf 15637749925) (lf 138550948364346) (lf 15637749925) (lf 15637749925)) (node (lf 102762974726246480931749908) (lf 9372081021903331885156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1026915282100977708) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 136353804124246) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976631447) (lf 1022431474018287628) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564533) (lf 8117261029244364079126) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624369291) (lf 102263507550266) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930791) (lf 9371927873127721943092) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114587351) (lf 124805576097828) (lf 17114587351) (lf 17114587351)) (node (lf 139105000063196) (lf 114354578489376) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 5972893719) (lf 1144046255808168048) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 1135009369000935482) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 14496325720) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 122058139484216) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 9298122878036193493036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535523106831) (lf 1080990361923141716) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 855761998686978062) (lf 7584211047) (lf 7584211047)) (lf 3375461))) (node (node (node (lf 565253) (lf 1089620) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495359512) (lf 1022418280415428628) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800631) (lf 90170020102166) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957263) (lf 125353386082388) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 963872580610506806) (lf 12416622745) (lf 12416622745)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 990910671452045344) (lf 3416479) (lf 3416479))) (node (node (lf 6107389979) (lf 117659287601196) (lf 6107389979) (lf 6107389979)) (node (lf 127008023060679) (lf 9150666026733141884986) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 7674512144379207122956) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244349) (lf 114362363281476) (lf 3244349) (lf 3244349))) (node (node (lf 8412526040113757855876) (lf 12080037940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16174948497) (lf 9298185951520720978006) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 8117423154432903200782) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506539))) (node (node (node (lf 598033) (lf 17046741118) (lf 598033) (lf 598033)) (node (lf 12550840499) (lf 837768492375031860) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825607806998102042) (lf 1022425977131155478) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164280) (lf 8117540252421261557782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422773267) (lf 1035945571099918422) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372998013082) (lf 138546787287094) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 128108474179749) (lf 15235219512) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 855774093315112996) (lf 3293461) (lf 3293461))) (node (node (lf 120956615032972) (lf 94563637575724) (lf 120956615032972) (lf 120956615032972)) (node (lf 7047094345) (lf 1080981565829988430) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 107761535320076) (lf 1941731) (lf 1941731)) (lf 3457359)) (node (node (lf 3288670245) (lf 16107044918) (lf 3288670245) (lf 3288670245)) (node (lf 981902380672499858) (lf 9150666044325327929434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 8117243013746342936596) (lf 958515) (lf 958515)) (lf 3408249))) (node (node (node (lf 1646745) (lf 1144013270325116980) (lf 1646745) (lf 1646745)) (node (lf 93091568007182266614972436) (lf 1035926877187506228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810651) (lf 124805575901216) (lf 1810651) (lf 1810651)) (node (lf 1040507) (lf 10335256602) (lf 1040507) (lf 1040507))) (node (node (lf 10182981059645284720644) (lf 1117018060974129252) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 17047216314) (lf 1144046255204073526) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 15235317828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 8117540261217354580006) (lf 3162407) (lf 3162407))) (node (node (lf 6375563279) (lf 981879282807193644) (lf 6375563279) (lf 6375563279)) (node (lf 6107553867) (lf 1144050653250650190) (lf 6107553867) (lf 6107553867)) (node (lf 925805) (lf 7305586271203111387150) (lf 925805) (lf 925805)) (lf 3490135)) (node (node (lf 1400875) (lf 15301640270) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 9298276032309361573990) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056419) (lf 101165002326036) (lf 2056419) (lf 2056419)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 1144008871808172037) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 126458467762266) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 828744798566613014) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887652990688889487364) (lf 1135009369605242938) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855638) (lf 9298185932829023305780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967087313) (lf 1044959919126413348) (lf 14967087313) (lf 14967087313)) (node (lf 14093884496544902398014) (lf 990896377800671264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825475609) (lf 1135043454599921784) (lf 3825475609) (lf 3825475609)) (node (lf 97926681115941660810297348) (lf 9298122885732774887482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 1044959922884509788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211577) (lf 936856480001851452) (lf 3211577) (lf 3211577))) (node (node (lf 88253503491431971867082756) (lf 8855419034664868462636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465414) (lf 1117024657037197396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 999877188910317582) (lf 7449927759) (lf 7449927759)) (lf 3506533))) (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 139654620758136) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384921) (lf 1022431474555158548) (lf 14564384921) (lf 14564384921)) (node (lf 17114800375) (lf 101165136543766) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288604689) (lf 136348368306260) (lf 3288604689) (lf 3288604689)) (node (lf 1116994424494424216) (lf 1144016568389681206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1859747) (lf 1022431476434206768) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 14898937888) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 138550008840236) (lf 14698111115) (lf 14698111115)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 84671790792716) (lf 1007725) (lf 1007725)) (node (lf 3178821) (lf 114362497499206) (lf 3178821) (lf 3178821))) (node (node (lf 10847144904496058220550) (lf 119858847760436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107603027) (lf 9150666042126304673878) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856721) (lf 8560181040999756775438) (lf 132507057856721) (lf 132507057856721)) (lf 3441009))) (node (node (node (lf 1187975) (lf 98965106835508) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 8855274923874838855732) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1022439171270885398) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775325369) (lf 122055857782806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1144031962157006934) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 1135024762163740726) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 124807857881148) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 104464611000356) (lf 3227927) (lf 3227927))) (node (node (lf 4228128795) (lf 1135001672419295276) (lf 4228128795) (lf 4228128795)) (node (lf 14564270279) (lf 1080983764853276750) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 127552744914956) (lf 1958115) (lf 1958115)) (lf 3244369)) (node (node (lf 7046832169) (lf 12482887738) (lf 7046832169) (lf 7046832169)) (node (lf 51132995625029) (lf 9372063002007264231514) (lf 51132995625029) (lf 51132995625029)) (node (lf 811091) (lf 882786895388737556) (lf 811091) (lf 811091)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 117656804573238) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 1144013269855010868) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909938767) (lf 6644269088) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089211) (lf 120956614574106) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1144039658604183652) (lf 1237015) (lf 1237015)) (node (lf 1556664) (lf 102260219166778) (lf 1556664) (lf 1556664)) (node (lf 1908841) (lf 1022438074980466758) (lf 1908841) (lf 1908841)) (node (lf 3440941) (lf 990888681219260464) (lf 3440941) (lf 3440941))) (node (node (lf 6375858199) (lf 1144008871808450604) (lf 6375858199) (lf 6375858199)) (node (lf 119860392116362) (lf 1135024762163740756) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315693613) (lf 8559964868217642598414) (lf 7315693613) (lf 7315693613)) (lf 3227993)) (node (node (lf 3959775243) (lf 16912449614) (lf 3959775243) (lf 3959775243)) (node (lf 52232641372183) (lf 9372063014101892137072) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 990873288056471572) (lf 1859763) (lf 1859763)) (lf 9060139013))))) (node (node (node (node (node (lf 155659) (lf 94567060127788) (lf 155659) (lf 155659)) (node (lf 837764100167843978) (lf 15435874388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122610110882003) (lf 1022407284762116108) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 114359142055956) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 136348502523958) (lf 10403029131) (lf 10403029131)) (node (lf 828761849185206420) (lf 9298122882434240004148) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8523604059) (lf 127558583386144) (lf 8523604059) (lf 8523604059)) (node (lf 14020088513050675347516) (lf 11006148640) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 1144040758250029158) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 1135009369000886330) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 1022435876628267088) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 122057602613296) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 1116987273641623596) (lf 2885984291) (lf 2885984291)) (node (lf 6241689613) (lf 1135026961187029076) (lf 6241689613) (lf 6241689613)) (node (lf 16980517101) (lf 7674539167076483022862) (lf 16980517101) (lf 16980517101)) (lf 3391835))) (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 126459138850916) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061472918) (lf 15234875406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 972859988789952534) (lf 2023543) (lf 2023543))) (node (node (lf 79174434898054) (lf 138547391594574) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524279136281) (lf 9150666023434607001652) (lf 66524279136281) (lf 66524279136281)) (node (lf 14899970264) (lf 124805710315558) (lf 14899970264) (lf 14899970264)) (node (lf 1148555360443678942) (lf 972885277557686304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563877015) (lf 1144052852273938439) (lf 14563877015) (lf 14563877015)) (node (lf 125357748953220) (lf 9298140900131284402234) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835899561) (lf 15570108515) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 14496235580) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 7583965263) (lf 1144052852273938516) (lf 7583965263) (lf 7583965263)) (node (lf 139654084813030) (lf 91268994875406) (lf 139654084813030) (lf 139654084813030)) (lf 3457383))) (node (node (node (lf 1171591) (lf 15436144742) (lf 1171591) (lf 1171591)) (node (lf 1080961228892078224) (lf 963869282075590708) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1117012018962432152) (lf 16845537300) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781975) (lf 8117423158830949711894) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940559) (lf 139646903238740) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550600218) (lf 136347495546934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301))) (node (node (lf 14832328853) (lf 810742496564248620) (lf 14832328853) (lf 14832328853)) (node (lf 5436416071) (lf 131948912214094) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 7231862344203410636812) (lf 909387) (lf 909387)) (node (lf 3375437) (lf 122059750096976) (lf 3375437) (lf 3375437))) (node (node (lf 126455112851590) (lf 12482723894) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107586579) (lf 8486529214475047567450) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587504) (lf 8560289127390813863950) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3391859))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 29140480991253) (lf 1035926877187457076) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 16845553686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 990876586591125530) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161240211) (lf 1135026961925505114) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064065580) (lf 1144034160575987766) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 108203214782563847118798918) (lf 1859644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424547) (lf 114360215797796) (lf 3424547) (lf 3424547))) (node (node (lf 4228128783) (lf 8043618180232095678508) (lf 4228128783) (lf 4228128783)) (node (lf 14564335817) (lf 1144039658134208590) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 8117234003248553295886) (lf 1859755) (lf 1859755)) (lf 3424597)) (node (node (lf 15637749927) (lf 126456320278586) (lf 15637749927) (lf 15637749927)) (node (lf 51132995510293) (lf 9372026978707803340900) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 9932374036) (lf 2007267) (lf 2007267)) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563637493767) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 17046683732) (lf 33538124898317) (lf 33538124898317)) (node (lf 135804250415303) (lf 124803965485068) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 7010456384819777716246) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 138547525812278) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604047) (lf 1022408385884373028) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054703836) (lf 999900278654697504) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677910037) (lf 1135039056553410672) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1026922976333430842) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 16846028880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522869) (lf 108863999754296) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 12249124504285399777292) (lf 1117018059967332436) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16980484269) (lf 747675606019473422) (lf 16980484269) (lf 16980484269)) (lf 3539291))) (node (node (node (lf 106501) (lf 12483354682) (lf 106501) (lf 106501)) (node (lf 1062946280693907596) (lf 131956831289446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865737) (lf 1022407285298987028) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 10066591766) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 119855693643860) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 9372080995515052818484) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 13288128544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 972878684850667668) (lf 102266124582956) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 56630687948871) (lf 9298185936127558189114) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063144) (lf 7674485122781442850828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 120959030493246) (lf 3522875) (lf 3522875))) (node (node (lf 8412490009117514285188) (lf 9298276000423524368428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583965201) (lf 9298140915524447191126) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992464) (lf 990869989521588238) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3359083))) (node (node (node (lf 204807) (lf 16644104312) (lf 204807) (lf 204807)) (node (lf 3959873587) (lf 1135006070465806388) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 1022408384944848918) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 108861718052886) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 936845489248256140) (lf 1026938369496236039) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015911211163) (lf 119852807913526) (lf 105015911211163) (lf 105015911211163)) (node (lf 130307766132901) (lf 1130525564609478712) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 7674674287159932289060) (lf 3195157) (lf 3195157))) (node (node (lf 120956615032972) (lf 9150395803058917769260) (lf 120956615032972) (lf 120956615032972)) (node (lf 5973286981) (lf 981902372551442510) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 101164465455116) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 122060555403356) (lf 3490125) (lf 3490125))) (node (node (lf 3288670247) (lf 14630469686) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 9371972930014716657754) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 675621310113693716) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3539315))) (node (node (node (lf 1384593) (lf 1116991671687872519) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 963869282075836468) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369947) (lf 1044959918455324698) (lf 8389369947) (lf 8389369947)) (node (lf 1121530463204868280) (lf 91269800181786) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10182836929063844724740) (lf 1080989262411497479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8523341883) (lf 1135033558256894006) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 12751495230) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260709) (lf 8560081975002093977638) (lf 3260709) (lf 3260709))) (node (node (lf 4228079639) (lf 9371783753541599313964) (lf 4228079639) (lf 4228079639)) (node (lf 1663051) (lf 1135039055815114830) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 675618013457858574) (lf 1941613) (lf 1941613)) (lf 3408215)) (node (node (lf 12416589993) (lf 139650460008506) (lf 12416589993) (lf 12416589993)) (node (lf 102762974726248130400518164) (lf 9150666050922397696102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023651) (lf 90169885884436) (lf 2023651) (lf 2023651)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 1035922481355735084) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 138552827412566) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211661586583) (lf 15234859020) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852433461) (lf 8191048005539336503318) (lf 7852433461) (lf 7852433461))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 8486529193584326639668) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612375) (lf 1022424878559035428) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 120952453562400) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 1135043453861691397) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 15235481688) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 127555697705016) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 9371909854331165917228) (lf 1351717) (lf 1351717)) (node (lf 61029271347279) (lf 1117019159478976596) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523751535) (lf 882783596853854222) (lf 8523751535) (lf 8523751535)) (lf 3391845))) (node (node (node (lf 1155205) (lf 1106004) (lf 1155205) (lf 1155205)) (node (lf 1369121227708629008) (lf 138554572243056) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12691900403601361141784) (lf 124804502355988) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 7986798679) (lf 91269531746326) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731789) (lf 126452763508820) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 981886979388424246) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 15235072038) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 14496235552) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 119858310889516) (lf 12550627475) (lf 12550627475)) (node (lf 127008023044291) (lf 9298239979323086733370) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052578913616040) (lf 81373255860236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277117) (lf 120959433146436) (lf 3277117) (lf 3277117))) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 131955422724240) (lf 9371972927815693402198) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507192074449) (lf 8191210130727875624974) (lf 132507192074449) (lf 132507192074449)) (lf 3285391))) (node (node (node (lf 598041) (lf 17046757502) (lf 598041) (lf 598041)) (node (lf 12148170915) (lf 7896044232040197341236) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350219) (lf 1130512368188047382) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543863466033208) (lf 118757322850326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659219) (lf 1080981567373705302) (lf 10134659219) (lf 10134659219)) (node (lf 1126002723126591642) (lf 139646433132598) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 134705543946405) (lf 16845832248) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326229) (lf 936838887815741476) (lf 3326229) (lf 3326229))) (node (node (lf 14765162636) (lf 981879282806997036) (lf 14765162636) (lf 14765162636)) (node (lf 7047159881) (lf 1117010363385823310) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 114358605185036) (lf 2056429) (lf 2056429)) (lf 3490127)) (node (node (lf 3825541157) (lf 16643981366) (lf 3825541157) (lf 3825541157)) (node (lf 51133264076883) (lf 9298239996915272777818) (lf 51133264076883) (lf 51133264076883)) (node (lf 974947) (lf 82473304375316) (lf 974947) (lf 974947)) (lf 3424633))) (node (node (node (lf 1646761) (lf 1144013269854748679) (lf 1646761) (lf 1646761)) (node (lf 93091568025196665124454420) (lf 1080962874132299828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16980353243) (lf 124805710135328) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 8191210137324945391642) (lf 1007707) (lf 1007707))) (node (node (lf 12147925139) (lf 1135032458745249797) (lf 12147925139) (lf 12147925139)) (node (lf 12819308721) (lf 1135043453861691446) (lf 12819308721) (lf 12819308721)) (node (lf 8781695141208057757862) (lf 16845930564) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 118758396592166) (lf 3227943) (lf 3227943))) (node (node (lf 6375858203) (lf 1035922479140945964) (lf 6375858203) (lf 6375858203)) (node (lf 6107521091) (lf 1144052852273938510) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 7674521152677973508110) (lf 7584194605) (lf 7584194605)) (lf 3539287)) (node (node (lf 3020251171) (lf 15435874382) (lf 3020251171) (lf 3020251171)) (node (lf 65427317923927) (lf 9372063008604333998182) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056403) (lf 882786895388966932) (lf 2056403) (lf 2056403)) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 1144008872278605868) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 131956025983066) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 1022401787338113038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 82467398877206) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988683) (lf 1144016568860000314) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730988573316399126) (lf 9371972909123995729972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967054545) (lf 15235055652) (lf 14967054545) (lf 14967054545)) (node (lf 14093884496544365527102) (lf 999903577189629984) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972959257) (lf 1144050653720461432) (lf 5972959257) (lf 5972959257)) (node (lf 125907571876035) (lf 9371909862027747311674) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803301) (lf 14764761180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227961) (lf 972885277557686332) (lf 3227961) (lf 3227961))) (node (node (lf 88255274378863047984037892) (lf 9150566939844758159404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364581849158054887438) (lf 1135039055815114836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 1044913185855111182) (lf 8523735119) (lf 8523735119)) (lf 3539301))) (node (node (node (lf 122887) (lf 14630469639) (lf 122887) (lf 122887)) (node (lf 11879686289) (lf 139654889193596) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 1022435872601735188) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 972859988790181910) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 136347495596039) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 5637783606) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1044959919931719728) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 15570108448) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 139649520484396) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575462789254) (lf 9372080998813587701818) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893003) (lf 76969840738316) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 118760544075846) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 131953475846196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704933443) (lf 9298239994716249522262) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856689) (lf 108861181181966) (lf 132507057856689) (lf 132507057856689)) (lf 3457393))) (node (node (node (lf 1253511) (lf 98961684070405) (lf 1253511) (lf 1253511)) (node (lf 837768498751226002) (lf 9297996781644673400884) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029675210) (lf 1130525562327777302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 127553416003606) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10403111059) (lf 1026940570868416602) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 1144031961552699446) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 124808529051708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 7674728330355460833316) (lf 3178785) (lf 3178785))) (node (node (lf 6375612443) (lf 1144008871808253996) (lf 6375612443) (lf 6375612443)) (node (lf 15638012103) (lf 1117012562409111630) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 5534689832924518449166) (lf 2056431) (lf 2056431)) (lf 3260753)) (node (node (lf 7046897705) (lf 12482936890) (lf 7046897705) (lf 7046897705)) (node (lf 46734814781461) (lf 9372081016405773746266) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 936830091722489876) (lf 811059) (lf 811059)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 119855827861558) (lf 1812045835) (lf 1812045835)) (node (lf 101716973625493) (lf 8043744285419708792884) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 15234203680) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056411) (lf 122056126218266) (lf 2056411) (lf 2056411))) (node (node (lf 3691175955) (lf 1144039658738401380) (lf 3691175955) (lf 3691175955)) (node (lf 1556656) (lf 963872580610670650) (lf 1556656) (lf 1556656)) (node (lf 62129454243941) (lf 1022439174492110918) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457325) (lf 107763951239216) (lf 3457325) (lf 3457325))) (node (node (lf 6375858191) (lf 963864884029325356) (lf 6375858191) (lf 6375858191)) (node (lf 6241787979) (lf 1144031961552699476) (lf 6241787979) (lf 6241787979)) (node (lf 1024109) (lf 82472901722126) (lf 1024109) (lf 1024109)) (lf 3277145)) (node (node (lf 11611234467) (lf 17046683726) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151174) (lf 9372081028500401651824) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 1044916484390223892) (lf 1728691) (lf 1728691)) (lf 138547525812229))))))
set_option maxRecDepth 524288 in
private def p27082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eac02684f51132241240bc817113700ec01e8d2b1942130c67b486785be0b744024817819a17942f6866903de411433e85f50abe1a0403c8fab003a013427a82b704820bdc43388991136241c4368883102e066c16e82ed1da922666958cb909ca341240ac8970bea17b42af85e5208e205428f85c70b8a136433484db03de033401e8079003a219e0f782b7048206b240ac8970abe205443381ef0a56171a44bc5ed0abe179429485c510d70d9c3334867902a411c43589a50d0233a4122886690d7205482385690abe1a042e588f919d2219c065822f056e21ac4b48a5a90d70b744a64867856e21ac7ca889705ba219a435c89905ba21aa47cc8f911f640fe1da8078902b411c2f685e50cd214ac2948814934b23e447d9030902b33a481f881505b60b7454e89a4a07f1a0481f8302902b17e42b485e5129a0a2c01c881511f6412240ac2df00722a7440a9049a0620c0a54ec241060525364358a9d10ce0b7c03c9031129a028411750478bf217b434085e5208a147c67482bb0cd6335c095828b188e09ac54e8a5b06060b7c120894ca08b17b42f28667025a19a24b4c2e112d1410e639815918cd41063b283eaa07f226444b9030a07b1bac35e46c18d8203c43db86d29f7301647dc877e8ebb1afc3e8875c8ddb1f44376503b91fa23fc03c5039818e01e281bc12d00f140d621d8422a067120c5ac5031848a090c03c502f9ec2183c29f8684858f0b1c3978454a05b19dc12781351eee113c397c72f0e761e3a815c67d0c86169435450298cf20bb47fe50158c764052168c2d10d511dc63ec8770a04f1e4c3ab5025825a07bc811c0cd00f1408639d872e8f4f1f043d34fc98cf20bb47e4501f8cf2093c17582c28d371fbc39286750d36176c161501d9f121f8280dc32f1a05406609f8f628ea31fc43a850178c62166c34c45658aca17ec232501582020a7a7f6c32f09cd3d5e06280a68d23161c3484f5586ca01e216bc6811eaa0b5c7ab825b04ba3fb2809cfb900b13d56340856b040608147aa50118dc61c7e3e8871e8e471e44391500f87861002806c4ed0a65402e2cb86b885a317cc16850098b2e1a62803c7b30aa13fee2d186a68d2711cc34985e908bd3fae32286a69fcb0cbc7a147e38d0217fc12d825d1fd6119a16cc68108ea04fc23184610ad617fc16c46b58d6a1f8a7ebc3a70b691e1e33b83730afe3f5a35cc6770f0e1ae47f247859ff61dc235cc7850d321ae42e887e10d0940163f887849fcb19dc228844f0a8e3f9234fc6750d3d0506340820502820b5a801c59f0d3d40062d186ac9fff183c53c4ffd8c6a1a723c3c6730fde1fcc35c86b50fc21e1c228844f0a7e174c342442781be043216ac68105a9108621385f108413fee3ec87f49ff319d43428fd31fef19d4318859b0d351a362bf860f0d193fd60f381e109b5070e25c84bd03851ebe35c87af0aa11e3634585510fc21fc43d746b78d6e1e327f9c68105ad3fc62bf846f1efb120c33a8ff10d0a1f8435c87850fde3df27f8c48306ea167c33a85d10ba61a647c2844c9fdf1f943c34fed86f63fae1bc802c9fd30e9c1c64fe78d323e167c287869fcb176434c4fe3897612f40164fe18c66122434c4fdf8fd21d363e0874c9fbb16c47edc7e30fca1eea7ecc3bd08d611327ebc7f30d6a1e1c3f786b90fc211bc34285d308993f5633a869a9fa73f043f74fd18fb21e927e7c5630aa608aa7e6c5630abe0b423b9c7a70f821dca7e5c5510f161f043d94fc9849e0b0a7e3c12702091a6633a86989f8b12c430984ff0ae20c6c2624fc38f0a3f063f887e0820f02ac054802100da041a7dfc0d701f53ef602581c09f770abc02c87211f731edc3604fb786120cea148c03b03c2062c0d84287850e17ac1484fb58096078c0e040dd8796118206dc0dd01b618027d9c25505a1102e1ad83b6880f101c20586009f6300e409480789f4b13b41af8fa49f5f12e4277856c9f5b062c0d74ead809a3eb2752c1e303c208aa751cea3068e0d147524ea39d5a0d347514fad861e0ce27d2c04b1f493eae02581e500f10006004800103ae06727d4c45d0ad93e9e3ef87029f4b0714015833c9f4701341af80789f433afc2d68eb29f3f12e433e86430c011bae3ef86ea9f3b0784025818b0389071e02581e3038d1d0e3ee87429f3719cc3968451058a1e142ea86b90fc21a2a396c6730e4a1cb435c86b70fc21e3422784510ba614fc3454f998cf6162c30f86909f2f19ec23c86190d253e5615c82bb00f13e4e33a863505e21a827c8c36900f13e3e7c6868b0fc21ae439287c5058615342f04f8d8a7615042f082c31f171f243ec87289f131fc43924f878cea093c31a82cb1eda1a6a7c2c6b50fe514be29784669ec71a047b14f838b1e08ba7b4c4af0c2a15f47b44f8184aa0a3a7bfc4b709b13df633a859f06ea1a642ec844c9ef70adc1454f7986c6199a7bbc13505953dd630c8f738cf61a4a7b8c6110b020b843434f6f8cea1a7434f85d10a721a1a7b6c7f30e4f1f943934f6b8cf61a427b4c19b09913d9e34082d09ecb19d43c287870d721ad43f087f30d0a14e434c4f6384020b523d8c5510fe61f943d84f618cee0ef4236844c9ebf0c241ac861b06453d7633b8135058d3d6e3f887ee9eb31adc3fc4f5788ca17fc16b4f5588ca14be1e883d3005914b629680770a5d) (q (ReplayFast.packedGroup 6 0x157a76dc67d20011a4633d86909dab19f47fd4ecd8cfa3faa0f0c1e11f793b0625b8ff49ccf00e47df4e63809a3eda213c049084d38ce2cf8fe081bb19fc06e4e238d023eca6cbc1e11f5934ae0f38fa4838b012c0e241c98096072219ec04d06790d0602683408677013419d4339809a0ce219fc04d067d1aae33e86aa8d5319f435446ad8cfa1ab2353c67d0d4d1abe33e86ae835f00ec0d744638cfe118a230c67f08c1119e33f846688bf19fc22f44658cfe11920cac4bd03290c5625d83148157011c05544fb897213ea084c04902110436024810c8217012408540a9808e02a2053c047014d028e01b80a281f700e407d41058092041226dc4b709b5137e25b84de89f312e427c44f7897213da27ac4b909e913ce25c84f2835b00ec0d641b5807606d20d8c03b036106ce01d81b2864300f41904325807a0c92191c03d06450c9e01e832685a71a041694cf78ce63dc226ec4b709b9138625b84e08d2b19ec34a468f8cf61a3a64cc0471931319e3398c6690b719cc42d472580761c922b4c5850ad1159633f85648387012c0e14ce9807a3d7a396c2df026a1cb47ae46b18d62003a052c15b1b510246052808f012215b2667c05901de1b3c35e4cc99cde3a2c0ad8da69967372c0ad8e809957159c10282030c0232861e683cf005910de08d8035086d1d5e0ab8151010e028a1d0c6750b3e0e843508f590ead32660638091014d319e33b8679164d240e30d851f0ccd21f6167856c843715f40cd821a90b719dc33a8bde90730134210466f8c6218cc5dd44d98c363de426c466d8cda178c33747ef8cc2197c09747ed895a1e6e221887c8e4b018400e81b08e1b365c711816d1cc51c267338e2902da366a0e0cf5b0f29016e01c803b102a209401e85691086157c428805b0e1207040cd8c51105a215417788388e13209401e8569108621442af805b0e1220a40e0824b05d219cc0cd882d03f20b0c39287f118ce20d2384c0370076229c433885b05c2202234dc6730d35070601b803b114e200202dc903007600dc62b803d0ad21c2462888290fde200442a8825108616040cd824b0c2218d402d8069002a070401d88390e1a09c414a8ec68e1b12bc339870d0e1e1f0439d879b0fda1f3c264868b0bc20f7441a483980763b72384c03b006e315c41487090fdf200417088248e1300f42b4884300d2005402d8067007600dc62b81c10ce20bcc42a8013020a2004412819b108a092c31a82e90076166c38486411072040471947098c1a15e4257867319421c243f887c50fde178435083b908f6123464c4709895e1e5438484c704e213f415086689943183425786730bd220d463387f10f8a1fbc2f086a1077611ec64cd0351071319e3068579095e19cc3ca87090fc2132413b83e70d15317e30685790d0f19cc3434671897219c262bc241040208b2628c63d0ea530e67668e33052e3b0237fc7c10dfd304e1ba8f60920700e401d861d1f011a2633986888ce3146c31f8670916f066c76d469b8d0e3f0434d47558f821d52457c47f0d31116601c8037002600440ab814d08b2050a21bc3e5086d1026204860084bf097c30048a7848208ca44dc0390076205244bc03900763e0244ac79b0f821c3237ec7990fb21bf240ac2b7050d20162b185ca8f673e2c2f047a5839a32d23c6c31b1dc91d4e2d186a88ce3168427a45f98c8210ec3334569896e15a22fac7a50fb21d4a2b4c61b0a3e13622afc55f006e00ec2fa88150ad220142e1822d0a3612bc33f867d0ce21a042bd85f911ca249444e890310320dcc0fc859b0aa21ecc3e0878b114e230c2418fd88bf315ec27e84af0cfe19f433886810c1a17e43c6487f8f821e6a402c55f006e00f443f478d912a203446388b7115e0b7c0fc859b06e611bc3c645f98c1a15e401c8037007600f425786710bf2179418d8471098a304c61c8c990f321f643f3868b042e09bc147880490ff343c67b838318311afe3e886bf00b11d761d8875d00b121ee02c903d03391dee3cc87d90fcd17b609280788abf20542fa877b10f6157c2e588970bda179412290311f2a111433546d98fba1b6243ec44500f121ee28d84fd095e011c026887b0cca21f444d887e8f8f1f943e385e09137343c6828395185121fe2fb8049009a17b421288a11a320fec682487d8092319a43dc0490cfe19f42f685e50cd621ec633887d052e335a43ec04b197121ee215889310fe220c43d859b090610ec43e83c3065e226a466cc67052e32e23bdc5f5112e0ed42f685e5119a19ac3bd8f948d831b0402c477b9a3217dc2f68049009a319c682842507f620ea21bc43701e21dec367c7df0d9d1b163628fa7047130964a882dd12dd10de1a78436983b016404e88990d791df63be87d114b71b8c0c048cd876a19942958445093e10ec4d28fa30092011c4668c5f183a315c1cd8832919b309462888cd14b6333a466c3fd1199314652d8cc8919b19fc33e88a111ba120c4664c258096011c0248c2518a232ac65983fd0736228252dc29710552696222903e92d3120c535494d849a093c52747158fb21c52482c6150f931f643e485e091f31f443be4817902e2f7c5bb847d1789226e31b83ff0ee6139a44cc7df0d89205e40b847f2065205e5d7848916c117d640a88970bea17b42af85e50b8e1714334904503de033440b889b00f2) (ReplayFast.packedGroup 6 0x40ac2d284fb05d2405285ac24f2169403e33990db0c22434a3d4c7710ece11a44ea82f321520bf417f902b03de403c86982b704aa388c85c82d30ab608041018147048e0a3c03881af0f523dfc18b8a09146a284c86ec42d07d1403e339824b0c22430c5174b358f9a2cd45888b19020210b48074bbd8c7618bc5de50db97721f345818b1921a22cca86cc57f0f95435e30e82b70cd543562b18e22a1a72ee45348a8515424346080832f08092ee631c863b1771433e0918104a19b09547f950cb8f1e1adc81087f90f8215247c9504b877a18d41258617218e412c22650c98356136a825c5470a96412c7c950c78c6a1e2435b87c90ff2150c7c950c585c21a2a861c4b10c721f22655c6810c82187415b825519560a2c0a38ff2a183095416950bf83f20b7c80f50bd8f22195a3e6c135049e1f3285dc10d084e038416950b98c0a183c5ce50b78d7a1f8280ac1b720291f6633b8a09145e183c1de84b10c721f6285ac24b14b94126080900e8f9b1f34227854d20913dee30e8f7aa16715ac11750b187860ef45bd50af820218ec80750ad824e042a855c5530ab60b42854c5e30bd63f3435450a79f861142852c2031ecd428e12a828aa1431b3c35d509f835642762c684e0a1370bcc84650998cae1e44394509787760fa284ac2011ecd424e35b87f90d393d9631486051ec942463f986b50d09423e2bc860d0d0942361008e228db30ef436c508b88ea129a844c30d0641421e32185a50d4d3d967b2844d0a7e151c3428fd30d31420e30b87c88db3183c23686d91eca11343f99082a10b0adc33447858f0a1002841c5470d31420627e8666a0ff0c6c2bd861307760fa43b4876510fe1db426283ff20fb13f419484f2a0e3080409f8ff29d8313cc27c85531d8241c283dcfd30d0d41e60c781aca0ef04fc16b50758ed61faa839c63f0a2e199c334842b05720ffc19484f309f2154c838cfbd0316136a837c24d05ba41aa836c309067141ae343901d0589413e18d83e907121d343b4502d8c0a18b4816842d1ec20ca43c4904f09e541a630383c3085a411a833c5a50c860d741b584f2a0cb056472550638292033a830ceb31d5e0e546d0505f83ce3ef282ec7eb0d09416e7f7844c894711e425150598b16187c347505786ba0d7c3335017a02e41563f986b520a7183c828c4711f6d413e3c884fd0ca5149675b8eaf07f638ba26cc52509b1413633a82ef049a1a84825c7c70fe5412635b86e6a08f0c6c7af50458d6a1f5281ec0df206b0494082503383e614c2813c6070a0219527fac2011fe51ea60f985348f471e443c447759fea1dba1d1c37507861e8c3d48fef204e1dd422a83a302da1012817cfef1ec140b61e1842d1ec20ffc803c7710f111c1e3838058a0071f2c2285001811a02aa7fecebf1d6e194474849a58af626927afc46b1ebe1e827fdc7f31feb3fbc3d047cb9f861a2a36ccfef0d6a1f2a359c1030db21aca7f6c08d0cf53fae04680a69fc318f43534fbf8c3e162c7df4fd9849a0b2a7e3c4c51f830fa43b5879c9f7f11dc3474fb78afe1a127d9c6050afe11bc7d58fc30d093eb606380a89f570f0c2378fa786e611327d2c47508bd3e3e6d081631afd3e360f481b49f1707c42984f87877a3dde1ba844c9ee308fc11d80789ebf0fa47aec7670f113cfe01481049def037c08243cf8842107c1e7810498af12441e5845e934b0c6c26248a78af21a2a3f8c1f10a691f9606280a88fbf3bdc2728f3e8fbb0c2419e47d98f921e2422747d7885a194a3d0c3730f410b1e33c82c68fa319cc7c7472d83f21cb2048c04701211f3e1d989a48f9b0bac81647cb8ce640ba297c67f0a5d14f629e8f8c89b312dc26c47c58c6e3fb2349c67f0d250b4633e82d08f8319e47bb47bf85da3e1a3dbc589114d1ed62c48c56820f012408347ab8cea3ff23d0c6771fb1131625784c481df00c407744e78962139a0cfc033033d068601981a0833b00cc0ce431d806a0c7204ec02f0139040e020810281e700c407941bd808606f20dfc043037d06ee02181ba81eb00c407a41a38066068a078c03101e10cce022833286630114198469d8cea1a72274c4b109d11d263f287488f2f1f943cb46bd8fe21af23c9c7f10f411db63f8876c8e231fc438847418f6e1d02377c7b70ddd1b263db86c88e0b1edc382475f8f6e1d7a007c7d1001d1d163e887aa8def1f4437b46dd8fa21b72368c7d10da11cee3e887448e331cec38c470f8e761c3a380c73b0e011dd63c987748ed71e4c3b5474f8f261d3a3d6c7c1200d1e663e087be83131f640c447918fb21f5a385c7d90e151d9e3ec87668f071f643cc47398e721e0a3b0c7390ec11d8e3c887ac8e0f1e4438346f98f221be2378c7910de11cfe3ef873e8e671f7c39943c98fba0f22358c7dd0d611bd63ee86f48bc31f3c2f046e78f9a1782361c7cb0bc11af63e285e08aa31ed42a843c98ec60f220c4c6e70311016636180588d771af402c46b38d760162007c6b3001d3d6618d857b0c260e3c04c8231032e13227abc67520050b0e33c82c2859719e416542c58cf20b12164c67905911a1633986848d1719cc34546a18cea1a82228c67708a1115633b8454889b19dc226444f8cee113a229c67708a5131e25784c6899312bc2644ee580923f1a628c67d18a11d4e33e87528cf7011c7ab455f8cf6))) (q (q (ReplayFast.packedGroup 6 0x369c27785e30c3a33a430d90a51b7636941f284c3116510760228dbf0086369c6958dcb082e049c1ae8109088e035c30e8ce90cc6186c6b48dbb1b5a0a446d2826d098621a220bc0431b4e01146df8c29184e105c093841106ba0424014915d09e20cf220bc0431b4e01146df8c29184e1f7420b841d0c0245740c984ed038a01cc08244ed808a36fc20c8dc9184e30a420e915d1b86010c6d384ed238e421c6e588a50ca240d46d648a59242123c45247dd8086369c0228dbf0fba13c46138c292397457408647dd9b86010c6d380451b7e1f746dd91cb1f3a34ac6d284df1b96130c45988cf085a23ca8e5cd2b2396049433651cb821234ac013866d239307940e251c789da13c43334e678246399a8e2c18b035942960d8829103da13d212dc25b2149417e27d905f09e5470e27081ed1efd45c63039170a38318f48d651bf8b8216ec2b647e38bfe1f8a297c56b0406081429751bd85e63b6a8c5c31b231546ee12085c6a37318d47ea5167a2ce1f4a8dbc1eb036946d62c390e8a1b33eac23790d8a36746cc3368443088a173e81885cd8b9e154c2e651b3876a127c1d98f950cd91f1625887c4a36305e46c951af8d0a3f0c7bb51ad85e61aa28d5c685208a194a82ec6b70ae641728d4c4e70ca60ca4215841ea34f049408547938f261f828d2c2f320951f8e233837b0fc522be31988ae94b71afc52d51a38b1a08ba8d0c5050ca53df62368f7c8ff740843fd8fd4a33f124406e519da2de194a8cdc25901b60a3a8cccfd50a920b0a1edc70b0f221f2413983db0cad465e32a87910f7946561c483a50b89464e28a85a10b8946462d18ecca31f44647ea518d90fe1e2a8c5c4c5071246263a7879c9ef30c9c1b28f7884c7098c35e518789261a9a8c2c1ed0369460e1b28326a3030d94191517f8baa17442e986030e2a1dc414e8401054210ac33547c38e9e1f0a8bec1f9058545ee27e82350b6145e60f68530a2d345a43fb51778922107a8bac1ab0b1a08aa3cbc7970f7544ae89587f4a2e71414263916f0ca945c628284c4a2df1e5c3ea516d9eb63f5207bc25901ee0a2a8b5c0f91ee145a63cc85b0a2cf3d6c34c51658c220b7434350c98b1a43228b1c60f0d094586295805b00f1196e32f865b0c01457e084915d81c603843004a698a6229a429b515b84b6080c7f9515981de0ab439186d4a2af163426d5155824a079415e5153816e00bc02080d10d8116de2de85b70ad9454625085ca9e9b188c27047df8fbe3d328a7c35f067d3d4e2d68f529fbb15cc7ee514d86961afa8a5c5590ad608aa293c3270642111c00f85270f3544b6061912ca2931354191514781ca18028a2c18f0361450e26981b0a283135429b513f81de001c04e513d8cca0af289dc6ed22731b1c04e4085810a030c05351378bae177c89acfd522673db4161513183d206c27eecfdd0d093d5601e8f54a25f1354193512d810a028a895c7910ca929e630986150c0e29e2894c3c307762e1a893c5391fa94496317862d15b9448e35e87d2a243093c3e845db8bb60b0a6f4c031006a00cc6f4511f8b02183c343511d8c12182c53e511ba08a1a223eec3590fb944663c887f4a22f06140ce5115844606ba202c4750809436e2f58ff28db703bc36786da880b436c23c840517ad444e0b68d94a223188412a8f6b221f156c7f9510d8496430a16ac2f305a9442e1dd90d285ab0b4c16a85f30ac61aa2884c57b21c1441e1b9838ea20b037c084510384960a72880c2a121ff040414e50818856420287ec6291fa5436e23c90daa1db1e3c35b90210ff243b287dc58f1ed543e687989d4a1ef0dac29b50f58336185426350f385e21eaa878c24b0f9143be2a782caa1db0bbc34f869d0a92176c16550db8892436a855c2f3215242ac7b550eb8c561f22874c6211ed5439e2a0868aa1cb04d416450e3833609c2870c31b0991437e0d5828ea197093c17590caa1b728dc202c405143d3f4e3428fd30d39435615b90c585ea0bf2839c03b00720a1a5f7cbbd13a910164ea8405177b0bc431a87870d392dbe21d8b6e9667188c7bf47d98a9611323e6c6110b024312202ca39080a2fbc839846913aa421c85a8bbd0f9a04d43ec47cd96662c4431c83bd0f9941ce20282f31f9b1aac35685f31f99412e31e86aa97df10148259073210e11a44ea8bef2172436c3e6c6730f9a27a25f7c6390c5e2fba839c2f321aa1ab2825c40508d2275459a9087085610ec5dc90b11f4e1e243b89049142529a631f84fa880b10145348498a01f186c8394bbd8c22183c53b4a69880a11a44ea8a6917b22f5c5ae87a90fe61ad45c1860f1f6d2dbe32090d694d3101423489d514d22ffc5b787a90fe63fbc7c38b9e94d3101442d849b08d22754534900f0f0e2ef2807cff1147129a61b989d50c82435c8078b7114d2412c5a3500fa01e436e1de8a08a01f190486b89d5089a1adc3f587f90f522aac3088fb6977b2ef45b882f10d392ef631a862f17f91ea62cf8f92880b126c23489d5092a1ea45eb8bbf16de040431d83c306ea11343c487150ee21014194832f17e2190c81585a509f60ba417981b7166e093c14f47a98f52287a59ac63d21ad1ea623490b106e611343c487710e2a42c4339846913aa1ea48078bbd21722cd2869c101202b10b4200500f8c7a435c8078a13020218ec2028329216a) (ReplayFast.packedGroup 6 0x490623a9076a47f18542829236a0070dcc2379002a47b1a547b985530bc61aa291dc47309261a4e34a85590d25465e8cb85b0a0f741ec7ea503f876640fa8bec24d05b645f291cc24114112e2e2828b8aa46f0a8c3178654a44b07c49124003822e000a8b0c52922c1149e1b185268f6319d43d850918ae6424291ac573246906fe0e981be811704a40454ea58aaa3a928acc11922b10e8e24283a2a1a718ec86950c78cea431a3fdc6350ff5425e3079096a2a704448a951378a8644da885c63b22153d7e1de8f5ea08f184c8234ff78b4a3fda8dcc597237148760f8921ca42f046490b432386c20c8a8fdc1ef23f5450608c91409f7307347dc423d8b1208f2202c47b0809432e24390caa04f18ac8134189896a06228efc1ed23bd482e1b4920aa28707b48a1427b83d609ea8e6c123239944fe0f6913ea27b07cc89e5117839a445a8b8c57122e11f162ce87c4a32716148c9511583d244523d4c48f0f5113be0f181c4800b00fc002435986b213ba84fc623213d157e2ab855e83c3062c0f04e6386b2398a6cbc03b1b2d1fee17687fb1f913fde321905e8f6312c43d88ff69b5705840b28daaa12342448dc520984b2482291ad07b237113c608d84f0a46718f476a5231a3ae13ca168c2f305a144d639782c88a7314e42a09134a06f07bc81b522f83d206b2916c3690b8648ae0f88536a4530d9c223522786b60cfa912d0310a69477e1b291dea447010408a86bea44306b459981ae833f06140cf521f8c36136a90ec5bf044a091a90dc0c71fd544be1b2912ea433048435f521784da03d290ac5a9076d0c8e01e80cb00f2007c19152138196028a7c8c1f11f21484604a80930ad9483e0b48d6ea41b03340f885c3048d482e2e187f0a413095c0165207805606ba902c57f06e611bc1c45203827604dc7f14091818a024284bc471212d48061b88388a3ff12ec25c85fb0bde107c8fec35b067547ee0f58228a3f312c42ca87aea3ef3dcc30c8621138147d612a8f7aa3e7146c33651f1834e06528f7c4bb096e0c8a071c0e3220a11928f6c3cb092e117a8f5c5e30be60a2a8f4d0130efe10d28f3c0bf14b5451e0739146a3cb00d41a69012a3c70d7403c51e186d216342de853684670d9419042298452156c11951df89aa14ca89ec12d227947761ad8338a3b704b4332836b088d47661af8338a3af0c241ac832086630d1c19851d583e601e28e9c51f0b0a171a8e8c35d0671473e3708180a39b035c084514d808a45328e3c013003601e261dc011003201e2140c28104f21802141c899187509ee13c81b0811703ec13d82830c010226044808b0ad903c620691c4800700c40c086e10dc61b3c35f800301e145261b291488d8300c436051c5824e44128aac0cb0116028a8a0c0d304da03ba89fc36522811c8e02c8723055906fe021834b09ca016437c81bea263034c08d83e309e313c407840e3882a038c08450c981be3b92852c1cd030a06827c8c0cd1f2141b61b483b6a0af00d41a79012a01b0fec6304c93985e324c661826f18693f1e2d68c82985b30b408d8c849a13163c67fc5e71ed52e2e2818b8a99e709ac08c80ee998f1e643c54a9989722a6418d8cc695331414280831b17292a5e25b84b9152e2a6c2818a989887310c679834d1a111e9667f87a519393ee61379116987f047c08b8c3e9d4b159c25c84bd1d4a0712695d0130ca21c841584d11816e30de03f809c954f12dc25e913095472a9c5514c2f9a2230dc1348c2e9a2309ac1368c9499ff07640e98c8e99e300d40198c9698870d541a88cf090f7061443d4c3398661aea60ac0b7017e3052620c6bf0d761b1c61dc6cf227d30ce36780f496d32da462047dd84fe1f72611c043007e308a618cc31197e073c65a4c3183ba074c6514b698972310c61e8c33186216b461d839309ca2da221bc0d3086d332e3d6872b0591331e25b84b9173a2e5e5c784ff172d2a9e27f8aa68fbb12dc25e87dc981b332c6638383181933a6022804118a931766948d170ca23352490c54f08a523ce25b84bd03da06c245fc57b06363f1a459ccf507ca345a11ec23d03e6171a452c4b70972018c03085308e0f1c1c11b486f87764132435c5ef0bce0da443548698bde179c82b47dd83d606c2330ccff1a220fec62e44ed896e12e426bc07500e614c2268c13d027200b220ec5970c523f5220bc6232191001602080051afd0a467dc8432850b0a448e280f38b1a3dfa027c35d088d001620b80451b7e10742088dc309da0a146b480051b7633a418484ef0c46134426b8dca800b0a146b480451b7e10742088dc307e2105c0218da707ca013c4308005097e0a446d284c304da372c6d6866122a9013e1f283f10006013c029826101e613c636b873908650a1627680451b7e10742088dc3082e010c6d38e67050a0a0c30e86231b4a36b42778dbb09e2372c0f3900c89e3194426188f289df0c2419144ed808a36fc20e841108320d6c2554005800a013c0298433063a1d043bf441d883a01d4085441d883a370c0228dbf0086369c6958dcb09da042409181251ad236b43368651117e0f948368dba89db105c0228dbf0052009c06b833d1ad213b426b8623064636ec1f288bf116619442618dad0502369226bc4170086369c8aa8dad0ca222fc43783e504da36ec6d284d7064513b60228dbf0086)) (q (ReplayFast.packedGroup 6 0x4022973c60907764b9a96ec4b90a5a34a2964c3bb25b90fbe3c887670c120fbc9648652a64f0bbc8be50418c120eec21686bd20814c9624386e8a6471f243c4844c9ebb0fac7ae844ca643141425786290cea18243fb87f510fe1e4495f87c8a1c315ec87089a5032e13f47e785c6a63f161c34a531d85923e243ca4fcb8fe61c9c8be4e2d9f9638b298dc5150b8d4c6612082fea62f1fcc35a9050a62b158c11751278b0a3dfa1bdd1270d0904f609e837b08cd4c4e2cf848f0d314c462c4822e87ff18b421683bb0ee21e441ff907d0fad0f5e3c886090c56140c87583d70ca5447e16f911ea1cb3e24872530f82a2055c0438142a61b02140a6530b8bce12dc6cb8288a6131fd43d54f2da3da15849764f0d9e4e3cb43288f0ca60f125c8c841a989c206a2982cf730bd217ac09f84771fe64c0e2b58464a60300ec01c828ea5ff4ad4394523185420c6c30487830ece43844d281970ca20a1c07583eea1db3fec34e46af8be61aba7f3c7eb1f6d094e2d082528f471e8c3d046e99fce1e82129c51524623dfa128c25304a21ac4374819c889f04d424390ed089d46562bd831b06e6168c2c38ed508f61e843c5887f0e9a269427e9194a5fb120c7c352fb9fde1f622f0c6750bc1177e33c87270bbd45b68b687e09f0b3e147bb51998e5246622f0d1370bc21f2481091998fea466289bc54d226d4be66d981691d354bde31486d9890e1b621e6c42308420f3419d52f5827e4302979c645092e1aaa978ceb71b86058472b52ef88f6421a976c4971d99177e2ef87c69d3b36d472381611d394bae1b08326a5d304d475d44f38b4a13ca973c62d22461f5a972c363064d4b8e09a84c4998f15d466387e289c300f401d84e0835306a4119528f82e20a72823c22902960a1a74ac3bd208d331e6638bf09d270eec9474d3f9a7e3a541c18e92a02b0eec80a52e1827e054a96fc4b10b3a0dd43d650eb896243aa96ec42d0fae4b241f452db8ece183c33984af134a0c6c3e4864d07d14b6628a8416a5af3f0c84747d1849e183c3e852d58c1e19cc1dd92928bbf15342ef82c28fa30eec3e852d3874a1292968c075076d4b3e01b8039029d49a62369268a387186c8e152cd86aa1afa965c31b240143fe31d90fea59313f418b8f7ea58f18fc27952a186364a8294fc4a502a210ac94f52c586e21eb2961c3d70cad4b061c984e68fa318ec3e852bf8ca60f648b852bd8096013427d52bb89ba210a890c62f22414ae623692b68d134ad43f38688a56f12147c34e2d877a38b295ac62f04960f6a959c13f24a54ac675d815f0f4113a62ca85030c5613a226ec58d09b94abe23a813f233d4ab61d780b70b6a151c1c652ab81a603ba954c031006a0fb2953c5030c561952952c1351fad4a4e258929284bf00a4015825ea5470e9c90052a187da441c0758099029916ae18d8613095e0dcc235857510fe1d343d689a50b560e2294fc0eb07d53ad61f28eb4a31346248835265895e4992373c3e90ed61b9a94ed12324e1441e23591068faf18243eb52718c1249c286ec3bb21b94a6e2cc9294a5330c6c8b847d78c5a1f5a94bc07500e614da94ac3a70b5d1e5e2cc85050ae20c6c1d391710f2e16ba0aac09901d6055289ad1351d75114e39484530a961f22949c6370f91065612b8194a523169432184f4a51f10b41f5528d81b203ea945c6790f121e3c3e490210a9a0b2a1edc60907b54a0e1b183209d7711ac94143a3865e0e8c3e24e2d86ea114a6cfcebb1b3e05ec716419583fe065293cc4b70b1a427c93c927ca51302140a95263a4c6050a943c03b006e08a27a6c14301b2055a119cf4d0466136a80ac62d202949f684f8233082d483e0148142a1e3451c0a150df8c46437a74cc229028a0a1a747c46b24f9390e31790f09c7703240514de5828a08c26d8c5830f5936ae0a2827f0451364e6c98e1f02f63a626c8cd91241e390a6c8c16502c236c26b6cd6d1d1e38740bd8d909adb36ac71d81691ad9350e6e78de502f6358a69ccd431a5a05ec69c4fd7877a12141ba845497e316647eb47e3890a1e82297c52f0fc63fca5f2cbfb17ca14045f84bf58a0a2fd293ec613063649f4941c3bd25054a1643f874d1eb145ce2b89172a5070dcc22944c588d61312940c7970b6149fe35e8794a4fb4634264527ba06a041407c828aa4f30c2c2b6527786160c92262c6130ae214141de831b06e613148c68452a4eb18fc27a4e4182ae03243ab4daf9b5e3a5c0b08e40835306a4016527386160c82938c62d085a195a937c12b01f50cde0268337005949b603b84468213049c0845255a4aa117a935c50317c549a61de845286270c4c1ea526796e22f6423e8bc0a4cb49843ea5263804a0f52930c677077a1f1a8e1c4e1238606b282dc8af078611fc82d87f2a4bf090476ec5890b95354e76e82171aa549761758ad6811f4004055808f1fe5496e8d3810b02460a2a92cc5491fa9118e314863515a511862bc860d098d0f4e23a925709a2118423183d306f600b292bc3d106f2117a853c37308de429c847431180560c447fb4195834a065292ac5fb0ad9494e12a8ff4a4a315c4282887f0f3245c41c085aea49f0a1c8a58229028a1192926c6872497407480f52498b12080411552478a0a4916895841c999719e466551698b2e15c420e850522d1490e2c3858f1309) (ReplayFast.packedGroup 6 0x498289bcf99226d411e20b81ab213e13f41b2865505420a1c8b59046a26f2664176862f049e19e489b924726fe09c4921938188f21a529bfc479263e29dc990c6211ee509c6303824f0546066c8be82db04e21ca2923c60708d643b41de847908f61b9c8b4c42b094d44de89b937d171944de8cc8999a26e4c84176862f22d23e644cc51698c0e45a43df9246933311e434a8f730b1e18844cc8fcb151544de990937f264211e498f86951ee6163c310899d226e2a3a9bfcb8326fb11e498f537b8c1648da379c7390de54cce33c81f90aee1eb28d0c60723414c86176862f049e19e42398f990d264c7c34a8f7308f612442ac858f0bd2180c310902926621fd42a681f90f221f24990898525874b0c4c1532187762644990898ea58748fc4a34f858b3e4b0c7c293330fed4de603c82bd014206ac11453779ff61a827c2d2c309063e12999c5dd26654dd612782cb03f224f29b9c101175d4dc615a90c4a6df121c8658450a6db0ad481f53398542431298bc58f21d11a4e2398692a0932a1c8248a9291ef18bc302853890e300cc43884c9082e23da961c59f09061a8283dc59f09121a827e4c12b029d14e612782ed0a721a1c7e4907a8e6311d49b490c48def1cc437b933908ea0bb412786750c5e1824325931726da0a849b482f708f633bc79790290fea1e4496187c8a6db1a5c862535180ce03e472053178c9611d4304830326d211ec98b9028a6731824947c49105da093c34b862f08ea467c25390c5026210ac15086570faa1f4c3938f5b16011bde39886f726a24ce494786970c96090c1208475218a4dae15e80670252390299cc2ed267210743fa879126d60a8c9388a16a6d74c245435369a6ce04b425353518e624a3c6a982410486091434b82f526a1354e24884751aa6206a38cc06f00da0af237bc6f70e32285a99cc2ed049e19d43178609177e12341dd93410ede1dc499c5367894e48a425446f78dee1cc29b2c21f044a15b29a8c2fd09220f2c23a813d094e38ec21c815710a63ec26a9c0cd0951206e2488475094e12a421c83b68def1bdc6a9928f092211d451b84a70482090c1228439087a206c40c80789e37167c4fe4d53a51e082424883cb05da1a5c23a813d218a0bd471d8f1b1aa64cf613f8156a51f1a5c92cc2f505fd2c0692c82ca85f70bd417d47318e622c9c178862f0c124cf458047779f6a0c0a398c62f05da1cc451193510eed239606c926e8eef182499e8a648e631cc43bb8a1f049e0bb499a869705ea4c6449b477791ca2f5a38cc2ed049e1a5c3178101268243143bb82a10e31239630488e711ca1a5c86282b5056640fc94789a125a70bd498c528f85420bb431781f91d82195c32a842b09fa12ac2e6847b05ee40a45b08cef0fee167c9994ec185da093c3ea87d30e4e3d6c38882cb251e40a2398c73105da107430493168fff10743fb87990b2e49142d887bf854208d4181473185da093c9908bcd0e624c245d747318c460bb420e87f70f321d542cb85750e6216bc1d38b608e63165c27e850317a6191c760936516c11b9e257831b0dcd1bde176841d0fe61c9c3fa87910e2a1fdc3cc824f2642165c1308491079619d4317860908ea04f48cf8c5724ae04c409c85590f7e0b142a0854d03fa07ec0fc82e725a61f2439a87310a0614441e083bf0dee06f414f80410d621ffc0d488f6a6130bc49845365874e0dc4247932f86520e72097c0f9025d4a7e94f8153074a4cba969c6530b5e10ac9695363a2162eda8b7d29922de48fa8d1c20123454d86095828aa593182496451038546440a3bac4810ee94d1630484af268906a631181a8a03f0a8c33c92b50a8214ec97f901ea0f714e483d4fc98fc215247c48fc88e331c6414e4707875e1c1a982c47726094d2e317842d09024122967c4711fa5248600d934a85af04fc967815305ae01740514453849e19dc09a932b08a62482070c0e102194d7e2c485c6a6b34d6416153398fea4ce43e3535d8b3e1ea499987f6a6b70b7c85f9359a03a1a2a98dc5a126354a9699592a4a2db120499650478356411a1bdc37b0a76150c8b68684a33b182418d919ca6af163c34a5355836e0a6a9a9c5e90ab2119289bc2db226d4c269a0848d0ee24c22927d047249d4ad6339860905460b748b2924d0fce153495a52bf8ae619cc3048685216e1fa43f3887f0f224afa91ac597246909c63858270a6a30b7489b534f88ee41da749c6091d254d362b98684a697017c07d534983de3ec29a3c06d048d4c962cb9324a16f12bc85b908ea0ff10b483f5249848249228ebcf7f23ae3b029a2d27f25314cbe04c838ca33318a4304932e9f973f2c20e513785460bb412786290cf2466489b92b4a6630bb4127845f08ca11ec09893310d394c86990841ca68711dc98f423d83d63f3c11e50e1848243829a0c48d221541f61b885af20fa0e723ecc7e70fc21f2480287d8a67f12c499f50e78e4e1ad487382c2a67f140c973531b8b0a4c6a99ed0510b3e45b299dc59721214ce62a186a09243248416547c183f21f0299bc47b26594afe3048505257d4cd60fc82df223e4074161519d8a0a46748b853338cf207e46d8c3711b614cc67b682caa65f121c996c2eb049e19e41de8135265611543d9c54f0a961ecc3e0437b8ce61f1c3e487f30fce0dea995c2eb049e04d494553298c52)))) (q (q (ReplayFast.packedGroup 6 0x315c92b80dd027215649c0867f06de15ac2b0873d03521824006862f0c96093c33c8b77155e15d42cc83a705461de41eb8bf90c8e0cd421590c90cae10a43ed87d306521d54388839d073e05ec14e43358c8e129420f8423066a04143d8c06d076d1de623a881b0e323c4a185c1a7229506a62b0856b0ab204cc33f800d049e0c2c99a81a908e20034317824f257e28b20d4d279104606a2185c92916ee06a4185473d8c1200341278bff05d615fc8288471266a4ad43f489ad155621fc3a692791eb22f9a176c7990ef109c62c590e8826709c4186813308e209c4176873c87af140c1eb87bd0b5d1cf624a8ecd0aa64e04511413384e20bb432286090c5e093c24a90871d9a1aac2a985630b260ba49c08a23266a287c2b992bf0d0a1fa43f387990f221cf42819237143624dc09989bc8e7b15cc4cd8bc7256a04cc54646fb8c1218bc1278679144642dc99a912105ba287c2b986850fce1e443e490c31a3e266c47088e3151a411c5e342ed877a182431782ed0def11b42f042ed8c8a125435385532702182431782ed13f912d631782a305ba446c32b4271801a09c425a86f717be003412782bf05d64cd496989a28def11ac1de86090c5e178225ac00d04e212d45ef84710897003425a844b095e2f3c1388bdf17b215cc47588e90c1218bc34287e70fc21e447c486f7217e4ad44d1904715291bde15f82eb05ea33b2225c00d096a09c45ef84710cf2093c304862f001a09c425a8bdf17b215cc34287e70f921e443f4874d257e2f3c22583d925462d8a225c00d0c5e19e432b8653054613f454a841713462d8c0fc8599089512d613884b48bc30bac2294519877a1824006862f049e19e493086bd0faa1d94329865707d213f4151831716662aba25ac609001a18bc25a846d096512d61de86090c5e093c33c84b51f6e1f9c3f087c9200a152c09a9268896b1824006862f09670bb45bb43c7935a4d144d3437b95562a7c2579123234109c623c931f05d611e4304862f049e0f1c9ab8271077a177c3ea93370c120034317824f0cf20e84151837a878f11e4304862f26ae09c499b83c684e341640068bcf134609c47b9862115290f1e23c90590c120034317824f0cf20ef41d082a305b60dec93289a687430dfc23c905915564d1454f437f88f24c821bdc47922d2195a186c49523210c2e3cb8bec85db0ef495242e792e626443cb898e858b12ac322842106b60f32160c131253d07f63938fef0bc106f62cb85ae8107167c6d8400f856a4de2006c083026a020c176800d083a1fcc3938fef0fee1e642cb87ff049e0b2c0fa85410a9e0c2c1bd800f0ba6181c305845509062d940998968801f0dec185824f05da003420e87f30e4e0b2c0fc81fb03fa15342a082c50582020c31787f50e2a0a7c3c887ff0cf21f241e383c50786003c1519237254e0a7414d86570a22143c08a81bd08661ce437d400f883a1fdc43f82e70e6a23e4007830d006a13f4438437b849e0bb4041862f06f50c2e12782ed001a0b04041862f06f60c2a186c41d0fea1e443fb87990b2e18bc2d78653248a0d4c15384328617093c176841d0fe61c9c16581f90ffe2622160d19901050a7e0218041053d020e3ff82bf0dee0bb4006841d0fe61ad447b86050ae64cec8b28469130626641d0813102a6054404c80a10c0a0bb491a82c1097e4cec2348573083a1fdc3cc85970c5e020c20b909f24fa03e427e801f06160c347aa85af266214641bf87b11701020e30282ed246a0b04098933b08d215cc20e87f30d6a45943fb87990e9a165c317867914e2217c430919f14de020c53143a185da10743f987270fee1e642cb824f059607d44dc8133882e45ec8ba40838912112c1d38371096612d42d783a10716143c041831d0e7a04cc358499991ee181400682ed267610743ff82bf0dee1fdc2cb92511409260e47b89990ffe0afc37b89329303165c92848f78ffe0afc37b87ff14191de611a8bf08bc343bc22a45838b3e27ca225c57f25890036225800d0ffe0bb4317824f141a0dee302857f06f5112e8cc800d801a1ffc15f86f70ffe18bc325844b173e2e0c85c88f7133211d416e898514ee1de420b81ab213e49f43fa84fd06ca42241bc87910caa119415092391d31112e34b82bf0896178430292d30b061fd438a82ed0d2e18bc12782bf13024a3c862910112fd17863ff8697057e4b4c4c4444b8ffe0bb434b82bf13322d2c9ae82f519dd003600685e10ffe0bb4317824f1306181c2bd8a0d06f711bc7e98fb706f6112c3f08f5b1f122c024c1cb911fe22d122f0d1990019160e34b82bf26721782006c00d0b051de61768fd50793167c5a3400d85da18bc30384af0ffe0afc37b8697049e19e486282a10bc21fd438a87910f920a6c14e90270cae195408a810101fe0d5c28684330f021de437c83c9001a06f22f0c2ed0c5e3f5481487a90a9211ec76086570856129c23a8b428b071ffc15f86f70b061a5c5c692d31305160e89b89990ffe28342c1837313321ffc176862f049e19e4304846b077a3e142f08b65095e0c6c35e87950e8e132410b838ea26f26643ff82bf0dee2e4425789990ffe4d745a5499985be23da3e0c24f0f811ffe7cc82ed226e10743fa87910fe62664317824f0aea11e47b986950c0618842c787ff0a0a45ac96192439f9629ca8b5c46b1a3e) (q (ReplayFast.packedGroup 6 0x3c06e82a50c960c2c5d78a87092611d415193691e250c2e23c938124763ca42c78a7f05b62632152c0dd001e06241dd83bd0c960dfc5d7849308ea0a7e9b484a709524d9c181836700da4d4412083b6852b168c92f423383d20c0a0c4c6090c5e0624119829f0a761a143f387670ee21e4495483e90cae194c1a882a7054a0c2c2018d151a3e128414a430b8c1218bc29d86850fce1e4432b82a5054e194c1a884b1001e037468a8d1f093612848438c891a16234c8f3429f8c120624317844a852b32248f38d0a846718243178679049e062485b800f01ba10b411984b10a761a143f38791052a347c23a829f061616141d082a30ca22a0c28a8d268743168c32a8cd309fa171c2e282f7093a3b6a185c0dd256a2a0214fc4b10c5e19e412790b719ca0b7c175845317562ea496c898c852b18240c4824f0c5e037421682330a761a143f38767255212c4218842f0cf242dc68f8475052a0a7c15185e114fd0a7e30486850fce1e4438a800f0c5e093c32a84fd053e1694321902b09ea0ba49aa429f81ba4ad45414295991214ec34287e70f221fa43cc874d0a86339416f82950caa0a8418182351fba284a14ac4fd053e105c4c8881305290a7e5d988cf052b144452d80bd255908ce33c842283130a5400786090c5e093c33c829f03120e843e3418984660a540c480dd0c1218bc3b787d50cae0a8c54390d3091629aa119c2950466003c0c486090c5e093c33c829f06160e862588d1f093611d484385e117a50c2e30487c70d7a1f543b2865707d60a840758303050e0904122803b0eae126c8f58ed4853f0a5411981890c1218bc12786791a2a3adc3e487c70d7a1ca43ea87650cae0fac15080eb06060bf412082e926ea04c40ad814d225a370a14ad37d04650626007823301ba1824317842b085a4df40c44233852a003c06e86090c5e093c33c82bf061608cc1d087c7053e1dbc3ea865705462aa499f8aa50b4a190c843918708f641221d0c62f1a3e11d42f08a22853f08cc15f8679049e18bc0078295061618243e487c70d7a4b9c82087290e261f543b2803101d6195c1f482a1054e0a941a8830305fa0a1c174829f074211d41df849b210e178437d43bf83d23adc52d80ad016e091c1118d588743055c0a8822302624dd2119c2bf0cf2093c317800f052a0c2c06e860904662a1c15186570faa1f1c2588d1f077e3452119c0dd057e19e4127862f001e0a541858bbf0c1208cc1d084b11a3e0efe5dd849b210d0e8630487c70d7a1f543b286570ca60fac15084fd0a0603ac5dd82870b4a190c0f084f4861718249c084790aa6163c68f8f730f8e1af42f187d50eca1a9c32b83eb08b20a840758e4106050a5600780dd0c1218bc127842b085a08cc0c486090cf24e0423c923b1f32163c91e8d1f05d21f2439482e703f245f4165813514fd08ce317837f031308cc23a81888467129c249818985d6114c5d7400f801a03741d083bb11b2236c18583bf07820ee411986090c5e192c1279343178a0f5c25a8a8920a215fc3f487e70fc21bfc3c88f890cae194c153923109fa2edc2c2800f0c46265c26d83ef03f20b7c99a819701de0b2414a821d0d9a01fc0c486b087af0eec1859343178a182421583d908ea41442bf84ad0fd22d6c1d2874d24010e8611985a90c1218bc127867907ba42dc1eb84b509c21534258853b0d0a1f9c3f087670f223e241f583e90cae194c1a882a50a261d8c15386d501de034c1d044e18c5e0f74304844b8cf2093c211c7c908450f5e304862f0cf2093c1ee80dd001a10b482887e70f920f5c2f08bb087bb0374119844b085a1824006862f049e19e49be86e717da0f742588d151a3e2fe4250919287bb08cc9be800d0c1218bc33c80dd089610b412786e717da161428c8bdf08ea0f72225c00d26fa2f12211c7e71f6d107e2f984f48467112c06e8609001a08cc7db87e7083e0eec50c441f88ea1824317824f0cf2347c3e44403808a010420143d788ea347a119c44b01ba003411983bb178a2f047df8bb70f2e2d6a119c44b08ea0374006862f049e19e41eb842d04662ffc8ce8bed1a3e0f762168609001a18bc12786790f921f1c35e90410e521f543b280eb24e20fa41518317155e427c4d9815103f204c41d0c2eb059508ce23a86791f7e4e041d0858f04663ca21ebcbc517823efc9a28bb6873f1d9c3c892c886170ef41dd8bb084670b6c1e341338b16138206ec13301ba04f6976856108ea47b206ec0dd02660c2c234813d0c121244253842b087210f4238823285db0b7480f4233801a0afc492892905da3dc492c40dd82660c2c06e800d0c5e093c33c82bf08d24dc4304864b0922315c11984a70952431493b8c99085610e41da82a10566195c81d87d5095e1f1c1ee8eab1e720cd60b48dba863f059472c42338b0a188c1e5849108ea003c25490c508be495c8aa933d04650c2e09983cb092211d42548eb908be3d3c64c81691b890bb6006862f155e26cc15182eb213245f20d4c58126b5003e93e801f0b0a188c270824124fa427c20b81ab063e148c007924e827b03749a1813281bb0bac099867f08ea315c2ac836f0ad6158424880dd02624e0439e813924ae0f2c09e8609001a093c0d483350ae64cd483582dd14da21e443a89510f2e41442688a9f0fd20bb41854335826612441e5813d08ea) (ReplayFast.packedGroup 6 0x282c128832d8c3a27ea128c6f3091e1bcc4c685970a0e1874310825117b6414c3f08f5b0a0e1bcc30e86990c6a2b8a128c6f3131a0ffc4c782510ae211c418d875120a50946379898d131e165c1ff8675095e1874310860313322f0c3198e3307761fdc3fa87c90eaa1d3443f891b122e246448e8571095e098418d83a706e2100c211838b073a1eb4284820d01020cb49208251167526661ff899908d2188c2488c5724ee0c6c79c49998de626344c783ff0c3a18842cb857106364a8c3a38f5b13231a6431a8af6931f165c4c787f30d6a1874310905316e5263e30e86990c6a2b1a4c6c61d16da263c3f08f5b1319263e30e862120a62fea4c6c6f30c3a1ea457945078de61874310850717463fc45a44507931211b41ff85790de6187413086031efa2db42cb908f0fc23d6c4578506931318743108a3a9307165c34f4951877a11b48d7463783f20b7c92643a38c6e0e8a379c61d0c4228ec3798908921703341db49098c3a282a47bc4811f551d467ef92a28de711c44a888f70de60ffc2bc861d12122d7c2cc83a706e20c6c900874b0e8e1e0c3a8840309fa13fc5e89087031211ec997490986f6254247bc6f312a218741bd8bd48de70ffc2bc89510c3a098430183bd08da1bcc484890b063623dc3c587890d6e21fc3a687670fd6108c2019205220e0fb41f4868b06ae076405d811b042e310247bd2b916d91bce1ff88f70f4211b41ff861d211e1fa443f92b908f6260a283c7e70ece1fa43a6887f08da0ef42bc8673063616ac2118403220e0fb41f481870a12141c106811b033a1bcc21a4983a10e3f145b5495187fe18745fe85710c4230045d284710636414c3f4874d12a125a623884030ef61a2a4a8d2a316e924a696085ae91ef11b496b48cf877a4a8243dc30305023f3a1ffc3ff0c461874514485f8c6a1b621ffc3ff0c4628121ffc8cf0fc23d6c1ff862910be188c47b82e910f6279497a86d9143523de3148fd50b3e27d243dc2ef07ff21ec47b83ff210d23f61af81ed0a6d0ffe2f1887b11ee169442f8623092624a41ff846d235a2c821ffc8f70926125423d85e310f6169442f862311fa23dc24a847b10f6169442f86230c060ef41ff8b510afe46ba1ffc6030bc640b41ff853f0fce1a12494c8f70926125423d887b0b4a217c3118929026a23a2494c5e311fb2ea41ff88f98fce414a47bc62310be1f4c47b813111d204fc5e748f78c46217c82987d315da23fc47e87e70ee223dc5e7852f08f612449b148f78fc2401495c8b6691d33aec470cfc320a5236e23d84678bd617a409f8ff30ad6119a46cd04520a5234e2d1918690f7188c43d88d314590dee2f485e309260dec8c348d38c462744007886113c9233e829885e90f7188c513862310be405c24789f490eb1f847ad82ef0d3921c631585730a0646aa3c9c57309d21e4c342481b85e6206a430c2f32151217e31186211455206e597800f15d5204e0078afa8fff18a489593288fa72bb40078b308fa31bbc39b47b1971a2e742808b948f2f2e2c5cb4779a65611523b1c50309fe2fa226cc61b09b1147e28f85cc8e7b08341c744d98b4618f426c47318f4246342114729892a3b342a993808e23165c24686330d311bfe1ae833c8df7090498844d98b0a147c8e9890309b2171481286688def4844878408d811a050a373c48f1ead1b560428db28d9b0da48ea46899b92058472e45dd88ee1a522c5c633201114ee31486988a33092c30b87c6858b10ec162419183c606447de4511839a21ea279c6190d1d1386201831b231112d635b8fe688fb0f0c23e8f7689670344360445986e61eb2229c4b725b9112e2fe930a886318cc83d44238c264422201c61313490fbe2be90f484f7063c13d43eb80de14da1eec50117cd0f6624985530ab20f5e8c385f108bd0f1e18182410ead0f0623887d0877f0c0c2e582b326d90dee23a856108bd0bb69c085531ee6178c35342e7877a11b43ec868b0a7614fc3e487891ec10a7e1de86f68313190c27940dd85d61f42007c679049e18bc06e818905ce0bb4151829f001d0bb621683bb0c12192c1df400f8312003c23889c2853f0b9c007846920b24c7c9c08f730aa6163c2f182ed0d4e11ec14f42ed85ce10b41dd81890c120034317824f0cf20f1c1bd82db0546339494e42e7801a0374007818907820bb406e8a1701ba003c0c4800d07820a8c1eb84690cf24c7c82c9381247a163c17482e705b645f467292fe87af003406e800f03120f042348bc5263e41645e0916f176d0f06544846b08e229fc91d8a86847b090411e43bfa4e21f543e38cd31a2a04b4185d26d05790a9616d89b28313003c2388188853f10b41dd80dd0c1218bc1278679061506260c4800f08d2037432582a509260a7a152c64b01ba003c234837f0c1218bc1278679077e0eec216829f08f64cb49b982a4877f11ac5d74189801e11c40c4430b82020a920c4c37f01ba1824006862f0c96093c33c82bf178a0eec216818902021cc423d82a5a2161dbc3e38d15215a318a0c4c00d06fe18bc5ef86090965003e0c483bb054a03744dd800f01ba192c18583bf0b46124c23a918726ce4da425385e30be64d821dfc30b001e0374325849308ea12a49b383a180ea1ec2185c18907760ef406e8a10854b0a940c485dd0c1219e415182dd0d110a960c483bb077a))) (q (q (ReplayFast.packedGroup 6 0x478a580c71905f12bce17889d695a704fc2974ad19e4237f41f28f24955307bc123468f8b1e080486d868e954b11bc7db4a8d89260f4a541c15b1b6d2a0619687f694ff093430893588d4318cc24686a094570b6c8fb4a278c621a8231bc5810c6d27d61de90829377121422849a58c1e06a24c0c4b9096e14ca48ed01103011a6e829877b0845175634d891d0baa44ca48ecfd50ba21a6a486c5730d0d23f627d84f5061e4762460c1ed035d218672281611b650b462d182d08e7b021c01643ffa12611421cfc083007600e4146437b89f623f427a42518b0a0e7a041c3ff04a20dec041842d12da2182310cdfb07ce3c7a106cdad1c7a0584748408386f6020c12885e3041a1d4c31089cd001e0bcc4f04621861a020a106c73d1426020c1bd825107fe188424a8a37210e28bc280820c917b003c4f148a991522b7239ec73d10c30dec04182510c422764007886113d922a60078b1c8e7b0ffc128891d06f5144602185108d3b0f0c09a845486f70ffc460869d13be27c41bd8a03026a1214853437b86f6020a34ec861010503562cc890c8107020c06a8a0e8c47003c16f895e866b168482f40d581aa0ffc10680d501060ffc31085eb08061e54802869d066a2f7c75d92e902623fcc59f43358c42020c12880d507fe100c43f87db0fae2f1419a862306b24b9439e433584a20ffc06a80830c42100c43f87db0fae2f1446d825107fe03540418621080621fc3ed87d7178a124418d8f3908ea12a47558c9906691a76310808304a20ffc06a840310fe1f6c3eb8bc50ad61a7446d8bde8d3b188404183ff01aa100c3ca90050fc62dda233c62b2351083645e840281ab020c301826107fe094434e8467141e11bc2bc86730a1a142c25783bd0636414c47487e90fce1f8443f874d0ece401421192db240a441c3a883e925521e8406a80bb00fe046c4c080ef0da61b24454809d072e08346d8498186360ef4235857920a623a43f487e710fe1d343b392db240a441c3a883e901aa02ec08d8cce88cf269423380831449119e4c0869d010609442338b09001e2b2a4d2c083141d266e2c491ba93330dd4716498d95ea003c59c48db88ea315a409c813167d1a763108083147d119e23883ff0af2423c3f4874d25960ffc18d862308ea3cdc1ac8325064e3d040128071072a029c6e2408384a21a741ff857908ce020c247898d0ab20dbc2b0831b08e2414c48e87e910fe1d34201838909fa0e942e289f88d3b236c1288083091e188434e498d8106263423d85e91f49236e4c688db0105263604184871319263e236908e931b020c24789f293132c9c0068ae492db0c6c8299075212d247694c88bd8ef6414a233c083117a020c23d8251091e2afc006846715f924362829294917b121c2478b4290eb121c2468b788d3b2c1c0068ac88bb7494482d432d90fe100a0a0cf9313b1020e04181411ff6176c31090f313b1020e041890d0c4209442ed8083265228da041c5db0d3a247404190f30659020e0a083ff0c42176c34e831b0af621d433a84af0c061fdc43f88bd084625b40418b06923b176c31085e9123a288a487c2f70b9924363fb85db0d3a09440a083ff0c4221fc94c890c90eb176c34e862113da050423584690bb618842f488751445243659b890d121e49045eb49818bd224722edc5db0282415412886290d32167c17889c8923b11d443a49098b3e277243ac13f2606433239ec5e90bc645da379c11d03024044156469d84a21a7400686f28d3b0bbc2edc2510c52050430183ff0af24b3a0a0c60307fe0944314873d0282176c006857905de3f4c34e87f704a20ffc4c08ad08bb70504128800d10ea176c4aa41418282277a43ac14113be094439e83ff0c520b7c43a8c5e8e7b05043108b150c42094416bc00d15a90506460873d04a20ffc3148141211a0ba434e87f71302176c50441418bd624240a0846905ad24262378a028793165c1e448c18c42283239ec2510c520ffc84787e11eb64c4c4f846f38c42276230ec629265244648d0432d8c422aea128c91d0c3a0cb412886f3136109462ed82508de7180c30e83ff04a2262448e832d0de62e942388923123e490459e81a915f11bce5d28bdd16ea0c6c2bc87e3090a17943c5873110fe1d3445e9107042e26c22f2c485131914e616f8538865b24241ff8989065a1fa4238908e8bb7188c30e85e90bce17942f1858904824a1c181828105660ad43798fcf207e0ecc2e392bd0a650cb62ed873d07fe26242bc8471063621fc21184af0ce6020c196473d8c060ffc128887f117a18744bc861d0f52256a041c74d06e21cf404148bd8b12438243dc54f0e79055609881548bb726241ff87f30d6a317c84789990bb641544c445db8c3a2e14128861d117a23044c485e90bce17942f1924116260b7c4c3824110f6263a2a4c69f0d3a15242ed499988de26221dfc589077d263e2c488c1117a0efe12083be931b304c23687ca923b09442f1891b0bc609442d191870c3a2884128830d0c3a2854301861d04a20c342f1891d06ea3b5423d875305d20f0c4c68b1315a604d4127863b251611524c6c61d13d6180c48b89d6923b2d245ab8b05122e2b1a48dc2f30ea5245e31d916c8f9318d43504751877a0c6c23583ec8de716247e785ca8db7034408786da8a0f0c6c8c48422871711d425442518c3a) (ReplayFast.packedGroup 6 0x31625cec045008632a2551c11d1999070e0e581c30f492a86689900d1a012a5e25c8a9715461f4c2828aa0954712e45518a96972f157425b8555097214b463085ca8967043c2594b8b896e12e45c54b8d869248625c5c5c31f152db660f8cf4928b294c53582df128919866948b971a190fe668d8cfd07fa316a1fac66116da0fd41fc8c5496db33ec1fe8c588e7b012406f873c96d72cbc212433d86ba0cf25b2c5ef0bf628ce024804d08491cf625e84bb006e1cf24d5c07f017202723eac7d50ca525a603e809c9227010c0e986ba8013002404e49078bfa179c1458aa6914b0d0c6308c429027085c88b41e78aba15545f881e70b8d1f4e28084ff14690e7e1cf815902b6306a0e4c5b11fb624320dcc1c903720c0a0e4c1c91122224c0dc85ef0bfa12dc25e85e70fa619a4335846103e214a4120824500f206bc0958289192629423e9c5e70aaa3dac57d84b7037217f425e8ce70fa60904121895f035e0b841448a508fa712e457884b715da2db457c44618bde12dc25c85e716d619a21cfcc4b02da308217dc1f926b1072648382fb037217f42f381c918a60e7c597828a873f0e7c4e241c98372330c25c84bd052e07221cfc4b9097a0e7c0e4c1c9194d0e7e0dc8cc304c212dc25e829718a60e7c0828073024606c4617439f84c206e466184b7097212f425d80d7185e23cc0d88ce300ee139419d8cdc85f70bec3e985670bfa28fc4e282dd13de304c7f942a5984a2cfc1528aae85f7215c17d81b90bfa0e7c14c89ee85f7179c0dc85fd0512118462b82bf05f511862f381b90bfa0a240cb85670aaa118411785fd073e179c5c544619a1212dc25c8235048228b451f8a39114a15e45db928108c11f4e2aa8cfe87bb204c5d341b9837234a448987d3025a06e42ae85fd0aaa179c4b481ef13560adc98083dd0b8a09141b3885700f126ae0f787d3025a0af451c85e70aaa3dac3e981b90aba1714122805b06ce215c7ca4969922615540dc855d0b8e28e2489c5a9114b12dc25c8a33147213fc51647d3837217bc2f38667122612f425b81b90aaa15742e38243048206bc2fe856705ee3d9c2f386910b8a17bc3338c9f1a5226ac4528ce7042e305c3e98bbf056a0c8c27649139a520f765ce84b7097228d41ee8bf290d321a469448ab897212f48e447d38fa62faa452c4b709722f445c94869996e139468144ed9a5233d42618c9e886f184c4b44365988a10dc63841b983720d9415b88f3096e12e44559033114a159c2aa85e71ed608ac276886919cd23765f38b8d155521a625b8b6489db01ac14cc5670bfa2f1a0dcc8ab114a2eac0f984ed1eaa0d9415b88f319e212dc25c903310d20da41a186650c9612f40e285670bfa15542f382f71ece3dac46e81b9195e32b46548c8f18ee329c022811f017e271451f82dd1662066452d41b98bce15547b585fd0ace3d9c25b84b9008606e45768af115f6294455e85710c1a093416e8c9519ba07345d941b98bce15547b584b70972244c5f18bed153e06e42b986110531244e2f385551ed6244c30a860d155d244e2b8890703720a62483c4b914650a6602185e70aaa3dac51f829919f233ec640811f23cd0a662fe85671ece0a644f782dd13890a660218cd905322eca46ec5e70aaa3dac25b84b917e6244c5f38af5155642d45ff8b390c2a0b742bc8ca719ba06e45d948ab86ca19942aa85e7192e22ac15d8245189122ae2f785fb097201240268907084a22ac80d88dc992f215c1b282bb0aba15542e583b50bce31267b5916096cb2efc64f4623936225bc311898a86cb12e425b852d03e62d942998075057a46d41b58365097a15742b385fd0aaa179c92f85cb11820bdc1478f67095a052c49f8a3f18920b7c4f74c8986d63182637c1f316c931860f88980935712dc25c89ab134d315e25b84bd1729301e64d8c070706325a5dfcc25177e2aba612cc2505c20b7c5304365896e12e40f983649893303c66d838319bd0d961b28532983f12dc25d832492d315e44b448b391663112609c85510ae480a5fecc6102b231ba5fdcc49183e05846344bf783c6070a5f8c4b9097a090c0e249bb86ea26ea5f4c5ef0bce19aa5ebc5c306050cf625c84bb08220cf25eac6511f7526ae4d8850113552f465cd850117492f1e9018ff2977f2fb40cd89b2977700cc0eb8a5a8acb12f425d8564976f16545194bb399be338433984ad18fe11a405f811f0d1647a43f383f325252ec664f8cc10426305a0f3c1e703852eae25b84b900e201bc2984b9d89722e722b2c4d10ac92ea61b191ee973b2e7428284ff17ed2e7625b84b924d62faa5cbc5ad19812e560f481ae9723321c7e38c78971b066c4d64b8b81ee027c7f14b6d8a02114a5b5c66b06d63e2a5b2c36913012d8e24a86aa933312c42ce899896b70d9c81c4b579e023b9c1098d5696a318f48c34b498a5214ac03c439b87363cf2438c60510e12d1e7a38f43072a37225a2c32f09163d0a599c645079610a229dc59f0a752c0e02f8063088d2b4e2d28643257924466598ebe88ab146c96341e583ca3ef216cc455255e0b62214c049009a10a216cc2d908aa2444246848f16a9244623d891512222b4a22ac2d91672123c58142d985b22c0c245813d16310b66179845508f60b6222ac45525e62c6222ac48b16050dde1bb8454965f035c8674b07809a)) (q (ReplayFast.packedGroup 6 0x4419b4c5b8022390262ac0112481306e008903e982300449044bed802240da5c6c01124492d8e008907689a300442684b5780223e42599c0112365149e0088526960300446554a99802232823abc0110ead29fe0088f708fdb00443f6479b80221e6a3e7c0110f9d27d60089030935700447f1495180223e8a016c011005901e60088078842308541088d48812b02541be48a78c1a229a2fbc5fb0be217dc2f491ca924b0f441e58340923300441b3902291fb3e3c0bc81671c5d230e0628b0085cf19cc17342638c26098a404c045101122de33b89f4846f02cc11b489d808a2e3244dc2dd14fd14460198510912f15ec96540d58ae203522f2c60f0bc921ee2a0887a858b125416248918c1e254214fc60f053d20c630688309117158447e48678c1243723a8c6130ea10e8e2ce83a289c315ec27045078af6141a42ac481215d1e4e302879285db11e417648518af63a3a077c10f01dd034e0698cf2909b095401c43c58c8a2d8a1bbc3c506ed212604190a281ef020c07b428f81060a3a145c083051518960418624908b125c59948438106450a41ac08324f520c633990b68fb319dc3ec482d8106496a129c58504a520a63058e428b5719dc2d548258cfe495240fc6292489206654c8b6c902b020c8cd480d8aea4a8a077c0d101dd202605f8bec85871ad4393824d22ca150416148019cb237140b08eb88f97056c6bc47b582b239620e0d329038245c23c6c5e30bd21092366c2f105de271a343c04d00920f2c32084248beb1e848c68402851b020c14645ed881a42b22b4c125020a042c20d915c8a732db4608838319d50f7e10a89aa873700447ca431d80221b32183c307068a0c7219dc34d006a02fc08e86ba8513139c2fa839c826718143078b8480d718143088ffe80d30d341aa8f3280b7122430e403b8b321e643aa83a720f900e60418288806f004403c903703e219a200bc011019a3e4481b8668802b004402485ec8027183c23687cb24d100464148013007204cc448833b002e004416f801480230e6c19d800f00d620340088083260217cc01b803b250e0bdc354803d8aa6158c1184015807a005c62f839b0fce1e4403582a100d200547de860d0c5e016c32a439b8026213219dc039105901ae839801080cb0b7c86c403d807220b4008803d1086427c40083df002e0b7c414924b002e447c41a4039912e004200bc011010600e401d8f8118aa00e4008803b050e0adc48c888b1185004e44d8011906201940358013076e00dc01d806910920e9c008824716ae2002008c01310920e9c2cc8c5510a215fc1b8806500d60edc3c68825002a00ec034801108f60e6c19d87e90eaa1e641ce85af065213f400b8189038a21142728ec28737209401c803b007a3b7c701826f1e390cee2bf86110d0e1a141c38538802f00ec01e84fd09864aea008c01310920e9c032806b076e1e3400b9087067600441cd8f468023004403280a71b8114e601c8037007634d41378d4880cf18449a6405b8266215427e850125222112009c013104a315402d8553006e00ec3db813300ce14e4492881923820b6c44e4539826614e417088092382207a033c03700761edc400803d0ad2210c01d88b6802701a4033878d057a00e401b80130022316c17e814d05e6050a3c6c13310a9186630a90e287bf07e4400432d88f6126c3d086670f1613f41964273892a0ce2131c46b232904ce0998083007200ec7c08829105a003444d884c826709cc428813326fa2122099c835104a09cc4288133108615c42cb85a90c2a00e401b803b00d201ac1ef8801045208d430c884d0a6e098c3148505232e09a460d46198c3243ea1efc27310a204cc421803b007a066c3c6426384e6214409988430ae216a430a84af0cea00e401d803d00d201ac42685370c5214148b984c71bda3b8c3ca83df04c509ce139883520a61f847ad87b51306123c41847b585e220a2139c273106911562d084548bab0b7c2ea4273905209cc4244539807200ec40a886684e718d433a8539109a0034416884d0c1e019c01b803b007a01a43da8801112e0af44128cf705c20a8c3f38273217919c60418f808a7301a400a8fbd0c1e1a0c01e85690ce2210c422857900b6156c2c4880108e20c6c29c8ff90d3620b41748e231049225e0418896993b092c48248e191c21e8264dc46d0c1e15fc3e587a0992f165c178909098b700e401b847502ad14e631a853898b3165c2d844f38b0e13ca34dc7cd0ef63da2259c04109650f6e0cd869a84e71c2c151824b07b609cc1f28cc498ab11e401c803702ad314e1b9846f20b51ace02086b2989318a49894905895e2412617c57f2005309e0ba816d1c5530866ce81711ad51a9e24d86a6923f39848898e20918f183c2b98950913f3aa475a8de29117222c007889c91232244463891f001e227a17dc58105f522fe30988be91b311e47b947d791b21f5a30fc31b1ed104ce30f8132983f11e49ab48a1891a123c450400387ce000a60dc26d1bfd30562bd918a9827003452a4c0399162fce5f980b70162300c7d68c1497e702c40428c2697e312e425d91fc97170da45c54bed868e404a5f1c34b202503d607a86cf239d2f4625b84bd186244543d24bc791562e725dfc1dd03aa076c64e87dd19a12ede25b84b90a0a140c4764bb38692296a5d5c11f0222) (ReplayFast.packedGroup 6 0x77476481d91df53b2e09682bc9d6307c468a4cd983c6336270ec5550ace08c26fcc221044e15b26f9c5550ace08ba6f5c559216537462a993148fab182c3e387d49b9f419c6e74dc79ba2371a6edc35d067d373e33e929103123ab47d74ccb83f2332a61dd1c718752fd609a8c2e97c32f846e78df904da3b5a5f0cdcf04d609a46f547638ec62fd45f04dcf9d9e37cc1378f089a6704b47654045806200d40178d32807f011401f4dc79c3a373c0898dda9afb07747584b918b5212e42968b90997f00949074cbb9b8e05946be4c9196da08a46058cbb197e33fc6484ecb83d60af2708c077057901a61a380689b7b0d1c6de4d559c7637ec84e42079aaa081a074c0e91355097e25d825e9b0b36140b08e10817f02fc1aa8a5a9d5300d405f8ea89d8705640b181651ced374608b8dd09c8338947208d9883bb07740ea81db050a3b42760c02b06713ac61428eb09d6b4844016428583960a146f64eb183ae077c7654ea9869a296a74cc04b03c601e26c7cd8f1ce1386e7bd85f321ad363e74681591c71358647e8db91d4205847254b479b1e2d1c70d4d5f9abe3582747c0bb015e3702619c031186534ae0ef8d2a9cf7008c6aac0270285247e48f88fd1aa9376605f8dd89c3b046408b810f1c3930ee61d814292d3355c4b48dc09ac70e0c04e807d1b7534560238d149abf358c0ad81591abd358e6e7816d1ac5350617589da9a5f30ec0514d2d9a5e350405d80b51a5935066a080af1b3134be05b80bf016234ba721ce6b1b4205b47174e4182f63ac26efcdc102c2394a6e8c11d022237426ecc0b11b81374e7218de69aeb0d846ba41c98ae618140e44dcd9b523a340b08e389aeb032c7204d659bbe374c0b08d648b2339ec6ba8eb2899b13342c84d619ac237640b08dcc9c2716446694d7582b2394a67bc1611c25062e025818a807f00fc6ba4213842633da744c02101453a060688102816702f40594e5b9cbe05846e54c1182d2058472d418b982200b40c5828e816702cc6d04e439bae05846b44e419876484a5f1c04517c503d608b80f49a570d5c6954e2d890224d219dc6cf0675380e20c810c81ef03dc0824dff8b1a186c7bf4dfd87f623526fdc2231c7537b66f68dfb03ba073c7784dfb9bda3bb40e98efa9bdb07440ef81db1ddd35ee0c58fb49ae315b422e86f6977704745dd4d6b824e2c1a6adc1df25991e163198784854f0a9c14e81150cad35567078e6102c2360a48fc91f02e605740b78d6a923f247c0ad81591ae1309e6108c2702b2057c6bd4c219aaa309c6104d559b0238340bd8e68968f05ec744439987322d1c6ad83811aa92d1e1c183851e6d0e6679a8d57070e3d121c9cb4707320e4c6df4de59ad20e547024de38be617ac8424aa981922aa2491c63b078611bc2f047cf92460ecc1da87cf0736090c1804db7896e16342b645d583f217523fdc1f905be1fea1ebc56b0ac6124c1eb4db1822a0fec21a4011808e00426c4c35703be19448f44d598042029a620c0311881352626a92072291351e06685c320d9309e0ad8c269a6b01cc9a346fd8c2e245a10dc19b04361bf42114d27877618ec8684d1f81fa1c240ac81611b11346e126824f14a1345606280789a2713548c249f78b3216544fb497f87860ef44bf4d0b8c26185c54f4d0983be247608e8895923a0ac230cc619112a3da267fc21719ef130c49c4cf580e201dc1234cf39ce239ec2d68e8099e30bc44da4cef806a00cc0178d4699db27bc17889c6853718d414d4ceb94b2092c55b4ce194aa092c5594cdd957a092c5304c5f84ae06ba4d3c8b70f11248e1da83b3073619b42e18300922b0adc17e4893815602a4011806f1f7921e624a8ecc9047076c52d47db8c5a3f443c890eb09ce0fcc3294233835e0acc11944c586fe131485589c4898b3e64262472584023e0a262cf97183e1312347c31b1f82108a262c47921561c944d387db215626c409890ab263e26b434789a3098a262a392d0ab0e4a28b23edcf730d2a17ac88747258fb61c94098819b2156214450747dba63e1a3c8558bd917ba14141f7887f0fb648fc573472584c2456c0d990ab147a066c98f868f21561c945ec8eeb08d62e82392d0ab0a0a0fbc43f87db26f6276a347d0ab10f2098409f8c5f08ee3dd47df93430d1e018c030805f10461c9447f89151246224c29b82bd033614141518ed090f342ac09f8c5f222221e2146c1ed03e60a325c7c94b05be296254dca791536185c5c74cdb83fe47c266cc03904ae3ef2457c0d119e50b0e16e82c28bb70dcc2cb88af0bb61fda2a1c5470a864c8a513c4b70c3618022cdc5f521023a5228cc5190fe513262cd8a2684cb12bc137826524fe1322669c0890145333e929820104aa437c2c681ab1bc9116633b8458999b0bcc62849038c8210ec4814cc581960eda655c361076d229e1da84ac8ef718f446945798af21dec4534785891a04043c28caa998703241234cc18c720a7a657c0db24dd23e63b388f8995712347c94ca98cca0c0a653c2b706051dee3bd8ca69187230c7f54ca7806600d430684c899433ee413786ef0da603ba5adc26b22b100460088b5a8533004414c4565802215925a4c01116912a360088a8c960f004458344d9802213622e7c0110b9d0efe00883be878f00441e3452f802214ba62fc011269d0f4e00883d2866f))))) (q (q (q (ReplayFast.packedGroup 6 0x167414443d58cee26621c9cf4f1d72057c73e438d9b8a3ae40ad8e7c850b3a2c71b81611b4d077614281dc86273cec5fd8efe859b3d1c7a98f0685970b3417a418f83d2025a052c5710aee24e204bcc5f036901de03b8e6b1c5e05c475e4077814a05640af8e5c807f01dc01f809702564d9c0a391cd031e025c01f812b245216a403b90870a6a4d9c0a391cd0b21083e0a280da812f01dc107803f239a025c3f2814701b5025e1078077012d09660a28d1e841f01dc7f0855d0c7a00fc33e8303194e198c657403fa15a00fa0c7c7e501b5025e2d48097095101160b481651afd00fe01f8045010a01a60a48d1e808b01a41b38077007e011490a406980ee12a2022c0cb095100fe856807700d2421c2d48ddb041e055c23a8535029a16a404b87e51a5a00fc0c78d61035605ec17982f707aa060465f8d6d0dc64a0c0228d5a841f01dc84380690b52385429a80a9041e12846bb420fa6ce4b4425441ab9822367a0bdce2f1d7a05ec6d0409786ce242a034c069056e025a0c7ce531e8e05ec6e0409780ee3f842a9806901063dac31e904b0aba0e4c2b08563210e27dc6ed82e90b520a2c1438669109209242ff818f04b207b427e836b0a6206ac26a83150aea0c0c6e382351a6a242c75882471a5a12a402e8469005a01ec04b81310716319c1658313074e0dc472085b303021eec3dc86e10e4e1d2444c820e86270c4c4ee82df13f90b2e6c88d3e841f0e3404e820f059647e44f343938cfa049c8af425f83ae0744763406980ee3f842a990871bb6412c31e864b0cfa16a40a691c5099a3fb40ab84a11a5a3e5c17982f7038e371c12f80451ada0e4c6c88443088a11d40c08e7b10fa1b8491791c30d9e3e2c0348d6517c222bc6848e5080d30604371803f00d236f46ad8bbb03a23b121c9cd6d1b8e364c6a18e4109ba09ac1048393128921f611f823b1875097e1b1908925ca4a0c30d825e89bb34b401f8ea31b2634e46a1826b188207445a344cf86e6004a266c1570942053480091c5060619946bb43d5822e04446eb4221822e04746fa40db9842309c052ce1902ca39fa03bc0a500ee051405280770256036c24f844706c6051c1cc40db814a01dc0a280db00ee02945d48147093e0e6206dc0a500ee036409580fb056e01dc052867d0c7a33dc24f849304421a9406c812b01f6020c44581470b5219a406d80390bfe13742668398862725c44bd896112a625cc4ba827d8c1e245a06dc08301b209f40f6860101b60c4c32d84cf10f9088603b85a9044238746f987dd08c108860528cf700ee036409580fb0b520adc33e863d0886124c35280d9025603ec041866907aa1bdc32d8cbf0b1a18048e882210452336427d8f8a87ab18f4041866907aa333c8bc884c99ef01dc05280d90256245407d488b828e3dd2430c8611d35137630082cd0ded088613e81ed228901de67c80850b5201dc67b85350c86169403990f7092638540528cf9010e19f476684dd044236dc1be888b00563ed226ec07723b60c0a03bc0a519f2052424f80a519f2021c07880771c7635da03bc0a519f2127c0788d770442089c03b8dcf1bb501de67c80a5010e03c4249849f19ee4d5c6bb8dfb0cfa3554352807725ca37a43128227000a01cc35182f305ee39ec37b8fbd1b8e300c5e889a9191501de1108db700ee13726bece5b1d7d33de0528493093e126c67c8d7d0cfa18f42218445010e050c67b801b060629fc62d4cf7803619943318cf69afb33e404280a501e20bcc6b04d779ade396c6e685ad19e533e624d815693532db452d8ea9068a33e24bdc995135225ec1d189a09abb05846d1465f816202dc698465b88b6498a1eac63d0cbe19f48a382cd0cb60c4618883d49aab02940788d6099ef451c01b866099e7377c7594cc99d2238bc14b8e8a97f716b479a42e78c1e0b9a1cfc39f17f5149e088811d1c7902fe72f8e390b5a394a052c527093e126c0a8815302564734042804f088e00fc833836b06c602fc05244dd8446137205fc91f02da1c3417b81c7006a3324488820d1c86074c05f4a6986fe4d5c74480fa8a4f19f42d4863d1f2e127c24d8443088a05440a980850a4e029467b80c900c207bc11d8cf3006e1184352861b1c25149e31e86650cbe0c0c17e803701921a9400c852714d133de04285a9014a0324123879b044624846f182b7007105b60b68d5502b633da6aacd8702b235da534c0c905ee3a6401b8d550cd201840268a6899e70bfc17e80c917d902fe08e80be806f032401b45919ade33cc0ac85911b1e16b472f4cb3996639ac717816f1d41355e0558d1e9a9b35346ae85ad1aad32ce6598e7902c63862659c15d20c902966b78d7d014a16b46594d8582b636e26b9cf451e0a16b47a8470d8e1a36140ad81591ae535f66b78cf302b63702052c0a519e5347e7218d1f1b1a058470c4d1f82b605646bf47cb818a00da3dac7b51d7105b67128d9902da39923dac7b51cf91c266be8d1f0f961c226b7cfa11d1932ee0b181671add05e671481791b3530466088cba9d9b021c05140db81b609f40d7860100560f52764c4fb1fee064c7cf4c5f8516317c14340e98bfa17ec0744adb8c5a18bc3158ada9b7b02fc52d8c111b7900fe020803e80ef0d8c939407380ee01ca70ac07100da111a29ac36b0a6a01ce03984469afb347c70a41dd9afa) (q (ReplayFast.packedGroup 6 0xc5538e1d019205240b1800303de04b42f785e70886126c3e5801501b508466458bad188907162fe84b7007232447338213042216b44454003800617bc2f38c0f0cd2058c5b68035097212ec21d86ff12f62f1c4558c3119162fcc52d8111239a3192001c1c502c6303c2aa855d0b8e000c1b38cc502ad07160b184a100071a9c2ae85550b96303c3308157117617bc2f38669000607ac1b280a10fd9000e25c855516da0c5c62180c10ace12f4115875700de07146188c8b1a420e040018c3c845b0d9411646a7981e19842f7855d0aaa172c0b184bd0876126c35388bb07a6323c0dc4c0f9952058a5f4c117022230aa5d8c7dd04592eb65b6803517e6045c52d48bb96da12dc45d831b11e12e7608b811d18690cee5b68c8b1a1a327c6228c7119aa075c19d9140845b159c2aa822d16da0c5c25b8bb091e72fdc5ce48d19c3a2db425b8d4284272db425b8c0f192a084c671486b8832042a1b2cb6d062e155425e81eb244103065f98c83018231e20b1cbe906ca058c09482b72519058e435815702c617bc2f38667171615541b285671a1208ac15b88f290d7058c2f784b70972179c24e866710d607cc81983b517e247fc00a83f5073622b65b684b7115a0c6c46843658bde179c335816306ca04a42f784b70972179c333886b03e640cc1da8c1b002a011c1cf4bab975a2db20b1c5ef0bce19ac5d581630aef051c256416398ee2eac15b816283ab321462585771901058e3ee8c3f097212f47338c03022a472446a8d0718ea075417b8c4d02c605646364c4d989a07346274d0796da00d452d8cbd99060e0c6024c779756052c2564c7598ea073463b4c0b993e073465b41d596da00d452d81d518160e0c65e4bab9756352266fcb6d19be0e0c6074bab895a05241b2c64b16da0d9468b411597560452551cd231546321261fcb6d069a0d3c6834c2d987e30b26a4cb6d1a1a0e0c60b4b4b970e2d2c5cc83a316f9350e63a8c7f180a33fc6434d238242047c63d4c8f88fe348a08acc85022a312a46ac0430082313a0eac1d5039e323a272c4e511a933ee1ab9222976313b45d8893897cb15742aa8be50b8d2606031806113012f9663785ca97c7044c08e8e2e8df3168c37c4361848a158c2ad89f50a4617141b091268393072458a45c1823a2f8a0b3c67f1f5105762e0816702ba36325f1c1130242389a5e1c0751c212eb61a2834f19f52d7617789de955b003c53b4a918c52463c32b494f83a62f8a207c62f081d250e2298c93152d250632f80af1a8920162ad8804881f18ac5784409881e1022454c8a9152111064a18947129e003c4a0443f888210fc03c4a7584f63fca2d3c4eb0b4d292e50689d9001e27b24d3c9e91412003c4ea457d86a610d210ec19b0afa0872274c4e925f924a653a89e7001e292a454ca7114b2003c52447ad934e3e1a244c6290dd111fe244848308fe2d52244cb5d09122eb23b1c5990a0624a237cc5850b95194e906866c89d31adc3fc853a89cf10b48ce43ab8c6611fc9bb4391978622a45be432b8ec62f9216bc6050ca50496092915e85231e6c33341fb949e003455641c985ae2e8a02cc4b10ce615cc30285030c5624340e487e90fce1e9c3cc879109d2139c2d792a70ca6073c19583ab0722048402c87ad05221be40fd800f03751f5612687d49a830dc42ba8fe88fb70c3c04a4293a54e0a4c3ed48b78fea1fcc97d88b687df14141f7403b8aea00ea144c32f051134e61cd830282df05bc69c8e9e8cb734fc730817d1c1907960f2877681a700c485080d2815f197c0578da081cf039c32d46c58bfa315c14742078126081a10ac1ed012d02e605c81db0429148e291852100f106360c68b94842b085436283de82df34e40b741b19ba2474c0d84a839a8205745414d419cee059c6c54d399a723b0c70b816b1c1d34fe0b881771c4117067358da102e63a822ddc5bb0b8134e60ae81591c91334e0648df919a534b679881631cb933ae10086fa8b4316848ef85cc984f03e429489f495a3093466546218c422b424a2c94519d527de1778fca82f327dc0bc8e9c931b184464b46218c420f841f18df6831f088c0c747b783be45320b7ce6902de38aa2e0c5c10482309a0d8c2410b121edc11791fb03fe06c21f5c98d146901c603883ea9a5718443078a7c97fb2ff451c4ced9a8233b268dc1211a5534260658ecc9a03183c306861114e533e616f82e114a90f761ee8c0099ef337417789b705c224ba66ec2ef13d9336630290fc8cab18a48b38654995f12bc33c824d24fe3da2633c0fb0ead309e0658cd2931b26345d04c218ab215842e54c1196da0c5c64f8cb7192613b48524bfd85de27a25fdc55d0aaa2e5c2e24be18b463b725d4ce4f1cbe139471b4b479cf632fc06f8eb493ef27dc0b181611b6927de72381671af126265ed898917bd26661b583670b9925ee5b68351068a34024bac60b0c1229ea24bc497246525ce1de8f5c92c31f946b049538a2e37fa4a2c24f049a2922467c96716420f6c52c488b97fa321a43ec86911d91f2e02387ca8f8315cc805468982ea36520bdcfeb008b05ec0228688863f3d3c18f8eb88e9336446c9459d8262309a2c8c67725bd15de1a48db08a6b346c66e453185d61f0211bc1cf046d043e0878e8089bb07b46a4419f839a067a266c57b119d005e1b380168513) (ReplayFast.packedGroup 6 0xfe632185a51d910fd692f82410b4249221efc2f123710e7e16e843686db12345a74365884e35821a8cd5f07ca1c3219ed2490482080453a830286770bc44e742a7890e0712149c605269a1f9c3c886730b2a140c14987928533121c3e04265884e230c6b04195a0ba26ea0c5c18b032908ce25885030fa908be3f28d1e83cf05bc0f3865b1d86383a0bfcfdb253505de0b5865a82e708bc0b9817702d605fc6c04173845e2a0c73481731b3908be11782330d123982119c15f02d2360a117ca831d3d08b61778afe82bb0ba40ae422b8c2a32ba108c0e11059079e0af8d3e815f026405741dd8c52103a0eac60512e9063610f818c838b11bc3c390090ba20dcc2ec84b50899070e30984cc837311e453441b38c5e0a9a0b1c61504c904562a2854281a708cc0d940b98b02175201ac48b1a4d0046309868e8007004401a81dd093e02e45b68387182e00d40088003130215542ae805d009a018c1db81c50b8d02e62fd85ef0852000c4c0804d0096012405c84b91a3a32c467e83f909c9004606980350022079c08a85550aba171c074836713ea04ac4838bf7038504561b38b6d070e331460b40d3837200d60f3846116d9004605c8b6d006a15742aa84b9097a129c2568bf11756058c45383b30422125411591cd1806045467480d30b8e4d242778c5d0022404c3bf839f03a908ae05c84ad02c6229c2ae875701a6266a108c0b9095a15942538bf10bde17ec1088b6b0931084605c84ad0aca129c5f885ef0bf6126421281510e7a055a0b1cb6d03ce058c001833a83cf02e469040d38006034a0eecb6500062604026804b009212e468b8c6510d237f468141c5809612dc25e911509d902e605c804d0092000c2f785fb038a10a458183f4838b000c05c8981009a012403184b7093612745fd8b65038a22b45508bb7103223d20e2cb65000626040268049096e12e446b88f112021f4c55041c396da00d46458d29196e30445f98b9d06a21bac48941b9800612dc25c80d30a5904660108e3a81d303341b38bec81a731bc5eb40c18232034a05cc0b9018203a45c584a1097212f40a581b9154613bc0088c8b17e22eac479839e83732e2c0ee40c1817203a425084b7097a03045f88bab11e6090c12081e7035e30b41b640e9800606e40748003096e12e4296814b17620c0a0dcc0b900060304074cbe5060503062508452817335240a580b90aaa157400185fd096e12f4060911519120a3c2e289430172030425b84bd222a17f414780031912339c0648b6d062e22940f7812d160e23cc64f855d0aaa171400181c3188a09bc5d68a97190d030605c85550aba126c0018b6d062e12dc25c84bd22a214b462183030292030489691c917a2308c10840c18606000c25c84b70a5a2db418b8c43013e03a4752833d17a22f1c5b48bad191502e65b6822b037202e40e281dd197a07145f980c083bb1f741b241c5800631841af88f3097212dc2ae852d24be315c0f38c3f165e300c08a8b6d062e341c60381cd18120e0c65640c1954630fc5978bf70022235468340b983720a640a3822b08f2000c25b85cb0a7203046028c7f18d22e4463c80b918f5030655185670aaa08bc0608c3f03021b8444c8cdf038a112c6f68d070086302465183df18d5071655185550aba17242b3822f018230fc0018b6d062e12dc25c84bd0bce399c0d981dd111608b4683832b152e071416e880a8a73172c25b87dd19222efc2aa855d0b9203043308b2f045b30fc00184b7022a222c683881911dd06e61158479053208b40dc855d0aaa1a9a0dcc0030bde157425b84b90a5a497c3628c5719be1bfc17b86a90a7233dc0dc46a78b8a114e0018b6d062e22cc19dc33b08a508b635385670aaa08bc11685cb8006157425b85550972172c29646ff987e000c5b68b9706be23cc65e8b6d062e2fcc6038bbb18190cee00184b709721e5c37f422b8296052425b84b9097a08ac88a87a5225a1ec42778c2306751ec689684b7097a44546168c3f1156308c1b6cb6d006a322c605836c8f4b12dc25e9115019230fc001855d0972027c92f89ab0a5a070c5fb8c2d1ab2308c645839f96da00d41b6cbf314b508ae25582990006157425b85550972172c35382ff0a5a08ac896839f234e125417a422b96da0c5c2b38555013e028411580e903d600541b68419234d1bfe00184b709721ec2353c0030aba12dc2aa84b90b9614b43308c5d14690bee16f82fa88c30e0468643f587ea22b20b1c3e11a2d004600881df03a63292008ccd103a232d2001c003096e12f400885fd02c600e488a856708c21bec62b41638d4e058c00d926f00062a9c0088c930d4e058c42e84b910da013421d901b10c91a9e00185ef0bce0044334816306d6118422289f489db2db418b84b7097213b443e401182c6199400887dd0bce04b400185ef0876110c3e591cd06ca05141cf43659c3a0d92008c2b7002112ee00a821385ee3582008c2130006316c0018aa702c607bc0968e1d019212ec1b38011002a127c02244bb82c6000c0f78aa71c3a032433288ab0f4a322c5f9812d160e2f1c5b68035088626a400a8be886cb2db425b8ce71a52305c67f8c9e8427058c250821300062a9c2aa81630cca15742e288ab0f4a2aa44688bf302c619945b68317188600d425c84bb08761bfc5e389a9175a04448568c2a8427))) (q (q (ReplayFast.packedGroup 6 0x36c24e83f50b9a0d4427e847b0f461962009c85b0aa225f4536857f06e60ef417087cd1936004c3f3815f18fa20a21dfc5c906e615fc2fe8abd0a9e04d4528801305be0efc4af45fd801e17f22e4c55116e916762ce84aa8aa3121447043bf84820efc2e48563095645d423d85508b0711d412d8a2489af121c5de425b81ba11d426b825b1405135e23a858325ee27ec2cf848309ad160e23a833b08ea183c234857f144218a434287e11eb6160c7ea45518b120dcc3d085510f1613f42e28563250a28b2227ccf912c60b744a3425b9fe227c206ec03b08ea037412d90d525a6113a1cfc939073e252a227c2f50f9e12ac501844f12061262318cb8915ce268c4d28b2888c32c5c92e846084b7037401d82f504b61f3c255425b88d2096a2a8c5f51459118658b872d1315096e17a9319122a11ec12d88e10d9a24cc39689de84b7309464d8a0e81bb00ec23a82910956096c06e82930932240c0a08a03089f286c49b83db13790cf64878b3285270adc70d8ca7184e2cca12dd1f30a3618fc2e682f704b50a463e783b5076610a469c40dd88f6238424e847b007611d4234849912062dbc320825b05d2037212dc2ff05fa090c12282bb16920a442f5840f1ecd05066758149067903765078a0713e226e426487f31fde1ad44dd87cd02620cf4499403d8b9628f201dc03d089e00f401d8475143d00ee01e8141079a11d423480dd007506a600781a9133d00ee234847500760384099c9cf117a288201dc133170a2b3c5bc8293269a2e043f486430b4a421c23d803b168503762b98b351406096c4e78a11137a278c16e80dc84b718f417982d523820bf4854825b05fe40ac09b813b0ac615842c98667046a16dc01684fd229e17fc18a831713e60e9c40687c30b6500f60a0803d079a154423c846101c2184e5258a3a88c32cd42308601942e27644f686fd1385118617982d5205604c475d89fd0f121dc4230455188f228321e7cad50c5e2df41e1848102023e9c3c487150ee221540708b15049e0bac2f0864f053900f60a0803d079b1254322908709560e841e7835b23fa3cfc1e6403d828203842a8803c8b3b11ec4704551896a4bbc47044cd8b32114a25ac8e10902121425a403d828200f407084cd058b181450540e185e60b5417f90bb1fda358201ec14108d22cd4070803d058a2754504857f13d2183c2a7891715090b1617984051f99038631e8495210e12ac16283a1020a0f3c01491fc807b050459a863d0cfa11a401e90870956412c7d682f301c215442ce88e88aa315442ecc481090a2d0201ecb350c7a11a423d803d11c215422ebc60f077a19dc4f385d7156a443452b45d787464b54529824b1561154626685510ba61e247d34551899a18445228a5514de0404175917e899b277c4e58923140100f61b98b350c7a19dc23482f305aa4704854825b20560bfc17e8131029204dc09d85630ac2199c2db8451005a453c12485ff0f161e2435b83150e9a1fac18b8f7909aa203401e83ff077a133453387cd12ed133630792d521862b021ffca630f9a25c20a0c47908ea05041ff8a22889f11e423a8a2287ff050423a8a1f07fe050423a84691406183c64b89ce87ff050423a8a24838b0bbc243844f026a0dcc2ec83fe82eb18bc881414188ea11e42348141038a05d2231c48708c61e820e2c1c510b60dcc30084cd166e275486592e8899b0dcc30085750b2e0dcc66e84870f4213349bb878b0d6e175c31a86310e9a154455d8aef03f2257456483a7101a225c18b895315d5180658a8ad5026a4dba0e2c4870389153e09a860f049a0b7434580130fc2153c87245fd91c2121458445e7856e386c653866d01f22d5a231c6b70ff2260a0e2c1c517dd050623c8469028205d423183bd090e133451a8f65146d13363d081c50d6e1fe4266446388c6121c1e486990c021e1c5cf45d190ea2df40e28b7a82eb11e450785d108f612ac2428a0f16ee23a40af81751f5a36822e8c8e1147d050623c85e70bfa184c24383bd0f4205044ea89bf0c2e17420a0c1c50b2e1e8435b87f90281184e2fe848708f22824300c1c5141917f623c8a0f147e28e44ff88c7090a27fa2fdcba714fa2b5c5bf861111ee092c1e184810c761e2486189050ee22e6c8078b928bef194c18145ef947e271449f82e11935179e23a8b011c360adc65380f90cda2d5c24c84aa8bab1e2431e917e8ba3092c8634489890e12222e5ca0f13de003c4ed44d793ae18d45798a2126ee282a214cd47085103862fb91a7021603843368a2709ad17261598a9c86db123c1b645bba43601120bdc17b00ed16de17b8f6682cf04d47cd40038006059a2d0c0030b6d10260018408824b000c09245818006334a2b6c0030b7515a60018df88acf000c5a34565800635c22aec0030ad1155600193648a8b000c37b409180060242044c0030111150e00191468503000c140408b8006022a29cc003237d13be001915c89db000c40a44078006101a274c0030ad913960018600899b165c9948990897b15cc0de42b385660ad460d44b9890a224225bc48309d100d650e8a11006a1dcc3e244b596a62b045a08cc115fd118650b8a0d146200d44ec445393ba27ec4e4800f13e111365c18a71131a2b3a225c6050c1e2e9221bc8b71f25019e9a680670c1e29c2214c2f70cd9103e2ad85630b89) (ReplayFast.packedGroup 6 0xcf61b4890a80e301c459782e708f24d5c62d42e785e627b216bc42702a104660868119029901c617982f70fca01c2103cd1f04821694843867d1cf6081c0f292910a2a16fc312856480e327b44f58f9913ca01c412091b5125e3e344db819b05463a0c6ae8e3080e33e644f289eb13d214141068d7d054607c403889b7262e091a14fc2f3105e0bdc16b829f05ce3e5c44782dd05be21644038b35153a2214188c43b007d0b9e569829f1106011c024806100c6221c173888f1f3214cc44085011af90b9e4438883008e012403182df100e2a7444287f10a0635f214fc29f109e003c41b429f9f2e214c56982dd05be211c41388030c722cd454e884b007e20dc422829f10810b5e024804710c10b56919847b138e24bc125863905c20b9c4ef42d188560b5a159c2b3171e0b8416e896685672c9c4d082db15250a560248838852713bc0864115822a10da132c5752535096e5978d1e84a700ec252423382a605440428b2f0e11079e315823281a710e421e89f4811f0774069843d087212844fa85cf100a4964181913d03e609548668079011e418a0eec0d30936039470a90ad02f505067f6830281e711fc93340e5828200ec21d847503ba019422284430936039407990ad007e19cc34181e704a617ec5c44253807e10ac50c82531449079e15b8255194e47d401c814703d2345406d40f381ca11d40ee8141007610ec01f8065088a110c215868308d22b5c56f8ae70c1e12041b98f5f1d2a25cc18b8aed01d6186c8fa85ef14fe32a407940e5828200ec21d90ad08ea077424d842b0d0611a40728c970c1e096c2e88b7881cb165c072860f269a01dc3f081311eb60a640f3425b8b2e325c2e9878483bb11d40a0803b093601948d2843b085627540ee8b8316f62e841e490b10f0907760ee8bc117b2094e3ba885483bb284c2468a1f03530eec42a87850ede151c81740e5959e314c566406588ea050401d843b09360194843803f13aa287c5048bb9053e27a2032c475028200ec22284430876126c215846903520774072863100ca096c13282eb04a50996230848116fd096e58f84811f56401c42a42538c1e093c48b82fb132d019655e8ad715be257c307848100c903968568469008a01dc0988147011a0a640728f7b00ce11343f0860f1eb6325c0f3c71115b107760a0803b0886111423a81a9087611a44ea81dd16722e845e0827d0c6107760a08bfd13aa00ec21d90ad08ea126c23f82f5122a39240808f1916320b7454241a994fe49620b2cf311d4205947254177a112289a0b7c16f02ee079a0a0c015088a110c25089f51952173a097c48706d903765728bdb001e2c9a00ac0d3006a020c01d80130b460c3423a847908d22cd409780150956037423d86432056094c48d839104ca28ea097c25b170d037601d8013095611ec01a8b3501a60c3423a847901ba1d4c48d82110722288c51d812f20d2206a06ec30d0be61a8c416896105fd034e01a803b002603748159087093a190c0418253061a19f423a829505e6084406983111f3e0fe412b81e52522147419c8025197e355a069c02701a613b206ec0350076004c06e8015893a3b542f983b305660c0c00a828a81bb00d4041803b0026037417982551c460bf417f8293056a0d8206ec03b002612ac06e81dd03520a5401a847b061a11a40a082e913be282c396860515b625544bf85e082830a5404185a30cfa11d43a982fd05fe17cc15a855d048a1f940a082d083bb12ac23d88e103b90b4648f81471cf6034c147429385aa388c0a3818d051d0776009803b006a0374255847503ba246c099412f8b46161437c85c505ee14840978b8c83bb0a5404185a30cfa11d42f986a305fa0bfc15a855d048a1f9448f8147051e05040c680d305a239ea0a0c5850a46171206ec03b01ba00d601d8013006a05040ee4265a24a190c83f881a83bb0c3423a847908d2288c0ee825b879e2e8a0eeca230c020bcc13282d4828300d401d80132466314424e81410a360cf20a0d233093a11d423c923318a20c34666833d09fa2d2c3008a22806b00ec009814100d60c3401a81a904b646f425585d913be3eb40ee82410606469c3a482dd1371096e035830d08d211ec24e829503ba0bcc16a82d1205604c40fa83730afe11443c586b70fd60ffc2c88a0683bb113c86c8c2f026a2c2a0d4c475140500d618680350b3a12748de9087096900d623a8469006a12748de8132806b01ac1868295006a077445488cf03522b841ed895683bb168c17982d120560bfc17e855b04862f0c29985c4806b168c2c291930b8a13f44e7803513e5050601d801308ea11a4919849d09b2340462882e9246611ec1868ccd067a0a5427e851b0282280c2278bf513bd05060a085f50f42326c49c878905be175a0a0c945119e0bec1cf401388f2004c51f801308f22834009847913b211e40098141090e1e8435b87f90f5227f20a0c47908ea004c51140dd8bce0a4c255401384b6283c01d858304b6037423485c9077e004c1fa814106a229420a0c46905c2257c1208ceb02824c6c0a48acb15e207747fa8485096209243d643f58afe179456540138b0600ec23480dd04b60efc2e4801306a316740f5c3b305662124181801581f227d2009c62f089611d423c8469002609046759249060605240a58085014207ac1508bc3002a)) (q (ReplayFast.packedGroup 6 0x13f4343829508f605b40248641009a10941dc851b040e0ba41188fa70f161adc43f87f9099222e420188ec8463237c47188b115021322103c43b095a240c27e8687052a11ec0248641009a10942ff83b90f1a017c02e801d008e14a4295851b123e04c40a38c3b08f242540e38f67118215fc0fa828f1a022104234847b1f4e1e2c43f8207116a228c1ea88ec840f0cb426388110336218a0e3c8fb118a17d4473416d919623ac2fa88fe820b012468f407593ce2c2c58683a315f901c61f1843280d312540c440659b4e0a5c6bf401780ea3e5c14f8069002e1dec0b68a36802f0bcc14f807500d218f40328b51092615840c484a908be11142f4801680d301a4082813505e60a7c03880751f2e071c50689fd1fae1e3c8108531127a08fc11d879b166a005408c8600838f041403a806900e20a7c17980650232081c01f8445088627d4509827d1411041617482f305ee0a7c034807100ea3e5c1278a231406183c0328119142218ec1dd8105007e111422189f5143d04164f98f97144608d459a866d038e12b44de84fd04820e9416e8a1f0bbe14f42cc8104823310ec24a84a680eb01d4394811880eb01d4179861283ff03745c341939f5a347a08cc193023201cc70a937d2702163c1234119832642b43f28045032610ac08c807500d201c412782f305d211ec1c8863b020244a4200876f144604d40fe4193853e00542568075032607fc51d4227853a193c20041ff85e601d414f8015095a292c0c9d37d26ae04ce67a890a823301d414f82f7092648ec0c48119146e09141218133025611d41e341338926306c1c54119853e124c0c485a91aa600fa03ac11900ea04cc2d4829f1aa60772099c2270fca04ca08cc07503fe089c179806900e201d40c981ff04be0ba42348b2f01fa093c03582fb21ce1c4c1188175146a0904983811884bf0b7416f8231888209045568a34844f2cbc79682d683ff064c03487e503fe218416e89be83ff09040448860832701d43f281930d4a168c0228d530421064e03a87e525da0844099c493008901d617980750266280a03ac075048201a409a8071061a1f940c982df026a24c4716893512760dd431d83c30c0a1de20c9ce75084e2182044c2dd05be24aa03ac06905e601d44d38a3480eb04d42b98453090a2244505860508de0652038c1ff00e201a414f82e900ea0904186819308f6273c4e689c9125a04d41e1837503f20b7c163407593aa022414f87e500ea00fc21e84950872421c5c68226845f13bc772422793ae011486489110a06274a03ac29f011207fc038806905ee0bcc0c480150d4a1a8c24a84ad0462275c06687e50cfa0a4c1138cf51a6a483474c8f0d25220b7c4ac922700e9089e14987e5000a08ec066822f041a218473d85450b820b740f28225044e47844858cab04be33bc7fe83430cbe1c8a118c29f002a12b41d2818908f627540388573011207fc03482f3046a0ba404184cd0b6a1eec16188a914862244522408980e20a7c17b82f3011227541888065040f10a4256408984820914121808883ff124c038829f03264c1c6a941938312077401f84a913aa03341d9824113ea04ac3ab407180e2064c9a189d8832701c44ec8f990d22178c4e789d104c6272a038c0711f2e27620b6c31109260622038c9d500d208d44ec8f992476273c0388ac7158a4b8c55f4071998e272a034c2f3138e0a7c17b82f300d201c40b6819300ca071c18889e8838f17dc256419380d23e5c173416d80d20a7c11f823b0f36005421487ec820b1eec2d9407180d218f414f82f70482091412184d900e2020c59a8c5f0cd204ac5a440898f3600542fb87ec80e3090414f806909b23e3417982f700e2071c12182451f2e04140b68b2f011105b61228069053e0bdc3368b490c7a19ac3f7806905ee0bcc14f807113ce09047cb8119092e26dc4f682d513c504662138118820b3e5c21f90ad011326dc044892f05c227b2044cc3913ca066c4974071848609142d1851b24ea11548f9877706ba10fc7604069853e0bcc03880690112279c32190870fca1a0c2498105040d0226034824500e20a7c179830d13c20404044817b215a0622044c2f313c2138c14f8493020a2774117832f197e0d04727406980e20bcc11a806913ce02240b64189802a129a0b6c63913d627a430285030ae616547ee85b108d21ef4253879105a102261798069038e0bdc14f8071011212540ee84ad007e27a2044d20b1f5a0224082cb2f092a077416b408993ce125424f922713d601d61068d7d0ca21f7a034c2f305ee421c3f2806903124a443bb80271c0601d2034c2f305ee169484387e500d233d469a808902da1ddc0c88027020a347c0018e7a82db190c2d2816d210d022691586430b4a421c265808902db13ec4358d1f092632fc13940898c86421c33e87770326009c27281051a3e116c73d406983e20bcc84387e5047e01a42c6929712a23fdc013810500eb347c2498e7a80d30bcc14f80710b4a19f4034835f00ea15a40448ead061e4bb41be4075a10e01d424981dd067232fc0a94075892a421a034c33d0c86169484387e505e619f47fb84fb004e07fc0f084e9046205b403a810500d209641a8416d83c207fc118867d09d2009c011802b05e649cc0b6845706f905b61a88b2f028a1c340b683810e110d46987845d02a1) (ReplayFast.packedGroup 6 0x2cbc0a6430f9e9a054a183c3a109590bee0ee84ac85cf0bbc05c42d788d205e216ac5cd095a0914121805c84fb0c0c00b82fc80371254322801a8033006413e418980320622129c01904a501a600c8068811f006404740138032004a069c01901a500d600c8034802b006400a403b803200ea0f5c01903d5077600c81dc81cb006407240e9803203a2168c01906c10b1e00c9348855f00642b34037803200da14fc0190f9d0a5600c89188523006418e428980322a3213fc01909b109e600c852e84db00641e9423180323152117c019183505e600c8b62820b0064268407980322d5a031c0191531018600c8a7e80bf00643f6405d80321e6a02cc01913e9013600c8fb0805b00640164049803201e2023c019073500762cc805880370bcc35540198036017434b8047009209e424c801905d20bbc48f813f105d0066419801904da0dc402e859f04f21274030805f00361a5c1d2804d003a10c43fb8755073a0cbc4238455066a20ac427822f001a20ba030c01b1075017e02f801b8092006c0238044803700640238049093a124400d88530462200202fc8a100bb215c0bc826d0ef63334030805f00c6017461d8047020905e613685a3061a006400d8ad3074a05e413f849311a611d41eb83d9104a189c2e3836f09fa211c41d883309160a2213fc84110a620cc242883b1f66213a0bcc26d0032006c0238049002e3b6c24e849310a608c40bc4279808e0124022426d8032017403183b6839b15ec0e6411382260b1a00dc05f00ba006c23c837f26ae319a00cc0191065059e23781668033011c0269061003201246798161072a393a117c5f300be01740308063093241c409f8d2f02a507b60a988e502ad074e247848517bd07361de8373209d02f608e80bd104506be7488e7302be3c520d0c1db03be16c208bc6cd19d904567508d851cf1043e30b83bd0c6a092c08a40af845e104c856404b8afe133a00fc4ad0952101c8ed40199b6636840268dbf0096369c00c80af1a6224846b48157003e36ec0d081d31b960e0c6e08117021d06860268dbf1b760d140248d7f22a60e0c1f28dc1021f12846e140af803202bc6d28061003a06b40258da7009235fc11180d7039e02f408781a11ad1043e0248d7f009a36fc00f8dbb068a12cc68f83e70292371200fc01f00c60c82057c0491afe04440268dbf0096369c02f8061006607340578dbb021e06bc6b48ca1052a08243698d75101237020d7c0491afe06860a282d0821f012c6d38019009235fc6988217194224846b440af8096369c0e68033009235fc088804d1b7e00141a280af1a62197c10b86bb19420e1c44c8d691b8a34440a38d8c815f02bc0878d68815f012c6d380491afe017c02e806100c6068200cc04b1b4e01246bf805f00ba018403181ed1ad202bc32f80bd01ae00646d281a1994208246974019803237ea057c261009235fc0f68d6901de1b4c3a086c90d9e00c408880af1b5a01346df804b1b4e017c02e801f00c2018c002894f1b9606846d2827904da1aec8a48dbb035e12fc86f8307053e370469783831a6106be0258da7039e035c0578dad009a36fc00e8061035e44541048d310522045c91686651b8509b60268dbf003e0d148a48dba834309840248d7f03da35a407786d30dde00c4088804d1b7e012c6d3805f00c200140e681851026068440490131a6212fc6e08345064636ea0f6c261009235fc08880af1b5a01346df804b1b4e007c031827f1b4a07b40878d31042e14441a283211b7507b632f810f828a0412057c04b009235fc032826d055e02bc0878d68815f01246bf80af028a0b446d040af9a6200bc136804d1b7e007c05782d506960d146e58dbb229246046d284bf03d90b56157804b009201946d381d11afe044c0028722855f0b541578d6885ab098449042d182b23632136c0491afe01346df83fb07fa370c6e4849f04d90abe1358db284db01246bf804d1b7e0fec6e183f1009601946d381d10226017c031826d0e42111c32582ae84db01346df8dc10096012403287fd1afe369c0e88113101236820f6c04b1b4e07340248d7f022601940f68d691242098485286eb0e3a0ab20f6c26d021f1b6c08741178396045c0e78dad01ae0da406684ba822f0d246d08117015e00bc00281d10d761bac0f683e51b7644bc6d2826d214a12fc8c141ed800a02bc6d08117005e1aec39f889920261b4c90b86c118663694003826103da027410484dd036a36ec25f8306858f074414b86b2853f0f941f38dc30942371214ac26f01dd035e06b8e8c852713ac8a740d781ae37348008d8e8283037c81a814081af035c085d0350605035e06f8e7102b636a406b8df100420a4c7818049014e01b40638f0106a6042c1f89131002a3c12149c5ed024e3c1c0af8ef71ce10a4674789691d1e358a12ec25d026e3fd213ec49b002909ce2e184ac84bf11c434642078f421e243b3873104de1d420b6c43b0c8205b42fc85e9146619b410385cd07660ed41cd4207887605b433681ef0c8217e42f48a330576005460d84ac838f15fc680868a82db05b4186843b038e004c25641c782da10ec148416d8a5214ac27e89030876157c0248047003e006402e805f052a1a1c23d837d02da12742d084f3038e081c118c46f08e222c2103c70902f20b3c61d416d887612b4234830d1206)))) (q (q (q (ReplayFast.packedGroup 6 0xfa41c480bb04de0d5c0cd86bb113230dc04e80812269066e60f89268137012c3ca8423141d01fe23782dd038d012e80292e9141d00460258a0f077a01440c3861506e615ec18d846b00fe066c1ed861f0a0e1cc4008879d005e026c23d842b0e9e1dac1c4811b03960e9425141cb854a2cfc493824d045618641fb8d8880ff012c507846b063615ec1b98051030e185440e882103960a9403f89b28397012c05ec96f141e02f47cb89b0817b003c4af404b898a061c30a80bd131626cc0258207090a25f2025c46b0af61a2c02587e90fce04c43a68767038502f6262818703822e9c17080bc8383066c235861f10a21e74098874f0ed6070a05ec1870336014425f846f0af20f6c34d88c9063202f40728ba50a0a023c5d040bd9db23a5c7c691b71dfa02f4785407f8d16012c3f487e710fe1d343b38423071e481408d819900fe0d5405d8c1c836b11b42a741a189021a72028ca0f030e01441de85f508d622fc30a8373182a0e9423d85a90856094a076c1511cce1ed2028ca0f030e100c3ce876b09c21e5423583bd0c2a046c3c187e70bea22fc1b98c15074a0d4c215847b017600bc02880ed0f9a128c49381c10eb903b620184e10f2a401475d846b077a185445f8373182a0d4c05d80ec80a3061c20184e10f2a401475d846b077a22fc1b98615182a0d4c05d805101db30dc365876103b1014633b84af077a0dcc18d857b09c2061c30a846b182a100c3ca879d117e0d4c3b590051d7601fc3a880ed0332072c3c187e7074a02ec01784bf04121f340da81c107621d6402887af0b2606849588e848343460c5bb81a116e101460e58209036a01440fb86b125620c141928e84838340143f14187897e29f41b9846b1a160ef40e0847b030e138420188bf182a02ec3ca879d08560d4c1d290050ed63aec3a8811b25561b4c3af81cd03b31f8c1d841cd8b52094a0c3c1c114fa0ef425f8d0b0af611ac18d8373030e1da43c5875107d2046c75d835725561b5c39c81cd07121d2c3c181d92532120421a41d9955629f40c387e920a64df455741cd94fa061c3c58ebb0ed21d4425f8d0b02364aac36b87390da61d7c367831b077a11ac1f4835710e621dc0e686bb0a1214341d8847d0af907361d48a6c830f13f453e857b08d60c6c1b9887f0e9a108c1c4910703b202ec1aa81cd010221ec89d8186839b29f418d857b0e9a441c1b9846b071202ec1d2887f0846070425f8d0b10e621dc25784590b56164c1cb8aab07621d740d0875b155e226408d87650ece40143f392690d16085c61b411b877a11ac18d875102360fa20e0c57b14fa11ac18d837310e621dc25787a10bea3a54398878b0f121adc27e81d906ae1d343b387eb0712441c3a883a50176046c35d86eb030e11642d58593155606844c78aae8343161c2e24187830e21ec0ce411988d6129c254842b074a0732052cf97098a09440528a030232307c1bf8a7903423e5c50541a1890e04862ed85050ae212bc2cb93290c3a07043ff87f7069e048443f879908b210cc26385af18b206843bf83af0416203c82b4119814a3e6450240a5898a3e5c7cc811906fe27040528bcb08d6043c57440a582323e5c60f8251144212bc7cc80a5098a165c7cb846b0636121c3d087310f161adc3a684590ff221ec7c9895a8233131412881190c524c9208cc2511f32046450d425184a213149be837f13aa287c235810f137d09469be8a08821f121c087413d8c12182c3038a728233131419d841d0fee21fc94c8a0281d74c3c2a1815081ab11c4501405b93be016c12889ed010603544f08119085a04f44f4847120a625b43eb88710fce279427e89e70ece1e4496488671d2649c42a9831701d60a8426f828b03c2107a09ec05b04a227b4041811901aa2784216813c84a3016c08c80d513c218b48da827113d2277c27389e4827b11c4829896d0fce09444f2405b827a11ec131849313de27744ef811900b627b482a853a80b7046406a89e1085a11cc82c89e500b64d0c4f4426393ba03544f189e1078611ec08c82631eee1e243b889df2696271a131c46b13bd04f609e80d513c2122c4ee413d827a27b406a826303ba3d3a131c47113bd04f606a81190c9611e460f937d094e4da40f6807319860c0a06ac13d13da035439489ee81ab277406a813d13da098c09e931f13d9098e131811881ab04f44f6811913ba0354131c46908e6278c25b89de81ab277409e89ed01aa1fdc13140d5823227a43cc905901aa2792131c9dd1892046209ec9df027a046431490530fc23d6c98989dc827b277c4f7849513ba191408c813d13d2181484389e704c64d34234846d1e5a278a131c1190c5604f44f485030b3215cc30287e90fce1e9c3cc87910ec6119c44883cb13c504f608c830d13de18a44ee93130fe61ad482989de823327ac4ef826313d205b44f083bb023227bc7cb89ed1212271c3c282f5085604f2131cf9713da277c82a811913de0f7c4e3413d82da0a7c17d411993ba04f44f1863d023248cc13f847b13ca277c3f1859b04c611ac35b808313da1fac4db8207038d04664ef89e90622166409e89e306ea18f47cb89ed08da121495b878b0eaa039408c84ad13c20e941ce8329065e279c2d2905f1cf608ca191c46d22c504f6249813d13c22774245863d230e421c2b089e7065e3e944928f42863b) (ReplayFast.packedGroup 6 0x88c0f4856d1985001e0039138809b24e4587819b248500461bf804d098a012c7cc8a0f017a04645308b310022187c59487950d261db423d8491163e442c55e4119817a0134262837f1f32283c0fc8119040e2f3c54f824d05b6058a08cc477017a07e433c804d06fe3e6450781550aea012c9c088d90ab217a4232813102322a7c536929906e216643ca84af0f5d04660fc824d05b607041648b670e560dc42cc8118817b307c02684c5017905561bf804d098a012c88e937d16723e645558c1f135a0b6c0fc824d174206945f388dd08ee187c3ca879f1f121c0438782c9043a055413b420780222a540c38b2883b32c4453b82db130901361bf804d08f248f2026c0171f2e307c23c937d05da0c0c24a8bc30e321d5c1db804d00e612b2045c0d90115070612683ef03f20b6c98e415f9eda3f6208cc2db19ca4cca025c15f183e3e5c23c804b04b6261a025c15f08f247dc1268f9700963e6460f811912722f2c0fc8a2b02c704d489a411991b2180c23c91f726fa012c7cc8c1f1f2e0c6c0b1899f08d6046423d8e95040e10ac79092eb0491058e18d815f08f247dc12681f91456086c3df861882bf012c7cc8163183e3e5c5928b1312d62cb423c81c123ed012e0b18f9700962c14131804b8bba156446d804b1f2e4d0c51a859908ee17742ac8f730bd2117c23d91f71f32058c0af8b13165a2c6c25783bb03b22ae20afc4771f32307c0af84af19ca28ac49c415f88ee47dc126804b06e23e5c9a18a350b3217742ac8f730bd21194098845f08f63e64990813d0ade307c0af8987132618cc437415f9456332a025cf97268628d42cc85dd0ab211dc7b985e908ca04c42b791f72642058c60f86832476012c4d88b3d02be12bc1b88ad084c73e5c60f897908ee096e515807083ff0b7c03841eb807e06220c6c43b0311061e16d8070803f007c0f581ca828f37540b08d66803f03e44cc818704aa07ac4028ff30b9a020c3408147051604b400f828d2002418c02441478256051c2238407095103e60ff80f904b607fc12a8039048a07ac041818d1fe63fac02c857684b709140ff81eb04aa0b1c2db82f7081e43041b5857683ff0954041828b051e16dc15a818d85a206320aec25b029904560ae8114835708ac33641a597b200445f3417782ee0c9a027cca7009d06665498ae505462f6a031c2d901e5013e181820126221c946e891a304521a048fd827b1fe640f4131804f0a5a066409d815703123b2c0d2828100c638540ee8feb065606aa0ccc22923463744100931103fe47ec13d8ff3009e40f4324819906b24b94210419983fe08a48d18dd11bd6080498891fb04f63fcc02786490be2178c340825d027606247658409034a0662027c1e1009e0dea131cdab02520af2027c647031204b487b804f09ed07fe6e882f303fd094e597815683ff1abc84a41c982524a3206dc0d503fe11ac05140d588de0352051c1c907b9016606991cd00b2051c24d80da80b3034c8e6824302560a5402c8d610482091476684a9002e126497082f480b304ac02c80d3239a090c14a824506d6103c12081530146008407d90cd04a60bf413e82f484a70bdc48f425180260c02124c03b095908ae0e583b50766011a105c46900260c0c0e6c16d05760ae40e6822f23b6072a0fbcfed02a5076633a86350a323e4a0e6c2bb045e0b520e5c0150959071e250803a838713ec8ec84f483632f8424c419b85de2c3a0ccc3150059061e0098ca680cb061c0098f9700e2329c1818065011224f416d89c2832f0f4418a4187999a016a032c2bb0b46004c5f0935f00ca032c14840138026005c628417f81a22d6a032c2b700c904f609e8a9a80cb09040d8403580ca36b2009c245048600d4009405f826e0bd2009c05d002609cc33640358486091415b817f00ba00d402f417f8576090c1174163a60a02920afc9c1167a0b6c4d84141938a28fc170893e823f38d410b8d3a80e33a6c0388e4510c205648008e748237008407d40719d3601c479592f902be050473a407180e2109c03891cd1d3639d40ad930d1b6501c6597840d08323c8c74d811b1c023c9c1a48e9b023e0fc403880191e51046e05b80b10daa354205dc03b094d01c63be8070813716a401d40818aea05fc829407f9a7634c40b08d4480a3017401d805e80972fac82c8c008023283c0088187077a0dcc2358c1f0096080402892b706361e2c040874d250a20342c48bfe80a3061c30a846b077a0c6c0288011009601fc1f483ed0402307c2bd83730cee02ec282864d02c6026c43f928508461624133883117fd02ee0088c1f16ee2dd4008804b030e0ef423580811d7604c47fa85f30bd6185418d805100fe42041f4409b8c2a12fc25787e90d86071c1258afa80ff080460f846b063615ec1b983bd09fa185425786770ed21d943b3887f0e9a4a1480287e70846441c2a985891d76065c04c813104523fd48ad82490be61af47da84f500fe13fc31c8af480ff414c5fc404b8022307c0258b3f11f2061c1de846b0022307c0258b3f01023aec098831b0c2a12fc1f6809b0e961d343c187e900fe108a04dc46b0385020618d8615097e1e2c3c486b710fe1d9c3f5842307da01fe13781c68097012c3f087650e8e014404d84c3030e06642608033049a00441048615097e0dcc03f8a0f077a11ac88387510236)) (q (ReplayFast.packedGroup 6 0x3be21c5c0711b4a09a417187350dda067488b81830eee369a1c4c0711d0e09a417187350dda067488b81830eee3a2a110c26905c61cd439b86ed0d92445c04e8d4a841b01c413486e111321bac0ce8001222e060c04e87771a9506be69d81591a79067613481d70339043600b82f480970bdc0868d4f1d2208340d780851b5a056c73980f105ee3a440868d4f00e23fb40438dad029202c40a28df5009603d41378dfb1da506be7488f15035e05a41c4410d85ee0434106ce3d1d2208340ac8fed1ce5043617b80711d2202dc11081810dc222641c582171da607a410486e5005e005c597809705ea21240f0922f20f23bcc01180270cf636b408681691e2904360868cd71c06105420d8f0f09ca253c2698f16844308845978526871730dc04e8e7300fa0e267f68dac838307a40e043658ad6158c2ad8580867f3a4475b8d1b1d7d09c6138896505ba2522115c665045500b6016808e864f005462d416b9f6a456c17a416582d6059218ad253109a36ac338421b88f615fc30783bd04350bce8298aa514050b4e0e886f2840f0eec319848d040d0b0e21d83cc856b0b0c3f982dd0a9240747b742298fca021411441ff83fe11a40bc82b501aa0bb215ac1ff08de0816235825a83ff0b0400d8205138218440ff89d7267628f211ac2330032042c03b4205837242341748ccf046a426c102847b056a165c169869f058e27443f992b30c1a1ad406a934c85a708d40dc909b040a11ec15a908d05d2333c8dc87f30d6a0b0451492b3211e11bc5104205a4a6013c0428145040a212215ac2b525662e944708bdc840b494c81e8044837324ec09bc137147a0b044eb85970ff6016c50582050c1e06e2102c137147a275c31a82c10db2282a101c2f701ad07de04281f683ff2bcc51e4137820e0bcc16081ff00b500b6016891a822b005c08340dd81ba280a083c3c5022a041c8008cb2822b0f1408a40e18076055200dc01b01c100b6179802c822b0d9408a402d85a617cc7b385f30712190c31e86450be2178c2ad85630ad6081410186ad05fa0bfc00c8137005a0e2c00f8cf515521fc419f933d09b60c9c18a438b83de4daa169c5f305a50e261799094851f028437d412182420a3a1b3c0cb06ce011a1bfc26b01e90a560958294834b0dac09680488317008c013818a802300440d240a38022028a0e9c01103a50df6008881681b7004406d4199802206620a0c01102810ace00882b281bb004406e437b802226221bac01116950dbe0088a4a86db00441c8436180220f721aec01119b9075600881d4854b0044152435980223c6a1a8c0110cdd0cf6008894c86730044446433580222222197c01115dd0cb60088aba86570044572432980222b72192c01114450c760088a30863700444e143198022285a18bc01116b10c460088a6a861f00444d7430780222dca182c01116750c060088b1c85f7004452f42ed80222f6a16dc011164d0b660088bae85af00445e942d580222832168c01113b10b1e0088af68583004451d42b58022300214fc011147d0a3e0088bc4851b004451b428b80222d82140c011149d09fe0088aae84f70044543427780222a4a139c011134109c6008899484cf00445e6426380222ed212dc011174508760088ad483f700445cc41d9802229ea0b9c011162905be0b98085063a05ba0dccc9705ae2882073c9c1137207ec0078a4303b2291c24589c1137207ec0078a430372039c10e81d9148e096c13188a911a6124c32189291bb63f92131c0111f66293a12dc011138206e407389b903b207ec0078a47085a293c7a5801909263d2423688a8843b00444dc89c103b207ec0078a47085a293c0dc80e7149a00fc2b98a43091622447a58493115107ee0ec8a5703f6122c52941fb938229040ec8a57020226e480a876f00221ad452f90531371076600889c10372039c4dc81d502fa0c34454805b001e04d45278a43149a11b40ca41b9938206e46098a44837327040dc8a4103b24c2452b41d9802227040dc8a5f0c5207620dcc011138218a40fd81b903b31b640be88a883731a5c4e080e7001a291c00881fb1382003452190551c65039e5308a51001e29f2045c15302ae039c04541878392055a0aacfad095904f690d84ac827704ec7fa41218022040457d40a5849a177a026c67702a9012e7888f1307c637d2008c479183e3e641bf8f97027a00440dc81870892012c052937d0c5201c425684a903da11ec10e80c905fe0ba487681d90242013210ec479183e096c3ab4187983e06e410e8f9900960dfc23c84ad095210ac23d80a500224df40c3893916422a2c4fb8bc8830f18745918a8f030e26720dcc47926ae0874052932126fa06e4684830f02ae008413141b9a6fa11e40a8815301960e840dc425b825606e210ec473263e307c7cb847326421a4c10e84910272098c0ab87571a12096a131d28d24de0c1a12dce15049108767b993530d29053e88291cd029d066e0cd889f1d4e0f8c6ee41d383a62d842438b76834f069c66d85eb22ad086e1b982c111d1081e30b904c83f3126c01d41c18446330a0d2caf91362300431b8b3c8337227c1f083e71bc105f62488475233e058c23a919f092216ec1c5416b82d634b475e416b82fa05ac7174163a19206220aac24f05d60f0c3d981a107864caa030c12b00c1046638e82b0817b) (ReplayFast.packedGroup 6 0x192c6e5913f1b75001e5978003800207a4025807105ee00cc104823f044600e40058161000e1f94001894100fe35f40f081df005e01045f18285006a05fc6e980091b7e00846e1835717a900860958b06801300bc3db81bf0d8e0022003cc291fda410a001c03900160584019823f02f6000411182410412012c5f18071002e0bdc3f289411a3e01fc0f08285006a07440bf8dd300a6000c6e18dbf03a200bc020834907f6044c35f8006801700cc11f817b0072000411182410412012c5f181e900e2005c17b8c8d004235143f2802f1282347c6d0807d013a1b1c39d86d10dba22bc6f380431d7e014c75b80550206002c0018eaf0692227419981d109c63e7474540038b4e087c112855500061f6a02acc8d07e214941af82931d5a1552029c36b00c1010e02081df1ab633ec75982951d6d00e671780010066088c69d80b70412012c5f187e51afe01f404e8899239d00ce3f2804b00a6015471b81d1008638bc0198d3b016e00bc5f18a5b00a600cc69d800103d20bdc02f803900ae394c72b920d06ae397a02fc045019a09146798385075a101472c4057808a07a401c849f1ca501560f0800080a700040f0804b00a60744142804b00a607440ef8ef9197200040f480c5048e48742dc809080a7014c025800100ae365c02a829702b20a147f68e6e80ab012c00080571f1a098402981e900be0154123405f815a1bca02bc053008200cc0258be3000207a402b8d3519ea091c68a80ad019a058403f8cf3005e06045f186e30dca356c8f28d7d09aa36ea02bc04b0002091402a829703c202a4142405580a600cc025805512821bcc038892d05c20b4202ac2450151014e019804b17c6000417b80210fca0004025805303a2078474540539a8a00bc4a080531d660104000804b00e205fc6f380551d7e015c1a3834d1d5e3aac184914880af00bc39182610706344c75540559d6635144a0802f0002012c17b84fd06aa3eec3918ffd04c20e0c02c922f1d5633d4015832080a7010400081e9009601c417b80cd241a091c75f81df02fe379c02c8eb71ffa0d5c7dd403986860d4c1aa834d0092395c6be8e4d0256135410a40338066000402582f70382021401c805303c200d402a88cd017901560588161000a2f8c71b81d11ca6464c25f85a903023aa43718e4d0e8a135472f83550a26398c5d44053810a00040e08033009601c401c8d1f010e05149098dd923263e746e9828504d60b4a01ccb95004637ea019c00105ee38bc010808504b200040e0804b00e20bdc6f3818f01a22d6c0ef81d11d7e3a2c28a8f9c804335ec6644001809601c400b82f703460084743826903ae00e402a80570002351402f8de7006602d471780d122b233247da80231c7500ce01082f7002e012c0d1803900aa015c0008d450192014c0388e8704d200cc6468eb7067e0d4c1a48eb31d5e45541b285a1081502d6025802105ee017c00b81a30072015402b80011a8a03241a18c8d024e432402481c703e23acc1aa8ebe80bf017c01082f7002e012c0d1803900aa015c0008d45028a01ee0428d1e80bf008417b80170096068c01c805500ae00046a280c900a60d0c0388e8704d200cc8e68123009207c475f833f0696104475740019d0e075c0388269042e000438e82ad0562192c1c482bf001a188c1b0403980420bdc02f8039050e095c3bb807b165e332203dc05f004201c417b8039050e3a1c12b87771d16012c0eb826900f60ab45978be280f7061438d86f50375017e025802105ee017c1c482bf0219017e02580211d0e01c4134831b00be01c40108e87042e35140258269191a068c00b82f7010a368405a8eb305ea0b3c0c88cc91369017e00b82f500423a1c03882171a8a012c0eb8085000a017c0bc80711d0e09a40eb82171a8a017c75c846f1379017e0a4814b1cd603046f34021809601c4114826903c6043415f811d071e08a403d810d009601c4134831b045201c4025826903c6075c02f80210de5017e48e804a804301c403d801703460504010813f00be0532010c01702d6008202fc62f0d0208a40388219042e047c025826903c604740d1801705d2121c36c8cd90f5603d40c084690fe634dc70586df02a23fbc04287430262017c1bb8dd3059e109c7018e0707e237941988e04829b01c4114804b04d201ec4de411f809601c411481e3023a0bdc597811f00423fb40a2807f042e08340c0411f965e012c0388269002e3ed40b582f503063fb40a282bf00fe085c17187d1033901ee17b803904aa0432010c11f02ba00840d18e3a8043012c11481e3002e0bd415f807b029a008408f8d1f0d02068c1678ee503950536038814d04422cbc10b81ae823f005c17a82bf03c6012c0388229018a0214053807b0442085c69e814d02b22cbc08f41e38fca0e2a0c8d15503c6064429c8cc2871725040d18dd9016230a400b82f5059e342468f42cfa2aa2cbc0e382cf1dee14e469a41c782a215b40e340018dd62264134821700020272114c7e51b4a0e540d18b2f0452432419342299b4a056c73641a380960bdc104823b0482043415f8229000a0e241c5811d0162068c038839104d637bc597839582c238d21c8c0b1023a0afc1048071071f0b8c39991ce834701c4019826903ae0b8c39a871f0dda1afc158819d0346445c1a1864b0a16060c25f85370eee))) (q (q (ReplayFast.packedGroup 6 0x62405ec0b7088e04b401040b386de0b0204fc6430385024603287190041013e3f28c99018100b610082bf04120974016826124a6388c12a8001106a0c540f0807101ae0b8c39a87370da21c140108dab009e02141428dd3046e03bc6bf404f8402388c0008315009e006499e402d840203fc086825d057e082400480910152078403880d702160a1405981cf04721c0c39982e501fe08c406a8201021a097400480bd005a027c053810b100103fe118812b01fe006c51240ff826604c407f806b0256006c23788e9032a2d32099c0ff1ec6000412e846f046904ae07f806b0ae6165c099812b05d240647b1813105e22b8c243846f0d7104ae09d90191ec604c4095933b05322b8a09dc00103fe035a099c0ff02660ba480c82a7067504ce07f806b083a1fcc35a934d08d205e417940ff829608c407f82ed058e04cc2418306826718d411882ed0b2e1ba412d40ff829608c40a4860b02b204cc0ac814d0296052407f850509fa08c412e832b04ce092c178858d083a280c09f87f5261204ec38a82d90536191c0db84f9034e0cda07fc50f0a0a18a430585970412121c99486e90fea1c2c38a87910cae087412582f121fe0a6c0d98175086603fc3c084f10de2067c13a4159829618a40a485970462066415184870dd208720a6c1490c16052c2cb8231041205340cc82ab05520a8c243833506720cbc99485750a061fdc3cc81bd0b620eb4383414d846204cc281814c826704cc40f82f106550536118832f05ae0bc423181fa8297006c14f414982962704118814882972704118801b029633c44e2414b80d6006c17987e1200a3d6c20e8a9514fa1f8c5364149803609fc314859704ee121c37481d8827f17ac2f991d6826f000416641338b2e121c32a412b81aa08141764127810602ba06fcb2f02a2037c98741239caa3c9477a8ee91942382208cccbb0231047e597820e823b05f45bf4119a362387a08bc43b0175032e09b830e8173165c05c892d001a002c0dc405780420aec04580cb2426046c3ab400380ae000a016c02d0005044e115800280130024001410f8b5204ca070c5a901c104361478002820716a4161401f803e000a05dc5a9017503e62d481f881ef082c00140f5839a000a079c251000503c62d4824881d306ac001406580ca000a069c1b1000501462d4805081a305b400140cd8b520e82064c5a10005014e0298002818b266c00140c19842000a05ec6fb000502de4cc8002816b16a466240b18b522aa2056c5a91a69028e2d48cf4813b229c00140978a3e000a04ac77b000502469248002811f0c340014087847a000a03fd233000501f62de800280c7168c0014061876a000a02fc3b3000501662e6800280af002417f405588ba0252002c16d0009014e00486f8809707cc0d2403186f2065a017c57f02cd005e23d8188802719e40f340039412000c4ea8031002e012c0174003851a11c402989d50062005c009800301e600bc1468055035210ac24c818880ab002c5474053802e00bc4ea810f0006287a019c2ef0569000e001803280974c2451a40338026005c5fe803316320eec031802f13aa18d4146860f0ce643e43fa8771268228d40058a5d221a32744f3900f165500ce4ea8017005e004c01987130fe61ea45aa824f0c6a040414e803585420082019c9d5001e28d40058475002e00bc31a8013051a1ad401a80330087109c01dcb2f02a100d61468a8505ba097a019c24f0c1e19cc1dd810118c61f1a00bc031002e004c50f8289092600ac8438341145e2d144fc40318026284a00bc013051a006c0188b19002e2754542800f001628d2018c28d0c1e00c448b89d48063006c02d402f851a00bc5ec801301e62382017c003005e002c1f5402f96722aac5fe828d05ba004c5e083c113a9005e09a81b505ba09342a0853f05921cbc9344013805e0a3423689d50026005c95b86b70ff21ea451c402f82fa287a010c0210605005e009828d10be2dc2009c2c3146a006c4d3400b994e000448a40098486002400b80348013000417e800b0d2e004c12181cb005e034c76580f90062023c08b8359001100c6120803118b500be23a80328017000417e81070026090c01e801f001600bc15e403983ba0df201ac02f045d00ce1208c5b095a00c60fb8058805f000417e824102520c9a010c00105f9005e00080e905f9002e00982431d9500261b6837b0756028a003c4a91a1207b2002c43b0075000e0bc813f080a09e2000c7e50002000c6bd804b00e2005c17b8005000e002401082f5001602bc864821f21b500860018b2f0312000c00080210032094a010c223064d0026340867f191a32e408e80b102b605a40e88c731a4a037c0a180f1010e346460c8009005e311c8e6841917663412005c1271dca03dc005400984d600241bf842f112900260188a5a800f012c00080031af6369c0e88da1023a001c61481e900e2005c17b8021165e0bd404b8d69109209ac9178009004e3b946e14021928202f46ec400b804e48ba004c031000a346c6e584d51b760d3c1f28c32800f012c6d0811d000a000c00081e900e2082411f8223128234c40f08da703a2001c6df8d6b1b862cbc6b4826b18820dfc141842f0231001e025800103c2369c0e882231a62250412082091b42047403880071ad209ac141871d000a3104158834b068a) (ReplayFast.packedGroup 6 0x40142a5817502e249a203dc2bf007900ee02280b3007605e4192804f08c60b5201dc59708d211d404d842b0076013c01680cb0042107415087f315223fbc2e986091406121c7d3403b88ea11a42cb803b038a037201dc30505b612240b94029805211a40a980fd00f500c602f8033148900a609880fd200200a402d8471002e00c40be803b06b21b3418d8319040e1a842a6815e807711c4040403188e211ac192402980b6005c16a89b90afe184416e811920dd005e005802d00fa01040be802908d203c40be8029003a105c10892eb002e021405a8d1f06b60514018803b0209005e010815702a604f400b400f801e34aa026c00f0099022e007811c8103003c090403d801e00f2008c00f002101fe00781d280fb003c06d4079801e050203bc00f19d901d600785ca80e7003c225406f801e14d2034c00f05490196007925880c7003c92e405f801e2b5a02ec00f15f1015e00782f480ab003c58f4053801e2a22028c00f1679012e00784988093003c4e24047801e2892022c00f053d010e00789a2807f003c53e402f801e262a012c00f162d006e0078b4c8027283c007c02500e2003c00981ea802f084c6d5400f801e004c041867d00d202bc0254013820e010c0078083003619f435186a510f209f400c8045042203ac045815504b1003e021869700360144007803f03d600640708021234e0354400400f8206003c43c811500d23f3c6998020801f006c029801b007e19f4021810703d603c404d800f005e1a8c02b400f8036004c007803f008e010c00b8fb30565003e00d864b0086003a023c27105c20b7c52b40298052008201cc7c90d420ca201bc021005700a409691db005600a48ed8091005200dc250849f01ee0e4a01bc029006e00e4250849f01ee471418f40398052476c0484037805204b48ed802ba4520242014d1db0052128424d8475007e42b401c813702c900a60968029088e0d8c91491db073200ac10880851afa33cc1098048805704b41858029856e00a41b381ec805300dc15b82b90cc6197401f91db1ae6011c221805506264b949418029005649bc02e85571a1e487c1c281ad0142353202ec17705fe0b2c0a84055a3b635bc1c383811a9a030c6e08d0f024a058405f4037856e04b401b40478886011a028c013053d013623d802706f9004e0298043020e0ba402d82d106320c9402884810c760404009804d058217540d040538086040c007c00f00b501461b88373051500d601a90fe8087124c0134007800e129a01dc02b0315000e17f8003007600b411d823f00ba010c028403b80763fb400180531ac100ee01d801902dd00ee01d9289123d013e02a804f0176017c174804f02c9017e174804f219205ba02ac2e90005014e81e8ef7015a0be2027c2e90006013c07c802d05d20bfc01080ad03de028c0588d1504a623f2027c2e905fa006415d82e9009e245417f803701e2010c08740378886198c32e803703d9013e07a80f2809316b406b4045892a00fc01240438002425401085eb0be60aec03c86668083009c2488475008601041188d61004a0bd2020c475001205540138085092201040398e15016e3fac7e48048808303dc75c80270922127c2228045009e038c72c87e50222025c02c92e50226035c75c8f451e26396479b81db00823aa200ec02701f205e42498491003a283c25680cd06d2485405a814f018e20049788d1f07c604e46e980fb001611c41b0401d89fa009c248847b00a60074879858b159900762ba801c80a7165c01380f909fa124423d857500a601543198699003b1fdc3cc801c80ab13f418b82650f7a1ee43c18f5b08064c4c994826306a2145c50a4053a0a602043f08f5b1306162c0bc822c803b00740de4045900244141c6402782fa008e23a802704da008c05380c70951009e022826d004e0424845401d874a03c2009c481026a0f0c316824f009a040417581fd0e261dbc113400f805e006c33e800f026a041c43c849501760ba42d2804b0856049c0ea80130ae641bc073401385aa0c7418d83bd0025003e00d80dd005e280c0078ac3005e0fc433e8879092a169405d804b024e26f450e883f107a0b7400e404b808a400403b402f858228842b989fb0972282a012c01b00fe00640178151011e47340178009004a064c02c402580ca002403f8019011e018c02581551f5a224c05480ab016e014c0378025013e14ca025c08f239a347c017c10700fe1a8c00c808f0cfa00bc0a2808b004100be03f8019009600bc04e8063018a1d5a017c10700fe1a8c33e809500c6006402584ad00fa151402f8cbf00aa0324049814301b20c8473d884301060abc0fa84fd011e477409e808d24260824017810705d2023c04a806503ca039c7fb80bd016615fc06a889b0246051c03a83e504de3b8205ecdaf0c4203541ba402f80fe012c04a8cbf003212b402a867d0192024c08386a300c601f42a2805f02860364190808309fa023c8ee8e7b08f60ba40cd8a0306e601940738ff700ea0dd416e802e811b01fc33e80950032012c2568cbf00aa03240498f4c8097012c03f801902ae012c03f81070d46006404a867d011a03aa048c00900b10236041849f022a025404780d301223b32025c095028a0364046811500fe127c02c80cf0096008203fc08f031201fc00480bc812b124c0048095011e)) (q (ReplayFast.packedGroup 5 0x2c00080028017002c002800d00ae2454034400180160014006800100e2329c03c400b8022003c002800d00160394010801300a600e401591a700aa1ed416e813d1b5d004e00680210576002c21d80f101da072481e8157014202d4148835b0f1a17e2008c471001e001404580d4801f00141f88011002e11bc2388039140600fc012805f004201bc007802900460b7431d82a1005611ec8d38063003643fc71f859906e20e9c38b87130eaa02941f9839c80230fc4002800d01ca00e4010802b01e201dc02b91a71f5a3a72002c00502fa004c18c800500420a84008801d004e11ec177801313061fd438a824d21fe0b4200ec013000a05f400882ef001a002c188827b08621fd438a802105420cf487f828080270034002817d006e03c41d2802708f60044177800b0066260c3fb87f50fe61e6438a86b5097a13f433682a120a600c4537824f21fd001600882ef057e003400580130b2e0014173801d0066260c4a587f50fe6008438a86b5128a29241508635053a00a4033401d801a11ec08b812e800b004c2cb807f000a3e4c195400580260034017828b000a00440058277049a0bbc15f87f70fea1fcc3a687150e4e4c9c139802101be0cac1508635053a00a46a087b50132061a008c011007a00dc01a803b001a002c00e866d0542010c1ef87111569010e3fa87f30e2a1ad48298ab3161633845ae90fe802300f401a800d01ca004201ec03500760034005801302fa29643088ab701aa325a01dc00d0026013c1188039031a280c23d860f13061fcc35a82f2806b004c01a8231064900e6118802e806b003400580130b2e0bec16d817d009a0c041ae832d0072092c3fa87150069004e2248013005f00dc02580ba8027004c006843b000a03840108233207a2002009c2a708d60b52008c0370096129a006c03b001a183c162400d802200ec01e80130fe61ad4486934d005e004401e803b00b6003405c8088801b00ec02d82dd002200f400987f30d6a005c00689c0807b013c366400d8022165c01d805b05ce003416e803d20a624ca01ec017136900be11882f2802700443738983083a11ec243802716bd004600980110d0200bc041803b0ae6010c19187e1200a4ac447088e9007a05c404d80af1c5d010e0088231008d0046008805a807b414c3f090050fce1d9c3f4874d08e2086c3d04011802200f402e4011857e00ec017807305d600f4008806500ae005c11f8f2f01f205ec0b1816e807b0afc03a402f80f600bc02881ff0006080c010402f809200f4118802d009e00ec035803b0ae619cc03882e1005e24b4021862f04960c8c23683bd0fce1f8441487d90e2a) (ReplayFast.packedGroup 3 0x90002000c0038005001601047f889bc8017000400280030012001c0208a6509ae290a003c003009200160038001000900260038001000a000c18d400780020022001c001001a000c068803701d1000e000800d0012016403082610006062425080211d96021c3ab800702a644b408f400380020034004805900320184130802100061d5c094800b0236484a005c01900420984005400d801a0084007806d025a04a400a875700070004001400f804207cc13082bd001b000408980208017061c0a94005803e0192001c00905fe00b402b400180020014022400180e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27082 : (runProg 6 (evenMask 217) (s27082,get4 s27082 0) p27082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4122 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2212,Z5872,Z2212,Z2212⟩,⟨(R u121 Z2945 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4348 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1329,Z5384,Z1329,Z1329⟩,⟨(R u15 Z2414 15),(R Z6322 u80 80),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4696,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5534 u103 103),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2668,Z6646,Z2668,Z2668⟩,⟨Z3534,(R (R Z7677 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5149 u106 106),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u38 Z1935 38),(R Z5763 u106 106),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2762 53),(R Z6917 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4187,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5289 u23 23) u87 87),Z1105,Z1105⟩,⟨Z2237,(R Z6042 u80 80),Z2237,Z2237⟩,⟨(R u121 Z2979 121),(R Z7193 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4520 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1394,Z5408,Z1394,Z1394⟩,⟨(R u112 Z2491 112),(R (R Z6400 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3237,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z566 4),Z4727,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5560,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2704,(R (R Z6698 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3585,(R Z7744 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z888,Z5170,Z888,Z888⟩,⟨Z2001,(R Z5785 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2833 117),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4224 u23 23) u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1223 96),(R Z5313 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2278,Z6158,Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R Z7253 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4580 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1455,(R (R Z5455 u91 91) u103 103),Z1455,Z1455⟩,⟨Z2573,(R (R Z6490 u64 64) u128 128),Z2573,Z2573⟩,⟨Z3355,(R Z7491 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z645,(R Z5073 u91 91),Z645,Z645⟩,⟨(R Z1817 u103 103),(R (R Z5708 u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2725 53),(R Z6787 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3637,(R (R Z7829 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5205 u23 23) u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u57 Z2093 57),Z5813,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2901,(R (R Z7026 u64 64) u128 128),Z2901,Z2901⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4275 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1288,Z5339,Z1288,Z1288⟩,⟨Z2344,Z6226,Z2344,Z2344⟩,⟨Z3093,(R Z7298 u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z427 65),Z4630,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,(R Z5482 u91 91),Z1518,Z1518⟩,⟨Z2611,(R Z6550 u94 94),Z2611,Z2611⟩,⟨Z3470,Z7542,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z710 15),(R Z5104 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1857 68),(R Z5730 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),Z6885,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3696⟩,⟨⟨(R u68 Z999 68),(R (R Z5226 u23 23) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2147,Z5855,Z2147,Z2147⟩,⟨(R u57 Z2929 57),(R Z7077 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4134,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1076,Z1076⟩,⟨Z2217,Z5978,Z2217,Z2217⟩,⟨(R u57 Z2949 57),Z7163,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4361 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1336 u94 94),Z5389,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2418,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2418,Z2418⟩,⟨(R Z3181 u64 64),(R Z7420 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4709,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5541 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,Z6666,Z2679,Z2679⟩,⟨Z3563,(R Z7691 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z833,(R Z5155 u106 106),Z833,Z833⟩,⟨(R u38 Z1945 38),(R Z5767 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2783 117),Z6928,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4194 u23 23) u87 87) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5300 u23 23) u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2241,(R (R Z6100 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R Z7198 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4551 u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1409,Z5413,Z1409,Z1409⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6422,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R Z3259 u128 128),(R Z7464 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4732,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨Z2709,(R (R Z6710 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3593,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z899,Z5185,Z899,Z899⟩,⟨(R u38 Z2034 38),Z5790,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,(R (R Z6981 u64 64) u128 128),Z2859,Z2859⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4238 u23 23) u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,(R Z5319 u91 91),Z1235,Z1235⟩,⟨Z2295,Z6170,Z2295,Z2295⟩,⟨(R Z3050 u91 91),Z7262,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4587 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1472,(R (R Z5462 u91 91) u103 103),Z1472,Z1472⟩,⟨Z2585,Z6508,Z2585,Z2585⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z687 78),Z5079,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1827 4),(R (R Z5714 u103 103) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6800,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3672,(R (R Z7845 u64 64) u128 128),Z3672,Z3672⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R (R (R Z5211 u23 23) u87 87) u91 91) u103 103),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2105,Z5824,Z2105,Z2105⟩,⟨Z2908,(R (R Z7035 u64 64) u128 128),Z2908,Z2908⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4291,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1299,(R Z5369 u103 103),Z1299,Z1299⟩,⟨Z2348,(R Z6234 u80 80),Z2348,Z2348⟩,⟨(R Z3100 u128 128),(R Z7304 u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z436,Z4646,Z436,Z436⟩,⟨Z1553,(R Z5496 u91 91),Z1553,Z1553⟩,⟨Z2635,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2635,Z2635⟩,⟨Z3488,Z7557,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z714 15),Z5109,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1863 68),(R Z5743 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3712⟩,⟨⟨(R u68 Z1008 68),(R (R Z5231 u23 23) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2157,Z5860,Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z7087,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R (R Z5277 u23 23) u87 87),Z1087,Z1087⟩,⟨Z2224,Z5994,Z2224,Z2224⟩,⟨(R u57 Z2953 57),Z7180,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4366 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1340 u94 94),Z5394,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 Z2428 112),Z6354,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7443 u64 64) u80 80) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4718,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),(R Z5547 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,Z6678,Z2684,Z2684⟩,⟨Z3572,(R (R Z7726 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),Z5161,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1978,(R Z5777 u106 106),Z1978,Z1978⟩,⟨(R Z2805 u102 102),(R Z6935 u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4210 u23 23) u87 87) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5305 u23 23) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2258,Z6118,Z2258,Z2258⟩,⟨(R u57 Z3010 57),Z7204,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4560 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),(R (R Z5420 u91 91) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6434,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,(R Z7476 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z599,(R (R (R Z5062 u23 23) u87 87) u103 103),Z599,Z599⟩,⟨Z1787,Z5576,Z1787,Z1787⟩,⟨Z2715,(R (R Z6730 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3598,(R (R Z7795 u64 64) u128 128),Z3598,Z3598⟩⟩,⟨⟨Z914,Z5191,Z914,Z914⟩,⟨(R Z2055 u48 48),Z5795,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2881 u64 64),(R Z6998 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4246 u23 23) u87 87),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1253 57),(R Z5326 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2319,Z6184,Z2319,Z2319⟩,⟨Z3072,Z7281,Z3072,Z3072⟩⟩,⟨⟨(R u1 Z389 1),Z4600,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u94 94),(R (R Z5469 u91 91) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2600,Z6526,Z2600,Z2600⟩,⟨Z3415,Z7520,Z3415,Z3415⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z5087,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u4 Z1834 4),(R Z5719 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3680,(R (R Z7851 u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5216 u23 23) u87 87) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2126 121),Z5829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z7042,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4305,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1310,(R Z5374 u106 106),Z1310,Z1310⟩,⟨(R u38 Z2365 38),(R (R Z6290 u64 64) u128 128),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3105,(R (R Z7342 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z462 u14 14),Z4680,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u15 Z1572 15),(R Z5502 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2659,Z6606,Z2659,Z2659⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5138 u103 103) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5749 u103 103),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2754 53),Z6908,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3719⟩,⟨⟨(R u68 Z1015 68),(R (R (R (R Z5258 u23 23) u87 87) u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4182,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,(R (R Z5284 u23 23) u87 87),Z1094,Z1094⟩,⟨Z2233,(R (R Z6028 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2973 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z228,Z4400,Z228,Z228⟩,⟨Z1352,Z5404,Z1352,Z1352⟩,⟨(R (R Z2453 u79 79) u103 103),Z6372,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),(R (R Z7450 u80 80) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4722,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u38 Z1724 38),Z5555,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2696,(R (R Z6688 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3579,(R Z7738 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z879,Z5166,Z879,Z879⟩,⟨Z1986,(R Z5781 u106 106),Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6940 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4218 u23 23) u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1208 u32 32),(R (R Z5309 u23 23) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2273 112),Z6140,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3014 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4572 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1438 96),(R Z5428 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5067 u23 23) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1813 u103 103),Z5583,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),(R Z6749 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R (R Z7816 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z926,(R (R (R Z5198 u23 23) u87 87) u106 106),Z926,Z926⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z2892,(R (R Z7008 u64 64) u128 128),Z2892,Z2892⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4256 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1271 121),Z5332,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,Z6214,Z2325,Z2325⟩,⟨Z3076,(R (R Z7289 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z418 65),Z4617,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R Z5473 u91 91),Z1499,Z1499⟩,⟨Z2607,(R Z6534 u94 94),Z2607,Z2607⟩,⟨Z3422,(R Z7527 u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z706 15),(R Z5097 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1848 68),(R Z5723 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3689⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5220 u23 23) u87 87) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2138,Z5834,Z2138,Z2138⟩,⟨(R u57 Z2921 57),(R Z7053 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4312,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1316,(R Z5379 u106 106),Z1316,Z1316⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z6302 u80 80),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7369 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4686,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5507 u91 91),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2663,Z6630,Z2663,Z2663⟩,⟨Z3505,(R (R Z7632 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z722 15),(R Z5145 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 Z1914 117),(R Z5753 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z6913,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3725⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5264 u23 23) u87 87) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2196,Z5868,Z2196,Z2196⟩,⟨(R u121 Z2941 121),(R Z7131 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4124 u23 23) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2213,Z5954,Z2213,Z2213⟩,⟨Z2946,Z7146,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z186 1),(R Z4352 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1330,Z5385,Z1330,Z1330⟩,⟨Z2415,(R Z6326 u80 80),Z2415,Z2415⟩,⟨Z3158,(R Z7400 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5538 u103 103),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2671,(R (R Z6650 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3546,(R (R Z7681 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z5151 u106 106),Z811,Z811⟩,⟨(R u38 Z1937 38),(R Z5764 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z6923,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4188,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R Z5290 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R Z7194 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4532 u103 103),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1398,Z5409,Z1398,Z1398⟩,⟨(R (R u112 Z2501 112) u128 128),Z6402,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3256,(R Z7461 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z574 68),Z4728,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1762 u106 106),Z5562,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2705,(R (R Z6706 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3586,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3586,Z3586⟩⟩,⟨⟨Z890,Z5171,Z890,Z890⟩,⟨Z2003,(R Z5786 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2834 117),Z6948,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4230 u23 23) u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1226 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u112 Z2285 112),Z6162,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3036 121),(R Z7254 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4582 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,(R (R Z5456 u91 91) u103 103),Z1469,Z1469⟩,⟨Z2576,(R Z6494 u94 94),Z2576,Z2576⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨(R Z651 u79 79),Z5074,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1818,(R (R Z5709 u103 103) u106 106),Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6790 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3642,(R (R Z7831 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5206 u23 23) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,(R (R Z7030 u64 64) u128 128),Z2904,Z2904⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4276 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1291,(R (R Z5363 u103 103) u106 106),Z1291,Z1291⟩,⟨Z2345,(R (R Z6229 u64 64) u128 128),Z2345,Z2345⟩,⟨Z3094,(R Z7299 u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5485 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2613,(R Z6562 u94 94),Z2613,Z2613⟩,⟨Z3471,Z7544,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z711 15),(R Z5105 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1859 68),(R Z5731 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z6886 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3697⟩,⟨⟨(R u68 Z1002 68),(R (R Z5227 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2149,Z5856,Z2149,Z2149⟩,⟨(R u121 Z2930 121),(R Z7078 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4135,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R (R (R Z5274 u23 23) u87 87) u106 106),Z1077,Z1077⟩,⟨Z2221,Z5982,Z2221,Z2221⟩,⟨(R u57 Z2950 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4362 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1337 u94 94),Z5391,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u15 Z2419 15),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3183,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4711,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),(R Z5542 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R (R Z6669 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3566,(R Z7693 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z5156 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1947 38),(R Z5774 u106 106),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u117 Z2784 117),Z6929,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4196 u23 23) u87 87) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R Z5301 u23 23) u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,Z6102,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z7199 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4552 u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1410,Z5414,Z1410,Z1410⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6424,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨(R Z3260 u128 128),(R (R (R Z7467 u64 64) u80 80) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5057 u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1771,Z5573,Z1771,Z1771⟩,⟨Z2710,(R (R Z6712 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3594,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z908,Z5186,Z908,Z908⟩,⟨Z2040,Z5791,Z2040,Z2040⟩,⟨Z2865,Z6989,Z2865,Z2865⟩,Z3795⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4240 u23 23) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1239 57),(R Z5322 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R Z6174 u80 80),Z2308,Z2308⟩,⟨Z3052,(R (R Z7264 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z373 68),(R Z4588 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1473,(R (R Z5463 u91 91) u103 103),Z1473,Z1473⟩,⟨Z2597,Z6510,Z2597,Z2597⟩,⟨Z3380,Z7510,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z696 78),Z5080,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1828 4),(R (R Z5715 u103 103) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3674,(R (R Z7847 u64 64) u128 128),Z3674,Z3674⟩⟩,⟨⟨Z970,(R (R (R (R Z5212 u23 23) u87 87) u91 91) u106 106),Z970,Z970⟩,⟨(R u121 Z2121 121),Z5825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2909 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4292,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1300,(R Z5371 u103 103),Z1300,Z1300⟩,⟨(R u38 Z2353 38),Z6242,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3101 u128 128),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z440,Z4648,Z440,Z440⟩,⟨(R u15 Z1565 15),(R Z5497 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2645,Z6578,Z2645,Z2645⟩,⟨Z3489,(R (R Z7563 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z715 15),Z5112,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u68 Z1864 68),(R Z5744 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z6902 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3713⟩,⟨⟨(R u68 Z1010 68),(R (R Z5232 u23 23) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2159,Z5861,Z2159,Z2159⟩,⟨(R u121 Z2934 121),Z7089,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4155,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5281 u23 23) u87 87),Z1088,Z1088⟩,⟨Z2225,Z6000,Z2225,Z2225⟩,⟨(R u57 Z2954 57),Z7182,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4368 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1343,Z5395,Z1343,Z1343⟩,⟨(R u112 Z2430 112),Z6358,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7445 u80 80) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4719,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1703 65),(R Z5548 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2689,Z6682,Z2689,Z2689⟩,⟨Z3574,(R (R Z7729 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z851 65),Z5162,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1982,(R Z5778 u106 106),Z1982,Z1982⟩,⟨Z2806,(R (R Z6936 u80 80) u94 94),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4212 u23 23) u87 87) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1128 u94 94),(R (R Z5306 u23 23) u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2264 u48 48),Z6122,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3011 57),(R Z7205 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4567 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1431 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6440,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3321,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z611 15),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨Z2716,Z6740,Z2716,Z2716⟩,⟨Z3599,Z7801,Z3599,Z3599⟩⟩,⟨⟨Z915,Z5192,Z915,Z915⟩,⟨(R u112 Z2073 112),Z5803,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2882,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2882,Z2882⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4248 u23 23) u87 87),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1254 57),(R Z5329 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,(R Z6194 u94 94),Z2320,Z2320⟩,⟨(R Z3073 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4603,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u94 94),(R (R Z5470 u91 91) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2601,(R (R Z6529 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3417,(R (R Z7521 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5091 u91 91) u103 103),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u4 Z1836 4),(R Z5720 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3683,(R (R Z7852 u64 64) u128 128),Z3683,Z3683⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5217 u23 23) u87 87) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z7047,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4309,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1311,(R Z5376 u106 106),Z1311,Z1311⟩,⟨(R u112 Z2377 112),(R (R Z6292 u64 64) u128 128),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z464,Z4683,Z464,Z464⟩,⟨(R u96 Z1583 96),(R Z5503 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2660,Z6622,Z2660,Z2660⟩,⟨Z3496,(R (R Z7587 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z719 15),(R Z5139 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5750 u103 103),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2755 53),Z6909,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3721⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5260 u23 23) u87 87) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2191,Z5865,Z2191,Z2191⟩,⟨(R u121 Z2938 121),Z7122,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z5286 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2234,Z6034,Z2234,Z2234⟩,⟨(R u121 Z2974 121),(R Z7189 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u38 Z244 38),Z4404,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨Z1363,Z5405,Z1363,Z1363⟩,⟨(R u112 Z2481 112),Z6378,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R Z3233 u64 64),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4723,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u38 Z1729 38),Z5556,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2697,Z6690,Z2697,Z2697⟩,⟨Z3581,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z882,Z5167,Z882,Z882⟩,⟨Z1995,(R Z5782 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2817 53),(R Z6942 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4220 u23 23) u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1219 96),(R (R Z5310 u23 23) u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u112 Z2274 112),Z6142,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3015 57),Z7245,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4576 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1439 96),(R Z5429 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6454 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R Z7486 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5070 u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1814 u103 103),Z5584,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,(R (R Z7817 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5199 u23 23) u87 87),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u57 Z2086 57),Z5809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2895,(R (R Z7015 u64 64) u128 128),Z2895,Z2895⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4258,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6218,Z2334,Z2334⟩,⟨Z3086,Z7290,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z421 65),Z4619,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1505,(R Z5476 u91 91),Z1505,Z1505⟩,⟨Z2608,(R Z6538 u94 94),Z2608,Z2608⟩,⟨Z3424,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z707 15),(R Z5099 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1851 68),(R Z5724 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3690⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5221 u23 23) u87 87) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2140,Z5835,Z2140,Z2140⟩,⟨(R u57 Z2922 57),(R Z7071 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3862⟩⟩,⟨⟨⟨Z175,(R (R Z4328 u91 91) u103 103),Z175,Z175⟩,⟨Z1317,(R Z5380 u106 106),Z1317,Z1317⟩,⟨Z2401,(R Z6306 u80 80),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4688,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5508 u91 91),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2665,Z6634,Z2665,Z2665⟩,⟨Z3506,Z7641,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z723 15),(R Z5146 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1917 117),(R Z5757 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 (R u38 Z2759 38) 53),Z6914,(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3726⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z5265 u23 23) u87 87) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2198,Z5869,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R Z7132 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4126,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2215,(R Z5970 u80 80),Z2215,Z2215⟩,⟨(R u57 Z2947 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4356 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1334,Z5386,Z1334,Z1334⟩,⟨(R u15 Z2416 15),(R Z6330 u80 80),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3179 u64 64),(R Z7403 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4704,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1659,(R Z5539 u103 103),Z1659,Z1659⟩,⟨Z2677,(R (R Z6652 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3548,(R (R Z7684 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R Z5153 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1939 38),(R Z5765 u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2780 117),Z6924,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4190 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R (R Z5291 u23 23) u87 87),Z1115,Z1115⟩,⟨Z2239,Z6052,Z2239,Z2239⟩,⟨(R Z2998 u106 106),(R Z7196 u80 80),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4543 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1403,Z5410,Z1403,Z1403⟩,⟨(R u112 (R Z2502 u80 80) 112),Z6406,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨Z3257,(R Z7462 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z580 68),Z4730,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5563,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2706,(R (R Z6708 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3589,(R Z7759 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z895,Z5181,Z895,Z895⟩,⟨Z2030,(R Z5787 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4234 u23 23) u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 Z1228 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u112 Z2287 112),(R (R Z6166 u64 64) u128 128),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3037 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4584 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1470,(R (R Z5458 u91 91) u103 103),Z1470,Z1470⟩,⟨Z2581,Z6501,Z2581,Z2581⟩,⟨Z3373,Z7499,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),(R Z5077 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1822 4),(R (R Z5711 u103 103) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3645,(R (R Z7839 u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5207 u23 23) u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2100 57),Z5816,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2906 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4280,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1294,(R Z5365 u103 103),Z1294,Z1294⟩,⟨Z2346,(R (R Z6230 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3098,(R Z7301 u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z430 65),Z4642,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5486 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2623,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2623,Z2623⟩,⟨Z3472,(R (R Z7545 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z712 15),Z5106,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1860 68),(R Z5741 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z6895,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3707⟩,⟨⟨(R u68 Z1004 68),(R (R Z5229 u23 23) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨(R u121 Z2931 121),(R Z7079 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1082,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1082,Z1082⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨(R u57 Z2951 57),(R Z7173 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4363 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1338,Z5392,Z1338,Z1338⟩,⟨(R u15 Z2420 15),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3184 u64 64),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4714,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1694 65),(R Z5543 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R (R Z6670 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3568,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),Z5157,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1948 38),(R Z5775 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2786 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4198 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z5302 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2245,(R Z6110 u80 80),Z2245,Z2245⟩,⟨(R u57 Z3002 57),(R Z7200 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z334,(R Z4556 u106 106),Z334,Z334⟩,⟨(R Z1415 u32 32),Z5415,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6426,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨(R Z3261 u128 128),(R Z7468 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5058 u23 23) u87 87) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1776,Z5574,Z1776,Z1776⟩,⟨Z2713,(R Z6716 u80 80),Z2713,Z2713⟩,⟨Z3595,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z911,Z5189,Z911,Z911⟩,⟨(R u38 Z2042 38),Z5792,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2878,(R (R Z6991 u64 64) u128 128),Z2878,Z2878⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4242 u23 23) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5323 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z6178,Z2316,Z2316⟩,⟨Z3060,(R (R Z7271 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u68 Z379 68),Z4592,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1485,(R (R Z5464 u91 91) u106 106),Z1485,Z1485⟩,⟨Z2598,Z6514,Z2598,Z2598⟩,⟨Z3412,(R Z7512 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z5082,(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u4 Z1831 4),(R (R Z5716 u103 103) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R (R Z7848 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5213 u23 23) u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2910 u128 128),Z7037,(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4296,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,(R Z5372 u103 103),Z1302,Z1302⟩,⟨Z2354,Z6258,Z2354,Z2354⟩,⟨(R Z3103 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z450,Z4676,Z450,Z450⟩,⟨Z1566,(R Z5498 u91 91),Z1566,Z1566⟩,⟨Z2649,Z6585,Z2649,Z2649⟩,⟨Z3491,Z7567,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z716 15),Z5113,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1865,(R Z5747 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2752 117),Z6906,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3716⟩,⟨⟨(R u68 Z1012 68),(R (R Z5233 u23 23) u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2161,Z5862,Z2161,Z2161⟩,⟨(R u121 Z2935 121),Z7093,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4168,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R (R Z5282 u23 23) u87 87),Z1090,Z1090⟩,⟨Z2228,Z6006,Z2228,Z2228⟩,⟨(R u57 Z2955 57),Z7184,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4382 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1346,Z5396,Z1346,Z1346⟩,⟨(R u112 Z2433 112),(R Z6362 u94 94),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7447 u80 80) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4720,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R Z5549 u106 106),Z1706,Z1706⟩,⟨Z2693,(R (R Z6685 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3575,(R (R Z7731 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z859,Z5163,Z859,Z859⟩,⟨Z1984,(R Z5779 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2807 53),(R Z6937 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1182,(R (R Z5307 u23 23) u87 87),Z1182,Z1182⟩,⟨(R Z2267 u48 48),Z6126,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z3012 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4568 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1432 96),(R Z5422 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z7479 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5064 u23 23) u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1799,Z5581,Z1799,Z1799⟩,⟨Z2717,Z6742,Z2717,Z2717⟩,⟨Z3601,(R (R Z7807 u64 64) u128 128),Z3601,Z3601⟩⟩,⟨⟨Z916,(R (R (R Z5193 u23 23) u87 87) u91 91),Z916,Z916⟩,⟨(R u112 Z2076 112),Z5805,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2883 u64 64),Z7005,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4250 u23 23) u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1268 121),(R Z5330 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2321,Z6206,Z2321,Z2321⟩,⟨(R Z3074 u64 64),Z7283,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4604,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u94 94),(R (R Z5471 u91 91) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2602,(R (R Z6530 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3418,(R Z7522 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5092 u91 91) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1837 4),(R Z5721 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5218 u23 23) u87 87) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2131 u106 106),Z5832,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),Z7049,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4310,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1312,(R Z5377 u106 106),Z1312,Z1312⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6294 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4684,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5505 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2661,(R (R Z6626 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3498,Z7623,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z720 15),(R Z5140 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u53 Z1885 53),(R Z5751 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z6910,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3722⟩,⟨⟨Z1023,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1023,Z1023⟩,⟨Z2194,Z5866,Z2194,Z2194⟩,⟨(R u121 Z2939 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4185,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R (R Z5287 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨(R u121 Z2976 121),(R Z7191 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4414,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1364,Z5406,Z1364,Z1364⟩,⟨(R u112 Z2482 112),Z6394,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R Z3234 u64 64),(R Z7457 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4724,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1736,Z5557,Z1736,Z1736⟩,⟨Z2698,Z6694,Z2698,Z2698⟩,⟨Z3582,(R Z7742 u94 94),Z3582,Z3582⟩⟩,⟨⟨Z885,Z5168,Z885,Z885⟩,⟨Z1998,(R Z5783 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2818 53),(R Z6943 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4221 u23 23) u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1221,(R (R Z5311 u23 23) u87 87),Z1221,Z1221⟩,⟨(R u112 Z2275 112),Z6146,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3026 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4578 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1444 u91 91),(R Z5430 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6470,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5071 u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u53 Z2723 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3632,(R (R Z7822 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5200 u23 23) u87 87),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u57 Z2089 57),Z5811,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z7020,Z2897,Z2897⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4272 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1280 121),Z5336,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6222,Z2336,Z2336⟩,⟨Z3088,(R (R Z7291 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z422 65),Z4620,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,(R Z5479 u91 91),Z1507,Z1507⟩,⟨Z2609,(R Z6542 u94 94),Z2609,Z2609⟩,⟨Z3425,(R (R Z7538 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z708 15),(R Z5100 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1853 68),(R Z5728 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5224 u23 23) u87 87) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2141,Z5836,Z2141,Z2141⟩,⟨(R u57 Z2926 57),(R Z7074 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4336 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1322,(R Z5381 u106 106),Z1322,Z1322⟩,⟨Z2412,(R (R Z6309 u80 80) u94 94),Z2412,Z2412⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7394 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4690,Z493,Z493⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z5532 u103 103) u106 106),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2666,Z6638,Z2666,Z2666⟩,⟨Z3530,(R Z7648 u94 94),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z724 15),(R Z5147 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5759 u106 106),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2760 53),Z6915,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3727⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z5266 u23 23) u87 87) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2207,Z5870,Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R Z7133 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4132 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1070 u87 87),(R (R (R Z5272 u23 23) u87 87) u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2216,Z5974,Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4360 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1335 u94 94),Z5388,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u15 Z2417 15),(R Z6342 u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3180 u64 64),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4708,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),(R Z5540 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,Z6654,Z2678,Z2678⟩,⟨Z3550,(R (R Z7686 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z5154 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1942 38),(R Z5766 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2781 117),Z6926,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4192 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5298 u23 23) u87 87),Z1118,Z1118⟩,⟨Z2240,(R (R Z6098 u64 64) u128 128),Z2240,Z2240⟩,⟨Z2999,(R Z7197 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4546 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1404,Z5412,Z1404,Z1404⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6410 u94 94),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨(R Z3258 u128 128),(R Z7463 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4731,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5564,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2707,(R (R Z6709 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3591,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z897,Z5182,Z897,Z897⟩,⟨(R u38 Z2033 38),(R Z5788 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z6970 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4236 u23 23) u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1231 u87 87),(R Z5318 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2292 u106 106),(R (R Z6168 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3039 121),Z7261,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4586 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1471,(R (R Z5461 u91 91) u103 103),Z1471,Z1471⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3375,(R (R Z7500 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z685 78),(R Z5078 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1825 4),(R (R Z5713 u103 103) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6798,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3671,(R (R Z7841 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5208 u23 23) u87 87) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2102 57),Z5823,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2907 u128 128),Z7034,(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1296,(R Z5368 u103 103),Z1296,Z1296⟩,⟨Z2347,(R (R Z6232 u64 64) u128 128),Z2347,Z2347⟩,⟨(R Z3099 u128 128),(R Z7303 u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5487 u91 91),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2634,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2634,Z2634⟩,⟨Z3481,(R (R Z7556 u64 64) u128 128),Z3481,Z3481⟩⟩,⟨⟨(R u15 Z713 15),Z5107,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1862 68),(R Z5742 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),Z6897,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3710⟩,⟨⟨(R u68 Z1006 68),(R (R Z5230 u23 23) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2154,Z5859,Z2154,Z2154⟩,⟨(R u121 Z2932 121),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1084,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1084,Z1084⟩,⟨Z2223,(R Z5990 u94 94),Z2223,Z2223⟩,⟨(R u57 Z2952 57),Z7179,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4364 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1339 u94 94),Z5393,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2421 15),Z6350,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3205 u128 128),(R Z7441 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4716,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),(R Z5545 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R (R Z6672 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3570,(R (R Z7717 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),Z5159,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1949 38),(R Z5776 u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2788 117),(R Z6933 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4200 u23 23) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1126 u94 94),(R (R Z5303 u23 23) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2256,Z6114,Z2256,Z2256⟩,⟨(R u57 Z3003 57),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4558 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),Z5417,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z5059 u23 23) u87 87),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1782,Z5575,Z1782,Z1782⟩,⟨Z2714,Z6725,Z2714,Z2714⟩,⟨Z3596,(R (R Z7793 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z913,Z5190,Z913,Z913⟩,⟨(R u38 Z2046 38),Z5794,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2880 u64 64),(R Z6997 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4244 u23 23) u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u57 Z1248 57),(R Z5325 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z6182,Z2318,Z2318⟩,⟨Z3068,(R (R Z7277 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R Z384 u80 80),Z4599,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1487,(R (R Z5465 u91 91) u106 106),Z1487,Z1487⟩,⟨Z2599,Z6524,Z2599,Z2599⟩,⟨Z3413,Z7516,Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5085,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u4 Z1833 4),(R Z5717 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R (R Z7850 u64 64) u128 128),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5214 u23 23) u87 87) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2125 121),Z5827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2911 u128 128),(R Z7038 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4303,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,(R Z5373 u106 106),Z1305,Z1305⟩,⟨(R u38 Z2356 38),Z6286,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3104 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4679,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u15 Z1569 15),(R Z5501 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2658,(R (R Z6597 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3493,Z7576,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z717 15),Z5114,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1871,(R Z5748 u103 103),Z1871,Z1871⟩,⟨Z2753,(R Z6907 u94 94),Z2753,Z2753⟩,Z3718⟩,⟨⟨(R u68 Z1013 68),(R (R Z5234 u23 23) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2162,Z5863,Z2162,Z2162⟩,⟨(R u121 Z2936 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R (R Z5283 u23 23) u87 87),Z1093,Z1093⟩,⟨Z2230,(R (R Z6026 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z2956 57),Z7185,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨Z1349,Z5403,Z1349,Z1349⟩,⟨Z2439,Z6370,Z2439,Z2439⟩,⟨Z3211,(R (R Z7449 u80 80) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z557 4),Z4721,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨Z2694,(R (R Z6686 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3577,(R (R Z7732 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z864,Z5164,Z864,Z864⟩,⟨Z1985,(R Z5780 u106 106),Z1985,Z1985⟩,⟨(R u53 Z2808 53),(R Z6938 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4216 u23 23) u87 87) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5308 u23 23) u87 87),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R Z2268 u48 48),(R Z6130 u94 94),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u57 Z3013 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4570 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1433 96),(R Z5423 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5065 u23 23) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1805,Z5582,Z1805,Z1805⟩,⟨Z2718,(R (R Z6747 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3602,(R (R Z7814 u64 64) u128 128),Z3602,Z3602⟩⟩,⟨⟨Z917,(R (R Z5194 u23 23) u87 87),Z917,Z917⟩,⟨(R (R Z2079 u102 102) u103 103),Z5806,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2891,Z7006,Z2891,Z2891⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4252 u23 23) u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1270 121),Z5331,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2323,Z6208,Z2323,Z2323⟩,⟨(R Z3075 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4608,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u94 94),(R (R Z5472 u91 91) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2606,(R (R Z6532 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3420,(R Z7525 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z5094 u91 91),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u4 Z1838 4),(R Z5722 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3686⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5219 u23 23) u87 87) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2137,Z5833,Z2137,Z2137⟩,⟨(R u57 Z2920 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4311,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1313,(R Z5378 u106 106),Z1313,Z1313⟩,⟨(R u78 Z2384 78),(R Z6298 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7367,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4685,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1637 96),(R Z5506 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2662,(R (R Z6628 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3501,(R (R Z7626 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z721 15),(R Z5143 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u53 Z1888 53),(R Z5752 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z6911,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3724⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z5263 u23 23) u87 87) u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2195,Z5867,Z2195,Z2195⟩,⟨(R u121 Z2940 121),(R Z7129 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4186,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R (R Z5288 u23 23) u87 87),Z1103,Z1103⟩,⟨Z2236,Z6038,Z2236,Z2236⟩,⟨(R u121 Z2977 121),(R (R Z7192 u80 80) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4418,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1367,Z5407,Z1367,Z1367⟩,⟨(R u112 Z2485 112),(R (R Z6398 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R Z3235 u64 64),(R Z7458 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4726,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1741,Z5558,Z1741,Z1741⟩,⟨Z2703,(R (R Z6697 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3583,(R Z7743 u94 94),Z3583,Z3583⟩⟩,⟨⟨Z887,Z5169,Z887,Z887⟩,⟨Z2000,(R Z5784 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2820 53),(R Z6944 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4223 u23 23) u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1222 96),(R (R Z5312 u23 23) u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2276,Z6150,Z2276,Z2276⟩,⟨(R u121 Z3027 121),(R Z7252 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4579 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1447,Z1447⟩,⟨Z2560,Z6486,Z2560,Z2560⟩,⟨Z3353,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5072 u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1816 u103 103),Z5586,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2724 53),(R (R Z6783 u80 80) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R (R Z7826 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z941,(R (R Z5204 u23 23) u87 87),Z941,Z941⟩,⟨(R u57 Z2091 57),Z5812,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2898,(R (R Z7021 u64 64) u128 128),Z2898,Z2898⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4273 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1282 u91 91),Z5338,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨Z3092,(R (R Z7292 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z424 65),Z4628,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,(R Z5480 u91 91),Z1509,Z1509⟩,⟨Z2610,(R Z6546 u94 94),Z2610,Z2610⟩,⟨Z3469,Z7540,Z3469,Z3469⟩⟩,⟨⟨(R u15 Z709 15),(R Z5101 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1854 68),(R Z5729 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6884,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3692⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2145,Z5837,Z2145,Z2145⟩,⟨(R u57 Z2927 57),(R Z7076 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4340 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1328,Z5382,Z1328,Z1328⟩,⟨Z2413,(R (R Z6310 u80 80) u94 94),Z2413,Z2413⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7396 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4692,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5533 u103 103),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2667,Z6642,Z2667,Z2667⟩,⟨Z3531,(R (R Z7666 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z725 15),(R Z5148 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u38 Z1926 38),(R Z5760 u106 106),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z6916 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3729⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5267 u23 23) u87 87) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2210,Z5871,Z2210,Z2210⟩,⟨(R u121 Z2944 121),(R Z7135 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27082 ok27082)
