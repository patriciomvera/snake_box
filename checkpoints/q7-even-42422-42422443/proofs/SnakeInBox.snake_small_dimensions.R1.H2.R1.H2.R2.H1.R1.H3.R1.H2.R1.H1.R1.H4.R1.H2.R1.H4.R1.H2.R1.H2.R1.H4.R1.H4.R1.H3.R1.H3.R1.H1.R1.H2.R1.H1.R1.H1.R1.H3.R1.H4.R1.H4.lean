import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s27575 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 837765193840148526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 84672327663636) (lf 1958115) (lf 1958115))) (node (node (lf 1253521) (lf 1080962875541815348) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1008905279020630068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 16845635616) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 108861718052886) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 1117010363385823237) (lf 10403094675) (lf 10403094675)) (node (lf 170428463513638) (lf 9298194943326812946490) (lf 170428463513638) (lf 170428463513638)) (node (lf 66526963769369) (lf 15235317828) (lf 66526963769369) (lf 66526963769369)) (node (lf 3416479) (lf 122060555943968) (lf 3416479) (lf 3416479))) (node (node (lf 33537050976269) (lf 1080966172666970140) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819308705) (lf 1135039055815114836) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 14899675192) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 9060384773) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 9371873826633658515502) (lf 11879653543) (lf 11879653543)) (node (lf 12248998395249496195084) (lf 1022435872601735188) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 96766955749396) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 1080966174210916410) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9371972909123995729972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 1022424878693253158) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126035161941164210) (lf 7305658335394219212826) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 810731505810817156) (lf 1117018059967332359) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 9150548943038434689100) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 15235481688) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3260687) (lf 14899511332) (lf 3260687) (lf 3260687))) (node (node (lf 14966546575) (lf 1117005965339246620) (lf 14966546575) (lf 14966546575)) (node (lf 14161584323) (lf 8855464099248444571744) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 999883789201260558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457359) (lf 127555966140476) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 136347495137287) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 9150611976940543574062) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 138003474464790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 999917874464882708) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892722831) (lf 1008919575289135182) (lf 13892722831) (lf 13892722831)) (node (lf 1974449) (lf 9150503897146556252218) (lf 1974449) (lf 1974449)) (node (lf 1531272257522401300) (lf 1044959919931719728) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781975) (lf 118757591285786) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 1144046255204073477) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9371909873022863589454) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 5682263784414951669772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522845) (lf 118758396592166) (lf 3522845) (lf 3522845))) (node (node (lf 1297089471455625232) (lf 1144031961552699420) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 9372081021903331885156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751456828358694338600) (lf 990888684574605326) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440987) (lf 999913479773749318) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335877) (lf 1116988374025961518) (lf 335877) (lf 335877)) (node (lf 15906152589) (lf 8412553066105004310580) (lf 15906152589) (lf 15906152589)) (node (lf 122609439695047) (lf 16845586458) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 7674593214670058078230) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 9731956877) (lf 126450682986501) (lf 9731956877) (lf 9731956877)) (node (lf 11363464596172608667668) (lf 1144016568389894202) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804653068439) (lf 1022425979681292348) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105000063196) (lf 7674692299359418548256) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 32437539397651) (lf 1144009971319816220) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341883) (lf 1035945568885194836) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179345) (lf 7010483400919983849484) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260721) (lf 990906279042613296) (lf 3260721) (lf 3260721))) (node (node (lf 55528894308389) (lf 1135039055815114780) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1022418279878557708) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 990900779202691086) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 9150422825756193669166) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1044959917650018318) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7674566191972782178324) (lf 1859787) (lf 1859787))) (node (node (lf 1646745) (lf 1135006071204577332) (lf 1646745) (lf 1646745)) (node (lf 105015240155303) (lf 1144013269855010868) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 1022420480512458788) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367650955440) (lf 14765178902) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013723795) (lf 1135024762902249558) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 9372062984415078187066) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297449857048) (lf 124809469542470) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178761) (lf 127554087092256) (lf 3178761) (lf 3178761))) (node (node (lf 12819112091) (lf 927853678659469340) (lf 12819112091) (lf 12819112091)) (node (lf 12685025441) (lf 1144052852273938516) (lf 12685025441) (lf 12685025441)) (node (lf 1062977070778040516) (lf 14765096972) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260741) (lf 107764756545596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 98959536390149) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1080959575597416494) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 15234924564) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974509) (lf 7674692292762348781588) (lf 1974509) (lf 1974509))) (node (node (lf 9887580933094851559428) (lf 1135009369605242938) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369121227842846736) (lf 9371981916323250487348) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 132506252353681) (lf 124809335062566) (lf 132506252353681) (lf 132506252353681)) (node (lf 991285) (lf 999895884634652698) (lf 991285) (lf 991285))) (node (node (lf 10256777027746147745798) (lf 1144039658738401380) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1414164371881811994) (lf 9298185946023162839116) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 23220273178) (lf 1859804) (lf 23220273178) (lf 23220273178)) (node (lf 3195157) (lf 6936804525309719674918) (lf 3195157) (lf 3195157))) (node (node (lf 14966841495) (lf 123151745450012) (lf 14966841495) (lf 14966841495)) (node (lf 1613893) (lf 9298194964217533874272) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 990879888481452046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 114361960628286) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 138547525812252) (lf 319495) (lf 319495)) (node (lf 11879669925) (lf 9150620984139798331438) (lf 11879669925) (lf 11879669925)) (node (lf 12322920481182758551622) (lf 15234940950) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 14899380244) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 1135020364117164037) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 8265069188806141919290) (lf 12550840499) (lf 12550840499)) (node (lf 188022327394326) (lf 1022421581366280248) (lf 188022327394326) (lf 188022327394326)) (node (lf 136905775325369) (lf 14899429402) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10268893333) (lf 1135043454465704056) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 9150611994532729618510) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967038159) (lf 7010429357724455305228) (lf 14967038159) (lf 14967038159)) (node (lf 3277089) (lf 127554489745446) (lf 3277089) (lf 3277089))) (node (node (lf 1319057) (lf 1135030259721961500) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 9372063008604333998182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 7674674275065304383502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 14899789894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598033) (lf 1135002772669693998) (lf 598033) (lf 598033)) (node (lf 1062946280492531852) (lf 9371783757939645825076) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8781650092566125297862) (lf 1022418281220735008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 7674674279463350894614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 136347495596039) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 9298122885732774887482) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 138003474776124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 103364830920736) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 963869282075574300) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1026943867054456916) (lf 1564859) (lf 1564859)) (node (lf 123709890961569) (lf 990883186882166796) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408183) (lf 14765391920) (lf 3408183) (lf 3408183))) (node (node (lf 12148056227) (lf 1144052852273938460) (lf 12148056227) (lf 12148056227)) (node (lf 7047028807) (lf 1022435872064864268) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 118756785979406) (lf 909421) (lf 909421)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 7896125293534955274286) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 1022401787740766228) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 7231862348601457147924) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 918836587625283642) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9371909858729212428340) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858316945) (lf 1022435873675477028) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 7674566195271317061658) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1117015860944044039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1008918473160163404) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 1022435876628267088) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293449) (lf 999895885305741348) (lf 3293449) (lf 3293449))) (node (node (lf 14966595735) (lf 1080976068271767580) (lf 14966595735) (lf 14966595735)) (node (lf 104466222612640) (lf 9150611998930776129622) (lf 104466222612640) (lf 104466222612640)) (node (lf 1062975421309026468) (lf 999880490666328078) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 114361826410556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 113258757996572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 9150548926545760272430) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 1022407285433204758) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 7231979442191768993812) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 1026932874152804428) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 9298276004821570879540) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609906966672) (lf 15235072038) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 827477) (lf 7674692296060883664922) (lf 827477) (lf 827477))) (node (node (lf 963853893275631750) (lf 1135033558256893957) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648923) (lf 1026933971449708622) (lf 103916399648923) (lf 103916399648923)) (node (lf 15034196172) (lf 2056414) (lf 15034196172) (lf 15034196172)) (node (lf 3162391) (lf 990895283255083046) (lf 3162391) (lf 3162391))) (node (node (lf 999903581619568790) (lf 136347495596060) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926681115941660810297348) (lf 9298276029010826690656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 8560027918612425900046) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 14899724350) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 837765197262700590) (lf 1368199) (lf 1368199)) (node (lf 12684976269) (lf 9372026949020989390894) (lf 12684976269) (lf 12684976269)) (node (lf 122609573945547) (lf 1022420479841370138) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194319) (lf 990876590483390486) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473615) (lf 117653516222469) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 9371873833230728282170) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022435875017654328) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905708208312) (lf 91270202834976) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805780629) (lf 1144052852273938437) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 9298194954321929224270) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 990895283926171696) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1117018059967332380) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 9372081032898448162936) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 990895281644470286) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490145) (lf 14899871824) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187975) (lf 927840488210939956) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 9371864822732938641460) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1022425977802244128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510795824) (lf 990895282181341206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 139646433132549) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571348) (lf 9298167921729048674362) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1777753) (lf 16845865020) (lf 1777753) (lf 1777753)) (node (lf 210015244632126) (lf 107762877497376) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 18143888236557) (lf 1080962874132037660) (lf 18143888236557) (lf 18143888236557)) (node (lf 2089151) (lf 1135030259721961556) (lf 2089151) (lf 2089151)) (node (lf 1013431976714764448) (lf 96766418878476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227961) (lf 103366441533496) (lf 3227961) (lf 3227961))) (node (node (lf 8412526037914533249156) (lf 8264952088618760306734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 15234859020) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 5903633724897170210836) (lf 909355) (lf 909355)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 8486430111093989425198) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1022418280415428628) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 91269397528596) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 963872583899070522) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 8486529193584326639668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 1022413883576811558) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056371) (lf 90170288537626) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840614172431630340) (lf 1080989263820882020) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 1117004865827668044) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 15235416144) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326221) (lf 7674701308757696561188) (lf 3326221) (lf 3326221))) (node (node (lf 10403111055) (lf 1008919572671741980) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 9372026971011221946454) (lf 1597507) (lf 1597507)) (node (lf 1612349146718330918) (lf 999881590177972238) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 3457357) (lf 122060556173372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 117656804573212) (lf 565253) (lf 565253)) (node (lf 1433771) (lf 8855446057362144362542) (lf 1433771) (lf 1433771)) (node (lf 8707854109071898132676) (lf 1022425977131155478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 1135019265209892940) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 918836584202731578) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1022431476434206768) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 990896381961420826) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 1144040758250029158) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1144027563506171982) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295948) (lf 990869992742436876) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293463) (lf 990896382766727206) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1035945568885194780) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 9298240002412830916708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642343) (lf 999890386271125518) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277145) (lf 108864805060676) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335879) (lf 963865986829303854) (lf 335879) (lf 335879)) (node (lf 12685025421) (lf 7527109350565335220276) (lf 12685025421) (lf 12685025421)) (node (lf 114912858267791) (lf 124809334964250) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 990879889018322966) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 125351037140997) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286613) (lf 1035930175722389562) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 1044959920468590648) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 96767761055776) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 95663149137948) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 9298276019115222040654) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 990876589812301836) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457327) (lf 999903582692556848) (lf 3457327) (lf 3457327))) (node (node (lf 12013838499) (lf 1117019159478976540) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1022401787203895308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 990896381156114446) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424615) (lf 14899937368) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1187973) (lf 963869285229969460) (lf 1187973) (lf 1187973)) (node (lf 34637904994319) (lf 9150512901047276126260) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 138003474546720) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 104463671476246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1026938369496236039) (lf 1543675923) (lf 1543675923)) (node (lf 4228325415) (lf 9150611983537613340730) (lf 4228325415) (lf 4228325415)) (node (lf 66526963769431) (lf 1044959920871243838) (lf 66526963769431) (lf 66526963769431)) (node (lf 1148555360443547838) (lf 990906277968871456) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 33537051025421) (lf 102260219002908) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341497) (lf 1080990361923141716) (lf 12819341497) (lf 12819341497)) (node (lf 1876195) (lf 990895281510252556) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 990910677626060856) (lf 3391803) (lf 3391803))) (node (node (lf 127004935774371) (lf 9297969756748374245422) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399367) (lf 1022408384407977998) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 5903651739295679725588) (lf 1941731) (lf 1941731)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 8264979110216524578862) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 6789122476433113088020) (lf 2056431) (lf 2056431))) (node (node (lf 1384593) (lf 1116991672560844852) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1080962874132299828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 1022408385884373028) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 999913476552523798) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1117010363385823239) (lf 12013707411) (lf 12013707411)) (node (lf 170428463366166) (lf 9298239979323086733370) (lf 170428463366166) (lf 170428463366166)) (node (lf 103971162662587912732344344) (lf 1022431477910601798) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 1044956070567280672) (lf 3514795) (lf 3514795))) (node (node (lf 10478020865789331144716) (lf 1116994970222805020) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819243169) (lf 1144046255204073556) (lf 12819243169) (lf 12819243169)) (node (lf 57731139018789) (lf 114358605185036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 990896384243122236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 136348368306183) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1008901980485746734) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 124809334915092) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177957) (lf 990893083023835156) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 1116994971095728186) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 8855473082258443518004) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1022425978204897318) (lf 123709085556881) (lf 123709085556881)) (node (lf 1024121) (lf 990883187821690906) (lf 1024121) (lf 1024121))) (node (node (lf 98966046916740) (lf 1135032458745249797) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064422427) (lf 9298122895628379537484) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454455960) (lf 16846094424) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293455) (lf 990888686185218086) (lf 3293455) (lf 3293455))) (node (node (lf 14966841499) (lf 1135020364117164060) (lf 14966841499) (lf 14966841499)) (node (lf 13624729795) (lf 9298185957018279116896) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 84671925010446) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490127) (lf 990900782423916606) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1105927) (lf 136348502523932) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 9298185929530488422446) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 124809469149206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 118757188632596) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 1026933973798649934) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 9298077849736501100602) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 15235153968) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 122060555894810) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1144046255204073479) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 8855446074954330406990) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321423) (lf 5903624713299868942348) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 122060555993126) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 1026943867054456860) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 999895883829346318) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473755) (lf 114362497499206) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598021) (lf 1116988374160179246) (lf 598021) (lf 598021)) (node (lf 15906349197) (lf 8855274923874838855732) (lf 15906349197) (lf 15906349197)) (node (lf 131406606491847) (lf 1022407286104293408) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 91269531746326) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 131948912214021) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 8265105217603160948794) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1022431477239513148) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105000063164) (lf 990895282852429856) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 3959660571) (lf 837768490630152220) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705583) (lf 1080981565829988436) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 990879888347234316) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 8560226095687728234544) (lf 3309873) (lf 3309873))) (node (node (lf 10773132748219717271556) (lf 1144046255204073500) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 108861181181966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309929)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 9297996778346138517550) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 15234875406) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 990879888884105236) (lf 1859755) (lf 1859755))) (node (node (lf 1646761) (lf 1144013269854748677) (lf 1646761) (lf 1646761)) (node (lf 97318524477583) (lf 8486466143189543338036) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858317001) (lf 1022424878559035428) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085497268139327664) (lf 14899396630) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161207443) (lf 1144031962157006934) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 9372080998813587701818) (lf 8120639529) (lf 8120639529)) (node (lf 123709622509769) (lf 1044959921408114758) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 91270471270436) (lf 3211529) (lf 3211529))) (node (node (lf 14966595739) (lf 112155823800348) (lf 14966595739) (lf 14966595739)) (node (lf 12416589985) (lf 8855446079352376918102) (lf 12416589985) (lf 12416589985)) (node (lf 1062977070778040484) (lf 14899314700) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 108864268189756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 1135002771931168814) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 16845537300) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 990895282047123476) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 1135009369739460666) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 9150666023434607001652) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966728) (lf 124809469280294) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1024101) (lf 96767358402586) (lf 1024101) (lf 1024101))) (node (node (lf 118207768879251) (lf 1080990363332509798) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455803985946) (lf 9298194953222417596492) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 23220273178) (lf 2056412) (lf 23220273178) (lf 23220273178)) (node (lf 3277077) (lf 7674674288259443916838) (lf 3277077) (lf 3277077))) (node (node (lf 14966841487) (lf 125351037141020) (lf 14966841487) (lf 14966841487)) (node (lf 55531042086981) (lf 9371981940512506298464) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 87970459942926) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 990910678028714046) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 139646903238684) (lf 581639) (lf 581639)) (node (lf 12685025451) (lf 9298194936729743179822) (lf 12685025451) (lf 12685025451)) (node (lf 12322920481182758551566) (lf 16845553686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 127553281785876) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 1135020364721520718) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8855364999165921312826) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1022424879901212728) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 127553684439066) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 1135043453861691399) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9298185947122674466894) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 7231790286609372577804) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 990893084902883376) (lf 3178789) (lf 3178789))) (node (node (lf 15100813457) (lf 1144037459110920220) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 9372081023002843512934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 999900281875922958) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375457) (lf 127556637229126) (lf 3375457) (lf 3375457)))) (node (node (node (lf 335897) (lf 1144009971790233646) (lf 335897) (lf 335897)) (node (lf 1062952877965000844) (lf 918833285667848244) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8191291231262545068174) (lf 1022420480244023328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 990893083158052886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 138546787287045) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 9371909862027747311674) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 124809469460540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636626542) (lf 990896382364074016) (lf 25636626542) (lf 25636626542))) (node (node (lf 12550627467) (lf 1008905279020367900) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1035951066443415636) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 91268860657676) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424567) (lf 14899609648) (lf 3424567) (lf 3424567))) (node (node (lf 12148088997) (lf 6862999539014284247086) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 124809334849548) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 14765113358) (lf 893003) (lf 893003)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 9298077843139431333934) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 1022405086275698708) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 990882087907393556) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 927843786880041018) (lf 1812045835) (lf 1812045835)) (node (lf 96218744414351) (lf 8855446060660679245876) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573321) (lf 124809469263908) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 990879889286758426) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 1144037459715145824) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1026932871938080844) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 124809335406672) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326217) (lf 990893084097576996) (lf 3326217) (lf 3326217))) (node (node (lf 12819112079) (lf 1135019264605519900) (lf 12819112079) (lf 12819112079)) (node (lf 104466222547104) (lf 9150621006130030886998) (lf 104466222547104) (lf 104466222547104)) (node (lf 1892455) (lf 8559955861018387841038) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 990910677894496316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 8926167068) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 9298122879135705120814) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1022408384944848918) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072813) (lf 990896381558767636) (lf 2072813) (lf 2072813))) (node (node (lf 918813498284261508) (lf 1035940073407561804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 9372062981116543303732) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 16845684774) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 827445) (lf 990895282449776666) (lf 827445) (lf 827445))) (node (node (lf 1253401) (lf 1135033558861054054) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1080977167783460942) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913268957) (lf 15571116136) (lf 16913268957) (lf 16913268957)) (node (lf 3211543) (lf 103365233573926) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619568782) (lf 138546787287068) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 112713432342723) (lf 9372081019704308629600) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 90169483231246) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178841) (lf 127556100358206) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 918829990421299246) (lf 1630343) (lf 1630343)) (node (lf 12685025445) (lf 9298276001523035996206) (lf 12685025445) (lf 12685025445)) (node (lf 114912858300559) (lf 1022425977399590938) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 84672461881366) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 123154228576340) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 963872580610719802) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653084887) (lf 138003474743352) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531562716496056) (lf 6936768493214165762080) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416393365) (lf 1144052852743716988) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 9371981930616901648462) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 82472767504396) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 999902483180912688) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1135032458745249820) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 1022395190134030348) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 999902480899211278) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 127557308317776) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 98961684070405) (lf 1253511) (lf 1253511)) (node (lf 26941189349415) (lf 927840484922605620) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1022431475360464928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 103364159832086) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027202705) (lf 139646903238740) (lf 14027202705) (lf 14027202705)) (node (lf 828761849185206420) (lf 9371954898024021098554) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348821) (lf 1022431477373730878) (lf 53332287348821) (lf 53332287348821)) (node (lf 210015244632126) (lf 7674737335355692335136) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 33537319477275) (lf 1116991671687872540) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325103) (lf 1144037459110920276) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714698912) (lf 990893082486964236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277113) (lf 7674701319752812838968) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 8412526041208705155118) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022398488803180558) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 6789077440436839301140) (lf 614443) (lf 614443)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 8855364992568851546158) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 6936768486617095995412) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 1008908580172857402) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8855464075059188760628) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 1022418281623388198) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859795) (lf 6494001596149522546714) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840616371656237060) (lf 1080989262411497479) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1116994424494424216) (lf 1135019264605585484) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 124809335472216) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162383) (lf 990899681167441956) (lf 3162383) (lf 3162383))) (node (node (lf 12819062935) (lf 1026933971449659420) (lf 12819062935) (lf 12819062935)) (node (lf 4765294659) (lf 9298276023513268551766) (lf 4765294659) (lf 4765294659)) (node (lf 1612349146650951718) (lf 82472901722126) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3490125) (lf 1044956072446328892) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 123154362794012) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 9298167915131978907694) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 1022431474689376278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 108861583835156) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863934074886) (lf 1135019265344110668) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450153) (lf 7896125300132025040954) (lf 1450153) (lf 1450153)) (node (lf 117661905731730) (lf 124809335144496) (lf 117661905731730) (lf 117661905731730)) (node (lf 16712130775) (lf 104463939911706) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 1135039055815114757) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 8412679181188222074958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025162959) (lf 999877191997177868) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 104464745218086) (lf 3326231) (lf 3326231))) (node (node (lf 1297054836503805968) (lf 1080981565829988380) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 9372026978707803340900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 8560036925811680657422) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342681) (lf 990906280384790596) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598023) (lf 1008901983103090734) (lf 598023) (lf 598023)) (node (lf 15906349233) (lf 7600896326860307644468) (lf 15906349233) (lf 15906349233)) (node (lf 131406606508239) (lf 124809469181978) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718415) (lf 87970996813846) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 125353251864660) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 1080966172667183162) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 15235219512) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056379) (lf 990893083829141536) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 1008901980485435420) (lf 14564139161) (lf 14564139161)) (node (lf 2072765) (lf 9372062995410194464846) (lf 2072765) (lf 2072765)) (node (lf 123710025212121) (lf 84671790792716) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522863) (lf 104465416306736) (lf 3522863) (lf 3522863))) (node (node (lf 11476983971) (lf 1135033558256893980) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803241) (lf 8560145012202737745934) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457383) (lf 1818844) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253509) (lf 1008905281503756340) (lf 1253509) (lf 1253509)) (node (lf 34637770743823) (lf 9298086853637220974644) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 124809469231136) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 107762206408726) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812111379) (lf 1026938371845161046) (lf 1812111379) (lf 1812111379)) (node (lf 4228325399) (lf 9298185936127558189114) (lf 4228325399) (lf 4228325399)) (node (lf 53332287332425) (lf 15235268670) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555359906676926) (lf 114359947362336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 18143888187405) (lf 963872580610506780) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341489) (lf 1117019159478976596) (lf 12819341489) (lf 12819341489)) (node (lf 1892579) (lf 103363488743436) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 118759604551736) (lf 3440955) (lf 3440955))) (node (node (lf 127005338443943) (lf 9371756733043346669614) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 1022413881966198798) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 6936669407425293664276) (lf 2056429) (lf 2056429)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 1035923583082487942) (lf 8412553062806469427246) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 1022435872199081998) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 6936696429023057936404) (lf 1958091) (lf 1958091))) (node (node (lf 1646737) (lf 1135006070465789957) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 1116991671688134708) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 1022413883442593828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8892402629997261095088) (lf 114359276273686) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 1117010364392734806) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 1022435875957178438) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3547567) (lf 14765260832) (lf 3547567) (lf 3547567))) (node (node (lf 10805797015) (lf 1135009369000722460) (lf 10805797015) (lf 10805797015)) (node (lf 12685090993) (lf 1135043453861691476) (lf 12685090993) (lf 12685090993)) (node (lf 130307766132933) (lf 118756651761676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 999903583497863228) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 138547525812229) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1026916379263664174) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531337228) (lf 124809469132820) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980517101) (lf 101165002326036) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 1116994971229945914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 9150620987438333214772) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 1022431475763118118) (lf 132505178579089) (lf 132505178579089)) (node (lf 991333) (lf 91269800181786) (lf 991333) (lf 991333))) (node (node (lf 98966248267908) (lf 1135032459349426276) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638576050203) (lf 9371909871923351961676) (lf 34638576050203) (lf 34638576050203)) (node (lf 2834506) (lf 15235530972) (lf 2834506) (lf 2834506)) (node (lf 3326223) (lf 999895885439959078) (lf 3326223) (lf 3326223))) (node (node (lf 12819030159) (lf 1144027563506122780) (lf 12819030159) (lf 12819030159)) (node (lf 14161600707) (lf 9371972933313251541088) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 6493974567954688507918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 108864402407486) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 138546786828293) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 9371972905825460846638) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 138003608682518) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 122060555845652) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 1080977169327194190) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 9371864826031473524794) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 16845766704) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 1044956070164627482) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 1144046255808168048) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 9298167932724164952142) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114603743) (lf 6051198665889813790732) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 14765309990) (lf 3211553) (lf 3211553))) (node (node (lf 1319065) (lf 1035951066443415580) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 9372026979807314968678) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 8560081961807954444302) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490139) (lf 999917877820325958) (lf 3490139) (lf 3490139)))) (node (node (node (lf 204817) (lf 1135002771930857477) (lf 204817) (lf 204817)) (node (lf 846773498378748044) (lf 9150422829054728552500) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609439662223) (lf 1022408385615937568) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695761) (lf 96767089967126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456911) (lf 131950455947348) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 8855401027962940342330) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1022435875286089788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548160517701820) (lf 999902482107170848) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3959644171) (lf 927840484519739420) (lf 3959644171) (lf 3959644171)) (node (lf 8523341871) (lf 1117010363385823316) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 999887087601975308) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 118759067680816) (lf 3391797) (lf 3391797))) (node (node (lf 10773348921001831055364) (lf 1135043453861691420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 1022425976460066828) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342697)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 9371783754641110941742) (lf 3288670247) (lf 3288670247)) (node (lf 630859) (lf 16845488142) (lf 630859) (lf 630859)) (node (lf 2056395) (lf 999887088138846228) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221927) (lf 8855401024664405458996) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 1022425978070679588) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 127553416003606) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1026943869403299936) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 927853679062138956) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 15235334214) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227913) (lf 7674638258362913259556) (lf 3227913) (lf 3227913))) (node (node (lf 10805764239) (lf 963882476215304220) (lf 10805764239) (lf 10805764239)) (node (lf 855787295642878112) (lf 9298167937122211463254) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8707908163813707907236) (lf 127552744914956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162439) (lf 990906279847919676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 102263641554972) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1144009971320127534) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 1022401787874983958) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 8560136008302017871892) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797112474236461060) (lf 1144016568994218042) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369155862660448272) (lf 9298239976024551850036) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8265082710607389065360) (lf 138003608813606) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1024085) (lf 990893083426488346) (lf 1024085) (lf 1024085))) (node (node (lf 14429659287) (lf 1080990363466727526) (lf 14429659287) (lf 14429659287)) (node (lf 1414163272302936090) (lf 9372062994310682837068) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 139103322218701) (lf 127558584352872) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293461) (lf 101166210285606) (lf 3293461) (lf 3293461))) (node (node (lf 855771900466610318) (lf 126450682986524) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926090784102505085681668) (lf 9298240000213807661152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7674584203072756809742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424599) (lf 118760007204926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1171591) (lf 139647037456412) (lf 1171591) (lf 1171591)) (node (lf 11879669901) (lf 9371981913024715604014) (lf 11879669901) (lf 11879669901)) (node (lf 12322920480632667160590) (lf 1022405086678351898) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 6125012669280108625942) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 1135020364855738446) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 9150512904345811009594) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022425979412856888) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708339416) (lf 90170691190816) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12416393367) (lf 1135043454599921784) (lf 12416393367) (lf 12416393367)) (node (lf 1548475) (lf 8855473096552094679118) (lf 1548475) (lf 1548475)) (node (lf 17114587343) (lf 990873291277369356) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 999900284157624368) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 1035953265466703900) (lf 1843361) (lf 1843361)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 8560117990604973473806) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408225) (lf 999917878491414608) (lf 3408225) (lf 3408225)))) (node (node (node (lf 598057) (lf 1144009971924451374) (lf 598057) (lf 598057)) (node (lf 1062952877562298508) (lf 7896125296833490157620) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781587041621250719886) (lf 1022421579755667488) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 101165136543766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 138547391594580) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 8412724206189379584058) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1044959920737026108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210015244632126) (lf 104464342564896) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 102264984453258) (lf 1026919677798285340) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564847) (lf 1080987063388209236) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 990888684440387596) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473719) (lf 7010609525898806263864) (lf 3473719) (lf 3473719))) (node (node (lf 15369314469) (lf 7600869301964008489006) (lf 15369314469) (lf 15369314469)) (node (lf 5973286981) (lf 124809469067276) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 14899331086) (lf 892971) (lf 892971)) (lf 3506539)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 9371864819434403758126) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1022407285298987028) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 102263507550266) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9298167918430513791028) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595529) (lf 1044959919126413348) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056419) (lf 999887088541499418) (lf 2056419) (lf 2056419))) (node (node (lf 83417800140907063963435012) (lf 1035953267547095140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614280873) (lf 1035940071327039564) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 124809469624400) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 990895283120865316) (lf 3195149) (lf 3195149))) (node (node (lf 14966595727) (lf 1144026463994478620) (lf 14966595727) (lf 14966595727)) (node (lf 104465954111648) (lf 9298194958719975735382) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 81373390077966) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 999917877149237308) (lf 3375437) (lf 3375437)))) (node (node (node (lf 172037) (lf 5637373959) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 8412724199592309817390) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1022418280549646358) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 104463537258516) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 1080976069681348684) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 1022418282294476848) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 696373) (lf 999902481704517658) (lf 696373) (lf 696373))) (node (node (lf 1677910037) (lf 1135033558995271782) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 1117005965339295822) (lf 105015911276699) (lf 105015911276699)) (node (lf 138553499295948) (lf 5903597691702104670220) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227927) (lf 7305766428382346068006) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619536014) (lf 139646433132572) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 125907840311491) (lf 9298194966416557129828) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 7305658328797149446158) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211609) (lf 990900782826569796) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139271) (lf 95663149137925) (lf 139271) (lf 139271)) (node (lf 11879620749) (lf 9372062977818008420398) (lf 11879620749) (lf 11879620749)) (node (lf 122609573945543) (lf 1022431474957811738) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 123151745449991) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1008908577555513402) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 124809469427768) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904768684216) (lf 7674638256163890004000) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 14563877013) (lf 1144052852877934716) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769360) (lf 5903651734897633214476) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211559) (lf 103365904662576) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 1144039658134208540) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1022398488668962828) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 8560136005003482988558) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359079) (lf 122060556402776) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384583) (lf 98964972666932) (lf 1384583) (lf 1384583)) (node (lf 34637904994343) (lf 8486430114392524308532) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 1022435873407041568) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 7674701301061115166742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850316) (lf 1008923970718318599) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 846776247694688404) (lf 8486529196882861523002) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526426882133) (lf 124809335259198) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 990900780410650656) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15944730714125) (lf 1135006070465789980) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 1080989262411497556) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976446263456) (lf 101164465455116) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309881) (lf 104465953177656) (lf 3309881) (lf 3309881))) (node (node (lf 6912598055) (lf 8855247898978539700270) (lf 6912598055) (lf 6912598055)) (node (lf 7047159881) (lf 1022399588314824718) (lf 7047159881) (lf 7047159881)) (node (lf 1630363545496010794) (lf 990874391325884436) (lf 1630363545496010794) (lf 1630363545496010794)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 8925708295) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 9150512897748741242926) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 1022425976996937748) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 990888684977258516) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 1026922978548154426) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 9150611980239078457396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 1022420480646676518) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 6789149501329412243482) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1080989263955099748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 1144026463994544204) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 124809469689944) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211535) (lf 118758262374436) (lf 3211535) (lf 3211535))) (node (node (lf 14966546583) (lf 1035941170838618140) (lf 14966546583) (lf 14966546583)) (node (lf 13356277955) (lf 9372062999808240975958) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 6125012664882062114830) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408207) (lf 14765490236) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 125353386082332) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 9371954891426951331886) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1022435872735952918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 999913476418306068) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593105863866925062) (lf 1144026464464650316) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16174686377) (lf 8265060181606887161914) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 138003474677808) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 990906277566218266) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 1135039056419192944) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 8486466157483194499150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862871) (lf 78074720927756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162395) (lf 108862791794726) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164750401552) (lf 1117010363385823260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 9298276031209849946212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 91268994875406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359067) (lf 118760409858116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 139269) (lf 1026916381478387758) (lf 139269) (lf 139269)) (node (lf 15906250893) (lf 837768492375031860) (lf 15906250893) (lf 15906250893)) (node (lf 122609573945487) (lf 1044959918455324698) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718383) (lf 90170020102166) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 125351037140999) (lf 5436088337) (lf 5436088337)) (node (lf 33538661720085) (lf 1116994970223018042) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 16845832248) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 101165807632416) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 1116988373152940060) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 9372081009808703979598) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 6493974566855176880140) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 7674728336952530599984) (lf 3178801) (lf 3178801))) (node (node (lf 12013854883) (lf 1144040757645852700) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1022407284762116108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063176) (lf 104463134605326) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506535) (lf 15571058792) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 34637770711055) (lf 9371873829932193398836) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1044959918857977888) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 990900779739562006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 3825524759) (lf 9371972912422530613306) (lf 3825524759) (lf 3825524759)) (node (lf 66526963769429) (lf 1022425980218163268) (lf 66526963769429) (lf 66526963769429)) (node (lf 9408965512754617893054) (lf 990910676015448096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 33537319477269) (lf 1008908577555300380) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341473) (lf 1135033558256894036) (lf 12819341473) (lf 12819341473)) (node (lf 1859779) (lf 990896381021896716) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 122060556140600) (lf 3473723) (lf 3473723))) (node (node (lf 127005338427555) (lf 7527109347266800336942) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1022418280012775438) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 7674539170375017906196) (lf 1941707) (lf 1941707)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 8855274920576303972398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 124809334865934) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 7010483405318030360596) (lf 1958059) (lf 1958059))) (node (node (lf 1384601) (lf 1135006071070359604) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 1135006070466052148) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901283135817486237712) (lf 1022418281489170468) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919390896) (lf 122060555862038) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403111059) (lf 1135024762163740677) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 9298276008120105762874) (lf 3825639449) (lf 3825639449)) (node (lf 103972048137830297584074776) (lf 124809335324742) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3383707) (lf 14899478560) (lf 3383707) (lf 3383707))) (node (node (lf 10805797007) (lf 1144016568389681180) (lf 10805797007) (lf 10805797007)) (node (lf 12685090977) (lf 1144050653250650196) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 122060555780108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 104466221613116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 95666571690012) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 1035923578652622894) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 1044959918052671508) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 7010609506107596963860) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 1135009369000722437) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 9298194940028278063156) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 1022435873809694758) (lf 132506252353737) (lf 132506252353737)) (node (lf 991317) (lf 990888685379911706) (lf 991317) (lf 991317))) (node (node (lf 1237015) (lf 1144039658604183652) (lf 1237015) (lf 1237015)) (node (lf 1414164371881812010) (lf 9298167931624653324364) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 2834458) (lf 127558584336488) (lf 2834458) (lf 2834458)) (node (lf 3178773) (lf 96768163708966) (lf 3178773) (lf 3178773))) (node (node (lf 14966513807) (lf 117653516222492) (lf 14966513807) (lf 14966513807)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 7674566188674247294990) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260753) (lf 990906279982137406) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 138547391594524) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1044959918186889238) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 14765162516) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892968591) (lf 1117005966346223694) (lf 13892968591) (lf 13892968591)) (node (lf 16174686353) (lf 927843783457488954) (lf 16174686353) (lf 16174686353)) (node (lf 188022394642502) (lf 1022420481854636088) (lf 188022394642502) (lf 188022394642502)) (node (lf 136905775456473) (lf 14765211674) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5973155865) (lf 1135043453861691397) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860061) (lf 9371954909019137376334) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579599) (lf 6936642381429482881036) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244321) (lf 14899527718) (lf 3244321) (lf 3244321))) (node (node (lf 15100813465) (lf 1080987063388209180) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 9298276032309361573990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 96766553096206) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 14765572166) (lf 3539291) (lf 3539291)))) (node (node (node (lf 335889) (lf 1135002772535476270) (lf 335889) (lf 335889)) (node (lf 1062952877965000868) (lf 9297996781644673400884) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405532684431) (lf 1022413883174158368) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722499121) (lf 6936804516513626652694) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940559) (lf 136347495596037) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 9150548933142830039098) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 124809335242812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548160517701820) (lf 8560136014899087638560) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10404224881745549475850) (lf 98961684070428) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12819325103) (lf 1135024762163740756) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961617) (lf 87970325725196) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 122060556075056) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 1144050653250650140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 1022431474018287628) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 999917874062229518) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 918829987132964910) (lf 3825541159) (lf 3825541159)) (node (lf 647243) (lf 1022399588717477908) (lf 647243) (lf 647243)) (node (lf 2056363) (lf 87970862596116) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 9298122882434240004148) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178595533) (lf 1022431475628900388) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 6936696432321592819738) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 9298086866831360507980) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 16845946950) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260681) (lf 990888686051000356) (lf 3260681) (lf 3260681))) (node (node (lf 12819112087) (lf 1008918473160097820) (lf 12819112087) (lf 12819112087)) (node (lf 104466222612656) (lf 8486529212276024311894) (lf 104466222612656) (lf 104466222612656)) (node (lf 1044961022799544484) (lf 990873291411587086) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211591) (lf 999913479102660668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 112159246352412) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 8855401021365870575662) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 1022405086409916438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 103364025614356) (lf 1941733) (lf 1941733))) (node (node (lf 13758472331) (lf 112155823800325) (lf 13758472331) (lf 13758472331)) (node (lf 1450159) (lf 9372026952319524274228) (lf 1450159) (lf 1450159)) (node (lf 8855378520966094717072) (lf 1044959919260631078) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1024053) (lf 101165404979226) (lf 1024053) (lf 1024053))) (node (node (lf 14429642899) (lf 1117019160351539302) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371814563866) (lf 1008919572671791182) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 138553499295948) (lf 1859806) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326229) (lf 7010609516003201613862) (lf 3326229) (lf 3326229))) (node (node (lf 999887088542466190) (lf 131948912214044) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 97926681079912863791333380) (lf 9372026976508780085344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 999889286759481358) (lf 1908841) (lf 1908841)) (node (lf 3473751) (lf 14765506622) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1237127) (lf 810743599364210734) (lf 1237127) (lf 1237127)) (node (lf 11476967565) (lf 9298239972726016966702) (lf 11476967565) (lf 11476967565)) (node (lf 114912858300615) (lf 1022418280818081818) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 6936669408524805292054) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 1144027564110495822) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 9298086856935755857978) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1022431476971077688) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708339384) (lf 990883188224344096) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14563877015) (lf 1144050653720461432) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9150621001731984375886) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621446862) (lf 999880490532110348) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260709) (lf 101166881374256) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 1080989262411497500) (lf 15100813465) (lf 15100813465)) (node (lf 118211393151171) (lf 9372081028500401651824) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 101164599672846) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473761) (lf 14765654096) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760605869320014184452) (lf 837768490630152197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877964951692) (lf 9150503893848021368884) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8781650092566125297806) (lf 1022424878290599968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225344864161882050265136) (lf 7010609507207108591638) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879587985) (lf 138547525812308) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163571364) (lf 8855446063959214129210) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 15235252284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636626494) (lf 990899680899006496) (lf 25636626494) (lf 25636626494))) (node (node (lf 18143888236565) (lf 1035926877187244060) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 1117015860944044116) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 999895883695128588) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522871) (lf 990895284463042616) (lf 3522871) (lf 3522871))) (node (node (lf 15369412773) (lf 810743596075876398) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 127552879132686) (lf 909387) (lf 909387)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 8265069182209072152622) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1022408384810631188) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 990883187419037716) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 102263641767994) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 9371954894725486215220) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 15235055652) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403))) (node (node (lf 83418980732527781374738436) (lf 1035953267681312868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622825) (lf 1080976068271833164) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 1044959922079203408) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244301) (lf 103365099356196) (lf 3244301) (lf 3244301))) (node (node (lf 14966841505) (lf 113255335444508) (lf 14966841505) (lf 14966841505)) (node (lf 103366442483872) (lf 9298239994716249522262) (lf 103366442483872) (lf 103366442483872)) (node (lf 1612349146718330950) (lf 5903633721598635327502) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 3440973) (lf 118759872987196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 303109) (lf 9060384796) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 8486511175887282241582) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 1022420479572934678) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 990899680093700116) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 1135019264605519877) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 7600977394952135344186) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1022420481317765168) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 103364428267546) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 1144040758115811430) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 1135020364117213262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16913244364) (lf 6493893502061884063756) (lf 16913244364) (lf 16913244364)) (node (lf 3277079) (lf 7674701309857208188966) (lf 3277079) (lf 3277079))) (node (node (lf 999903581216882830) (lf 1026938369496236060) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 125907840344261) (lf 9371981942711529554020) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 990883187016384526) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227993) (lf 8560181070686570725444) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 95666437783598) (lf 204807) (lf 204807)) (node (lf 15906250917) (lf 9372080992216517935150) (lf 15906250917) (lf 15906250917)) (node (lf 131405666967751) (lf 1022435873004388378) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 7305631311597431685142) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 123154362794068) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286629) (lf 1026922976333430842) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 138003608961080) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 990888685782564896) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 810743593928343580) (lf 12416458905) (lf 12416458905)) (node (lf 1548469) (lf 9372026966613175435342) (lf 1548469) (lf 1548469)) (node (lf 193520556769312) (lf 6936669403027247153164) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440943) (lf 990896383437815856) (lf 3440943) (lf 3440943))) (node (node (lf 11208532131) (lf 1080990361923141660) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022399588180606988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 103363622961166) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408231) (lf 14765719640) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646727) (lf 98965106884660) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 8855364995867386429492) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 124809335013408) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074449) (lf 990896381692985366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 846777897163456660) (lf 8855464078357723643962) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332287348809) (lf 138003474792510) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443678910) (lf 108862389141536) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 33537051025429) (lf 1144013269854748700) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 1135032458745249876) (lf 17114325167) (lf 17114325167)) (node (lf 1013430876934635680) (lf 7010609501709550452748) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359035) (lf 114361557975096) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 9150395804158429397038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1022405085873045518) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 82473304375316) (lf 1958125) (lf 1958125)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 95666571689989) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 9298086850338686091310) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 1022431474555158548) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693645) (lf 999895884231999508) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 1026922978682372154) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9298185932829023305780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 1022421580158320678) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 6936723453919357091866) (lf 1728691) (lf 1728691))) (node (node (lf 83572884127876) (lf 1117018060839911524) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638710399019) (lf 8486466156383682871372) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117012018962432152) (lf 1044959922616074328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3244303) (lf 14765293604) (lf 3244303) (lf 3244303))) (node (node (lf 12819062927) (lf 1080977167783411740) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 9372081014206750490710) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 990876589946519566) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440975) (lf 14899707964) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 126452897726492) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 8486529190285791756334) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132620) (lf 124809334931478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 114359142055956) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 113255335444485) (lf 11745239183) (lf 11745239183)) (node (lf 1450129) (lf 8855355991966666555450) (lf 1450129) (lf 1450129)) (node (lf 5973385237) (lf 124809469362224) (lf 5973385237) (lf 5973385237)) (node (lf 17114783959) (lf 114359544709146) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 1135039056553410672) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 9298122896727891165262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321431) (lf 5534689831825006821388) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 114360350015526) (lf 3375389) (lf 3375389))) (node (node (lf 1297089471455658008) (lf 1135024762163740700) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1026932878448541828) (lf 9372063007504822370404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 7674638246268285353998) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 14765555780) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204805) (lf 1080959575597105157) (lf 204805) (lf 204805)) (node (lf 12684927117) (lf 8264979113515059462196) (lf 12684927117) (lf 12684927117)) (node (lf 131405666967695) (lf 15234973722) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 6936723451720333836310) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 125353386082388) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 1135009369000935482) (lf 4094074901) (lf 4094074901)) (node (lf 122609976533143) (lf 1022421581634715708) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598770236) (lf 7010609512704666730528) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1269787) (lf 1135002771930857500) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1026938369496236116) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 6936696424625011425292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 108863462883376) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 1117024657037197340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1022408384273760268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 107761669537806) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539303) (lf 15571075176) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646725) (lf 1035926879268028468) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 963869282075836468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 15235022880) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789224625) (lf 999907978994302998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 1080981567373705302) (lf 10134659219) (lf 10134659219)) (node (lf 4228177943) (lf 8855473085556978401338) (lf 4228177943) (lf 4228177943)) (node (lf 53332287332377) (lf 1022431477776384068) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 118757993938976) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 1026922976333217820) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308721) (lf 1117024657037197396) (lf 12819308721) (lf 12819308721)) (node (lf 1859747) (lf 104463000387596) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 14765457464) (lf 3506491) (lf 3506491))) (node (node (lf 783718705347707014) (lf 7600896323561772761134) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1022420479036063758) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 990876590349172756) (lf 1941675) (lf 1941675)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p27575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc3984cad8a2e0232622c7db0f852166889910f195a1a3462286d10cfe21648104c4ba23a1cd242ccd23198a1a5c346860f0c06013c026805100a6312c6068cb30536343c2758277098a216282ed05d022e1ed63da872990021ca282ec3ed0a11337688b870a99af1d1c0e14c45988a32b625484a522151c8e3b187c90e45311636585db19ba1584893804f188a32b417e8cd6995b01446564cdda216123c82e8051009e337462582fd1965442607c8128a0bb1b64046851322111c5682e8714a24f145c892c4a90119448e1b28a0a8ed71ff43b54765900e1d923dbc7fb0f6d44863a1871b8ffe1c6a88fc1bd0f6e44763fd8746a237190423683c30de6421c2cb51198fb61df23d7c4c70f5e165a88bc8010e2944560ac80ef0119444e301911185821a0a887c68d0c061764340910d880a1b32885c52f1a5544262a78d30a20f1d3438547699fde1da2387c50900de1c3c3dc51058e1a1fec3d25103870a1a0a494c92712520232880c0e7011943fe0ad808c858b0b1c162808ca1fb0acc329829ca1f70b441678414a1f31e043c287c6a1ef1b6435e86550ded43d61b086eea1e7156480ad0150f79431e86386f68f5b1ff43d650e3a1c618cc55850f18fa61e8a877c0f3011943b60b1832ca1d71e143c050e9855e0a62872c63b21c9439e3b687db8fee1f6a7f4c5451fd143961b086eca1c71aac3178a9ca1c3201c3e650df878a343286ec6410dd5436e1e28596a1b3057c29346e38c4a1b8a86bc48f08d943562088438a1a7100c04650d1881e149239ec7ff0e79433e3a490cd8e1e01ba3b8c7fb0ee11dd63e48774a197189c34050c98e0e1baa863c693066d1fae32986868beb1fac2fa50c58c9e1bd2861c6bf0de9203e1e28fc88e031c0440247bf88f219c2383c80f10261c1c38088030f7e430629290bf8bd61b7a85ec40d0a4942ee36d824306ce0cea85cc2430c2542de16782d1082a184a852d0a50f5942d640887bca167191c37847d18c9e1bea381c7030fa11dce0378773061942c631d86eaa15f14d47ed50ad82be42ae28e86eaa1071bcc28ec8130e021efc29345198a32022428e44ed8db6420a273c4ed0d22139a854c64906ca1bb2853c6510c2542963fe8814a147106420b8030a1431904376509f8af6195c1ea86c10b5942762089046a137089410f858aa13315ec2bf82008fcf1c1c3f385f4a12f15e47f39033044a162a84ac629209e099c15982008f8b1c0c3e25071881e191c8385093900e1efa848c63b211f41bc3754415882a104c018508d8a52422e37584b189621efa844c23d0db60dcc19b5087a0f22052842c57d0afe00c2841c369067d1e663fb8798a1033f943f850478c6a411a837c40d20dd41fe31d86ec8c5715e4315858a9aff3bb471a817b1afd41f60ee8206a0f7031c1218373053941a6834880e8eb7181c301834d066d1c16382875a8eaf1d5c83cc7fd0fb11fa63f485f4a0ef0d6c8115075878a166a3d7c7db0fee1eba833c6f320ce09fa839c5f50f861fdc3f550718dd641be40987010f7e1492836c1631fed41ae11a832e8f2b1ef44088794a0d3204440147598fee1d62833c7590fee205a832c1ff0cb2080a831c05103fe196481947738ee61c3e3f7870e8b3f0e741ec428d80a2167c1468200a0c300fc10f81d703e10a260288221051207fa0dfc13d01f604540df905f8e5241764008744a0b703540dd4105820a040c350505985920cda779c3e707e23bca82bc03d02a6023281ec5a107fa40f282ac57b0b46184a829c053074610441eb505180a208e411d8200a09f088410f8266a09b18b431385e0a09711841d183d6a0933f8482483dd07b611541ce8438a0930fdc1fc84389fc311847f050478db608f430950458cae410e2088612a07b014481e504180a2088c046411d8202047281fc10102a6047281ec203005e0f6a81dc3f908aa12ca81cc05307fa023281bcf090cd23bea81ac0b30c6a099a3a6c8010e9940be028902ea067087c02881d7040540c6144902ca05f080c00c808ca05b01441108204800f002c003800100de0f1c384878d8ffe1e32815c6d90d6e4092814c49d0119409e3bf87030f8a149a812c65d06de1bda811c6d70c561b8a810c3170632023280fc4070119407607f8122a037020428d47ed8f3617d438187eca033197c239477790221dda7f8c32f1fe21bb280bcffb0aa9405640887ca89631c0440944ab895602142584b4d88ee156257fc9d7169a057c0b18aff20270da4807c6db047a0d3419d4b4d978a275c5a68aff201e0d041a38ff917851de63bc877f0e021c0c40987c50dd617bc29450119786402e36b86332015403e1b08ff29fef0d8c32482350de23fc41954b4d969a3fdc5e14b4d978a149c3df870110262d3436d834f06d21b8c2ff8336a01b18c4298500b86b61b8a804c2c905e9401e0d8828f035d40162bc8588a0071cd43fd871ea003191c3754fff86260bc27fec4010d993fee7f287ca9ff31b5c31986e29fef1ab45bc4ff58d5e2a8a7f9c6ef06523fc64098fef900e1de27f6c6d70dc51b9e36b86330dcd3fae133837f05dd1fa640387e89fd31b641b886fa9fcf0b3c1014fe59022203a5a6c2cf125a1bbc375835d06ca18dc3238a47169a090c06382a1053a08841014fe38e0620627f0c3a307bd177e20583c5089117762ee808b0bbd) (q (ReplayFast.packedGroup 6 0x424c85e5095a12a3f7a8cdce79098a3eb28ccc7310dfd462631886e0a2f712342088468856f0adc15a808ca2e30dbc32e86faa2db14c437051678d7e40922efc4770bbd4476207911d0a4945563d087c2a2a7196c861513389f23f62893c4fd0aa944763e187a10895442611785e0a12f0afc84b50c78d6e196c37a479f8f3e1eb4263446b8c0a11aa84bc2bb011942567c086c51fb141261ce83daa06b1fa43eb4cdd80663372158c2b123113fc62bc917a9aaf01cc8b84811894e449a403c051212906fe0b781be900300ec81a45898af216223ffc6d9218d1ff602990488ff70d847f845df8c86177a3fbc69122a51fd636d91328fdf05f46ab47e5808e44223f1c6d922391f8631491548fab014484b47d386be41aa08ac0350229079601b81e483cf00dc0f341e3806e078a1d7c039075d0eb601c83ac876300e41d840a9806602a2055c033015502b601980ac8253011c0944119806a046205bc045016d02e602280b8817b011405e40bb808a02ea0fbc04903ed046e01a811a822f00d408b43c980960f221e5c04b07950f1e02583c68f57201c3d547c990221f523c4c7ef0f111d3e3f7874e8ec31fbc3b047218fde1c823c8c7ef0f211e163fd87e08e6b1fec39a476f8f0a1dba3a0c7850e811ec63e987b08f371f4c3cd45f58fee17d23c5c7f70fe91d9e3fe87668f071e0c3c547bb8f061f923d4c7830f751e4e3c187a88f0f1e0c3c947638f921f8a3a9c7c90ec51d463e4875080272004009471390021e1a388c7ff0ea501be389806e8e171c4403747098e1601ba37fc70900dd004e37f8012889f014c22742c38c520b0a8b0c57d22d9454636c9150a25f1b64897512d8af644b28aec48f22cd2166313915c8daf1b5c42c50fd847243f23e8c6d90fa11b8e36b86e2a18b1b6486250c38db2430a83ec05120f90a36110828ca0c7087c831506580a2419284dc5792135167e029859ea0f7197c83d50598db641627f0c0531fc1412e029904aa07f00f481f503d844a40f208ec03d0239409636c902483ff01440ff420180a20802101c0510405081e028820687b7014c1ed43df80a60f7a1ecc05307b10f5e02983d687bb014c1ee46f98db21be237bc6d90ded1bee36c86fa8deb1b6437a46fd8db21bf2102c05104093f9e0288fe6867f1b6c19f40b3807602ca0efc57f03bd0e9e2be83a6824700f4091411f807a047a064c04d019116b62bd85aca03b00f480e4131809e04c2090c03d0241049601e81248b1715e42c5458f8af2163a2d5c57b0b5516a62bd85a88b4f15ec2d341f1807e07c21ddc04107750ee602083b8877f01041df43bd80820ef21e0c04107810cde36d833686731b6c19c433b8db60cea19ec6db067916362bc858c8b2315e42c846e58dae1b92370c6d70dc1426601f91609a47188c691475f80a24262386c06f0e1a1fec3af82aca32f0d5c1cb51959e9219a479f519383ea16e47a4519187b615f41d286a0a31f1a8408880a4a31b182c12382450d42462e25b84b9006141767748f910aa63e5a052c60b01493f8e0a0803920b9029630480a521091e8e32085988de7191c22586f31fc61e8a8c4c23901ce03b414d9187a06609a2227c44f07460f628c2c68f0d99460e0268051053546062e986cca2ff014c273517d8c8a1bca8bdc57f0c1607c413442c3858645628bccf4704ee37b28bbcddd04ee3cea2c4cffd0b1145d635d86d0a2e304b42899170a2e719243208a4aa2e31aec27384e907f20e941ec516f9afa38cc0bd8eeaa2db0fec20083a6995b1454656516b82de05ec6ac51698a2e15d28b3c651082211ba8b2c51309cd458e29b8576a2c301d401081f0a2bf15dc0c5856e9a7736846c881751a754576328848f0d0d4566328849b0d0d455e32885d9092a1a0240dc31305ed1e063c0878510351e5601e803f22721e52870c64522ad1e563ca80411a464564355887c900b4384402515b839a0e528acc6af0f29455e0fa8598a2ab0b041375153899e1b423abc75704fd45162bd9144a2a31adc897514f9e2e38bc16d8f70a29b05d4626514b807a00fc60d8c8905b6331a8a4c651092e11c28a3c235064d45162e486b92259092e1258612a287383c6b381751d2d450632884970d0d44fe2e48e8f8c9a1a0a3d0c7f70f41357e6ab8d5f02ea3a3a6abc16f02f6355a82ec4bd20b944f616986a0a27708d41af83269037206c85047958f2a00ec01f82b3047209a23cac79510cd44e6189835705ed1e563ca85c9126619142d7803b007e0b04134826f046608f41a088a903ea0d7c2cc9119064d44de3ac877ca26b082c6575133850e0a3c19f4cdd80de337405651318ca2125c340512f8c9e1bda896c64d0b5144762a590c48f2b21643ca89530d6e193c367868306fe1bda3cac0411a46249488e88cb0ca21a0423a848f0f291ef63de88110f9615523cac8b90c3e23b41d5840d0a4a1e5420f512b8d761434366511da23a44a632982b90d054476323886705824472691c5791a45447601d803f04de0d041348233047a22a41b191138de6204c7f783268fb31f643fe879e9a47174c2c4485990b200ec01f91130c1e348c33f82689a47180c691510f8a8615d2885c6410b2d1e9e0e087a70fde1d22883c7fb0e1a01ba882d10500dd216630188591a470b043434d0f80de441c0f14cc5829a0232659c7b30e63) (ReplayFast.packedGroup 6 0x40f401586d511eb088c10148d59bd201246de804b1bc623d446a84f5122237948248ddf097a3654931c0ff029204c26f2c5a10b4a1b322d1c0491b7a012c6f18c0d181615442a98de51bda0fe422a926309be412c1ee802d005e16842d18131010e02040ff903b095a189c34182850cf94c0635786ab13e54bfe0f89061045616a2122c2cf048a0cda97ec5ad2372169a97dc5910456401297cc62d076a164297bc15502394b8e35b92e2a5eb03c40798392a5e703ac079843c8cfb19f433c8612a5e3013c02681b6a5df0dac3e841cf8aea073c0e892ed0bb21a241c586d4a5db408404685db0da9475e208848f23ad4bae360918ca5d319342e48680a4af189491a468b878a495a344c68b0bee1a22893c693245d1ef63de90d0a02b40548934cd7a20e335a973c62f04d54b962d7866aa08b15ec82252e386d61bda970cfe521b94b7e1ab82eea5bb0d6c37352db8dda17c419352d9838e143c2ba50c38c9e430a8d6c1cb23593ff61e084031ff94b5e2e386d2a5ab0f14800881725a71e8422452d1a1a24b3e3e2880b0dbd4b2e80592caa59b18ec30d84810cd54b2e4af86ad12b118c6318922ca59316bc151866ca58f426c0eb81fea1ab123486a52c58d260bba961c6190dbd4b06164900905de054c08f49ef83de18bc133495d8c3227bc4ae92bf0dbe0d0435186ab258228245208feb859208f43178feaa5831a8c35789f692bb27bc351895c93df27bc30c86ad1402256495fc3470dbd27be30c86ad0dbe1aac3578a2513de0b241a08313233d4af684086eaa577104495cc63508714ade2ca8fdca40318bc900518d8db646323b7d0e103ea1f7c3b78302a56b176c3ca808ca56712ac25a80e708e50426084810b22171b1c350412b80560094095910aa5630b6c0f152af82624ab608581090d411c963c38724888712f407c8118887717dc302843c886f110c2fe843a885310dc2148612a5570f8c1cd8117251e0eb2954c151023d07de2ca81f6a54f0534821c223063516161de83b90c5a410a216c585085a0eea952c5ff0c2210fa951c02b004e05b2950c2ed02414a2636584090bc6164436592890c46178a826c3fd0b42413482183d88e771e1c39d4471897a0e6c1d6446b88d611c294fc6550df94a762a98fd88e330eb43c18718a53703cc25a52998102148294bc43109694a5607684b2a5270ff41ee52918bee181421f528f8f061cba946c1590a413f7e3348fdea517022c04184b2a5131b2c2f2528787d2441a942c5fd0c22099a941c4270866184a940c215006e011c09c90cca4ff1164064527d885e03b401480b2a4f7043404c833102d949e62c383bca4ef0434350527581f2045a939c1d903e149c62b3851aa4df087c0ff526d822a0024054526b89ae04c2934c4c30a35499e080811ea4cb1b2c18d526388aa137c1eb474b813202ca388c7110e951cb63a8872ca4c30e7482485c707791c7604880b90156445c38e525f822a4914094525d8bea205c376525b813603b40595259844e07c2921d0a324851cd609b925301fa1c7c39a8128a1a70104869525789f2131a92ac20d04163c3276ac0d1019e3b52929c0950171494606e80d31b491d8e1f88d168e171c2c3b185c2a49f493c55986b5170d493e35386a91511442e8c584e8a1434284843910aa49b1a4c34f84e8850308d4140504987ee4122925c1d503c53fee80283b720911bc63788ffb0ab149260aa8124a48f08f419d5069a0d21b7a922c7290e65490e32b8612a01b40347f652418c921bb291fc35305923fb42ff833ca47b0ce419d86930c0e1bda91dc649147148e627c84f316fd48de5658477157d48d61a98feca46713c48e450678c92419a918c6570d820f542d3522f869a477a916c3591fd948ae2f686dea45308e4135522784720a728c6c2c9231a4162912c3310d41488e8518612a4430d1c0b191eea43f1434905521d8822475e32b91d68eb70dac37c86fb0d261d6a90dc6b70df1486604b8030a3cf19748f352178c92291a90ac36124270d1c7f9c1631fe5484635c9204a3f30d9c8fc520f86ce48361578392a4171aec9024feb83de3fac19b520987220e4c18c91bb212d481e35b920586261b42901c60723a548060f7858aa3ff421c87051fd8d8216a2873c1f521c2439c18051fb85920ce2123c247067547e612191d2a3ef1a8c3568b7ea3eb42d429450cfa19e06ea8f9c08b010e148a8f8c1f51e7547be8138328a3db47b45568343160547b61a4834714c547ae1118204a3d3020425a51e786de1bf28f2c1ef23c718bc2c851e186d6476a8efc23d066d441616486a0890f441424351dd90321bba8edc23d23a547660f48266a3871ae48e151d787aa11a28eac34f1ff1474e1a59058a3a3171c36651cf87420ee28e6c6bd0caa1bd28e5c3130d9d17be7f285250bde1baa8e4c5af0d99471e01382d2a38b16bc1e185a6a387171c8dfc5a70b5617dc32c909b237e07fa8e0c6590b4d46fe0eb858aa37b0e741eb51898a5a46228ddc5150b9e1b328dcc22503fd46de1d6878300dd46d627a84c6a3670fec1fe86cc8b1317542c443b78c5a0edc80251b184860a828d7c6cf08121b428d6c4990ae946ae0ad8522a353074481051a7846217828d2c2310bc9090614e829f0482080a8d1c4c70f5a1f028d0c15302411d4e38587530555467e0f782eea33b))) (q (q (ReplayFast.packedGroup 6 0x4f860b8803301ba4e8e09b93a2a7bf1b2408253dd8096335a3dac3f908b20f5a282c1170f6a14129edc42f01654d4e076935284df0564291426584ca17fc13753d98e760f2a9ebc2d502314f560bd926d838649b43a2526582b649929e9c5a10405016e02d81bc9897312c0e053d182ea4ef29e7c40307794f361fe83da89c7138c0f853cb886a02ca9e4c15b0d96102428f53c781d202ca82fc11520be06ea9e2c39d07ee0ee29e1c42f09594f06200851aa77f036420e80aaa77b024c05545478d7e151c37e53bb87ca0f1a9dcc23101191dd63ba8738a76f17f423953b58122033405c53b38ba6188c34153b1820e04c29d7c09701c202ca37dc65b0df54eb604c8800a75704049c2528780964a1a9d4c017003e02329d3c015003a02329d2c105023d0b8e17186a0a4db445c93653a3808e433a1ddc40501e212b21cfc39f07754e860828120a73f10d41dc539d80960e6c8db539b85c607c29ccc12105ca1a829cbc4991959027632b85a88137026c04e8612a72b10140a784d50a3549e62019278a727111c05c5367806a4d9a4bfc03502820fc49b3496d92fe25b41a289d287930e6c2ca83c8a2a700ec074808c88a7114c22f86128dfb196c37e51318a8e454a148c62322610a1e14382910c254e462628128a71f03ec16d8114a71b021c04485a10bc94e2e0428083077a00bc0f8538987ba0f7c0429387805203229c2c155023d406e042901a83cf082c0ea81e6800b1e448668005078d244606d8910a70706f482f8116a7030fdc23291bca03f03cc80f537f80720fb48664d41812a02da3f7c7ef1a8205cc6a34be397c605fc0b98bd8a6fb182c2bc857f26da02cc04180eb26f707c41335379898a311a9bbc09f2109303660689c28e6b033c39a537598ae154c62a536d8c164db29b9c55319a14dc69ac8c87198e0b7460c536f819e300a9b6c26d24b209aa8d9c4bd23654dae609814118e94d4620e80d9015944d616c813f02292a762bc857b15322a742dc8a9a992b4d4489a8c94a4970b749255369828a04f46105367a19a1cac08b4be398a205c45f15365807e00ec136535d8c161a742bc857f04d6099c411935ca6c7035404980a8a4b315e42bf9258a6c30554291535f81be0344601535d85e207c29adc14901fe047a555caab15494d669ac8c1b05ae30529acc2d905b632229abc08703d604929aac0e7012e4d4e21880b2a6a3085c1088c82991700e401b8c8a9a1f0754687534fa69e05f40b98c10a69f306c0b78c508237046c384534d81aa03745f3526d8e5249b208dc72902354d2e21a83be96bf2d7c5b24cc199822f8c0bd8c1a998305f46605349803a01c4059534784ce4d16176932ca687345c2a98d1ea683025c064533fa09e080a660c17f17a9326664c8cc1041a32ba64cc21b04223262987c3fb261d347668a85531a394cf66108553183d4cee33f91a6981f30742628c0ea67305bc07d8fe2a66f34cc94bc5790af64a5a99ac15102494cce0948cb30a054c860808122a52f4a5c99093318b7216f44e64aab8b622aaa997c71b016d4cb62bc857f11b94cae01280b298df160c6375329826e04a2993c04b008e30e25b0c0db0e192d7e2bc857b16c216cc5af53258d1e1a6c2bd857d09d613a422a83d8a64734cc69086c519b54c862bc857b263f275c2d989cea63b0304237531b8af615fc1015319865a17cc29553178af215fc11581f0a62b340425e8d20a62715e42be83bca62301e404180ed01e63fc2987c57b0afa13441ed530d84ee1d4a985d11701514c266908d190aa631fa983c42b07fe0eea982c2bd04621a0a981c2fd185d208e01e8822a54f325461382db19b14a5e2bc857b13bf27444ef85b113b149ae0a98124a36715e42bd89af135a16c44d5510d87fe03b421784b49bdf15e42bd807700ea17826f4c3630f031e048a34da397d605ec6114ccb990e160c6654c0d938a16c44e3492181da4a5a488d10700b1240e07684ac91f31a3c203910c91d31a3c8d948dd845207c246acd091a3a1314621482382020264842481d8af215ec04480870bc1169620785288b47101c33f859381e612ca02bc04700ae366a2c0c5f70bfe0a72169c1dd05a5138e317900489bb053c935410b873a0ef202bc0491b7a012c6f18c0d1816015c0a784d707f604c401692ad0b4a0f6a02bc04b1bc6042c0248dbd09ba088c11286d51b9e37a46f786c511d2015c6d58903039a13cc46a44dd981630340258de3009236f402b8dab0296138c6e784dd026200ac95685a5040513760248dbd0296012c6f18c0d181613740ee8203030a37941e68da3254e07241c382e52082375c6ca81771039138e02b8dab0392015c6d5814b009236f40258de3181a302c27182030056077426e813089c737a40248dbd0096378c0278c0d181616842d28de51bde4ab4362813110460f3404644dd89ba138c350405780ae012c6f1810b89be37b202dc7450e52045202bcde9009236f40258de311ba164c2d085a51bca015c6f740598e8e070202bcc0b181a4ab42d180491b7a012c6f1805500ae016c02c810b1b9e1b144748131011205246ca81c1097a1d1c6ef8785073a17042c083bc821705349538131059a042c35048dd9bd201246de804b1bc641246ef8911206640f46d9858f1bde160c46e88f909ea2482488d03d1222053436a49118262) (ReplayFast.packedGroup 6 0x2daa45c03f007a0bd2a44c3d50d82195c97e54879c8e3f5c25e8fbea84f08e431482b3284d5206324948093871aac4e144b189624342a42c77b102a4b6a141c0b50505520e0da81b1013e0322a40c647142d51fe7cb8f89097a38ba892c653224951f61fe84e6a8f73c14723817b1b11123e2a586f8887f189c247843ea8f3104421e43c187fe0f02a3bc6ab15d951d68cc81288dfb153437e544b8142512a6aac1811aa90f4e1e992fca02b11f480a90d0a8e719542d3547188020f023f6c7ed083d51be3c587ce8b23010401f8590a8af05bca2b546d83ae09a22fac643081e17d2a35c25505ed51a61fa87b8875f160c1d7546782262232a32c6b90b4d518e32585f4a8c3058c2d2545f80a2014c2d64423881a108aa2ec5af24022be22ccc6390b721662a2dd121037951663169004a8af03ec09e805aa8ab0414091513d805a00bc89e545388f2107aa28c64d0d09513e04c816ca89b42d43bb9318a897043c0b654498112021c2f35429847250a4a13906304cd511e2d7920083d30b2c0f454458caa1af42d4544388020ee20f4c23b03d1510601f803b04c92ca630d8617165110fe208843ea87f38ac6bc817b1dc550f60c08ee2a877054c9335439847a0b241a8833c8f7f18f43df4bb9979a2ee42d98bc29c3b16f45e34d6d9c3a3a9c0ba8d6ca86f026c05954358bee181421c53eda7da0cf2a19c6b90b510fde2e391c30b16163c1fb839d0c5a0ee26b9ce231d5a05d46b9543182aa04821e9c05307a600c2a17c223040150b62d88bca8f931f243f8542b8b722edaa14c26b275e0a5aa13c26b275e489aa12c04f009a06d2a11d09b04015086160941f8c521a1a3b6c23503ea0c0413f87590ed9476611d91d8a83b030423550bb8b5e0a8c3445029824e06ba1d2c02f074a42ea0f4c1e903bd128e2519028a83718a411e8266a8331a943558b848eaf07d43ab93f4a82708c42f353f78d6e1bda892c2390c52184a253c4a722494fd62d890e0a7a707341b68392a7230f9c9c852b58bb24ad2826c2252099490e2bd9242a70704f49c14505828214129cec3e327394e660a99398a6bb17e49ae4005809600128c8c05323214df62fc937c825701ec09552d58c8e4b52944c23125113fee3168ffa9fe317e47f841bf806a06fa85dc65521754e3e09f938ea727034c9c943c987de0f22925c20b24954c1631493048e3b033438e447187ce11c2221c13b088507de10881f6a563085495852d98a7e4b628d6c543235949862019260a3771ae48dd520f869a483a9cfc6bd28314e6e0a79412885b101c216539587fa4fda9b6c22927354d8e2b09394a4cb08c49325341844a4f4a997c401273d0eee2b683baa62317e498852c78bf24db2950c17126c549460a992a0a1b7190c86d4ed581a63b523f2c0df24a11d7609a87e485570344155932f0eb9015e022805682170fdc085529f81c24d02914c401262546f635e929ea30f0fdc8de444f87f2113a36bc5fb0dad418e0eb90628b3f0fdc2cf50c586c2444a85dc6bd25f942de16693f4a0a30acc91447e38d6e4312121d05116d242dc5b8861916da0b041218b730c9e4ecc3518b6e8c2b1afc3f14243a16e2dc430c8b6d0582090c30a8ad52176104c1ae83631446194c11c8298a1770d1c4d44615a16e2dc430c8b6d058241445b48615047a0d3413381ef15021abc5b850b7a0a241dc5b450518c3a402c5b84b1186e244ba469d0f906591f5629484b10dd9090e1218b710faa2da430b941f16d91f56121907716e1090e30a86190c3a18845b68b69162215e4160824316e61b6432786830d0e08942e290512506461a209c5e90bda444a121c61d16d218645b68615048650745b785d30b1644a496342438c2a235c469836506c2288c56a941b0db6090c34e841316e218643108b6d1622194c85b441383ba0b4434f82430db6185446b88d3069e1b9437190bb16da05ac30b80310a622da41da84130faa41541d3541d8bd25074376541f8c2a48b4160835b0dca408c5b490610c3e1f849fe8b1108621a1aa0ec1f3102e20543ed876b283a2a041848300a83b07cc2f4941d16e2186430e8b6d16d248042d785c50b322daaa0ec6152459506e1ae8361245e2b52a0cc54b253d505e2048522a82b2c0c1af8a4ea1ff08b487f541389b204c2a08c1532749503e1fc845507b94e4601c804b0276502c9bf871f0e6e02dc00493908b571b042d5540d811602240ff802b0261502e023813b220d5026108858303aa0792a03c54909cd501632f846c8d0b18a43425403823e04940f593a8a803181c3088472a7ff03b4218874a802f055400b811ea7fb17dc30382668ec31d843a453fb81ce032280fc22f203d028605180a10c254fe607884b4a7ef167422b83d8a7b703b49ed53f5859600c2937c1d724dd1da622e80e709590c9e32884110c4e184a181c3030ed20c9a9f9c6bf225d441636d9104a7e30b2c16690a2883f102c20f53ef8d221b423fbc4e70d761fdc272529987f20f6214fc08525310a5e14f8607052d4fb62ff86e4a7d716e45b5527785920d2c7ff4fcd8b921b527e2c2350ff5379e6f38fcd088e3f1293ac13524e91ee686687b90a0d02761eb809d07b5043e0879276a7d3024406680aaa7cf093c3094011802207929f2d2830165005e00f801702aa101404653e387f602329c9c0952725)) (q (ReplayFast.packedGroup 6 0x14c8a488932af6430c56c880f11311f8e35d85228f9b4674448862b00a6013427887cd112611ac208847508e6155432d86570f964b8445647cd8aa218ac27887cd0aaa11f4450957700e601dc3f185228f9b56043e6519d8c56014c02684f12a1e11ac44984772339543e2788475233b4674a8752e1a5c22b62315c62b2af2435e03b80730a3518ae31585491125227e3288053009a104486b462b8c5622ac35688968c57227cabf9579113613c431587bcab03424c868462b88ea11f445085d30c561a241299022aaff55e403980770a45227e44f86b1112d55f62d88ad8aaf7195435e945eaaf355e42a18892aaf31514abbd071115951962e49464aaeb0fec26e84d7005a0f5aab9c22303fd55c6027805309dd435631a90d49c6f0eac71b556f816618a404d53e380a64f8aab6c0eb01e64a92ab5d4dd071954f6164953c979b402c8fb8bcc988b103c2928c4520e955a62bf8207195544de32291369c6f044c71b5567881e43448aa844caacb424c2d24d7782f635da956c3f907b50b4e2bd86c107aa195ca7786a10b5a4ab41694bb1883203142394b6f96de2ec2212c8030dbd108621285eb0841178e2bd85790bc52dbe3568b6ea26f0d7c89d81f5226e09faab1c2392ac541d63219074aac719748745561847a3fae1b4833686a30d447f5555f813200c25d8d00b176155760d8809f0369556e01f803d05e54c76248931ca5d70b24a4592eaa25f43dc8978bc28417012410550cb8c9e432a8f3c54523cd556632692fcaaaf0ff41ec50518c524142aaac5331fb5554e2ba84a10a6d55461a583690721361677f817f1b09553e87a8ae8aa9b43d456a47a78f4e1222aa5d0f5159d5526323864913fd551e1b08a08a8c708d4a3154ff8c520b041ab94fe8fdb0eac30f87ecaa8b178c344525d8c8e102c92e47ed88ee1fb2852d0a50dd9550e2798b9aa0e741cc86855418b62436aa9fc0fb20bf04f482f4b7986e22de28f8c36523e154f61a58338aa77197437b4b7f86d2476a5bcc5450df12dd65ba8b7f0b662de2a9cc5b90b622ef2a9bc6b115f554d62e98688aa670fec1ed553185825252377d06f0ddd54be2238e84a773101c9dc4ad9a0162b62863c65b1fd12c062a690c68bdf42d42f74ad995b22c02a96c37122a154ae1b8921a95b31ab456c552986b61b8a845d08b21a1549e202846a9a1f08840ed828503fd082e1058d0eaa3b054408e54df8e56046281ad03521c150f632982390566537c13554198c4e5472982c2bd26090ebe1f783aea78b05eca1e412b80e604aa9b6c35727892ca630c8b28a45b1ac4a0c46258c4a48b20ecc1d926d9549681c808d009a11aa904c34d2411546e187951a977716cc5dd5523a90603940da477b8ef644eaa7fc3970d0e0c3ca7f55218262009408380c90365547e20284aca8e71af4a39551d89421a1aa8dc22b05ed54460449510aa3319747f455178c9e5082a8ac5331fad544e1138396a957193c7f44a9b8b7216cc54d53db8fb652aa4f7c2c106ae47940f789ef27fa1f8411f93db284117162e2858ca033031c80c47ed88161fb2a88c081095d543e3e68554aa1b18f423e866aaa170d7c4fd539f86e24e7a247c6bf06e2123a92fc0f924bd1efe30d87bea9df1b04a775509847607faa83c4f916cd540e31d866aa4471944911533382764cca23fc47f08914b2690092c913dd43d6351900b21ea541c35286a72a0626cc9e281631f8a28aaa83c6a90d4e2a1aa82c6a316e1540e3518b768ef30d842f8c1630ef217c2a80d11314511f5683094c3206517c619785f10be61f52a7fc311094d53d631482c104ca4ff4133925b284143d61a086a306b60d8435494f521e953f6063836d055e197c91354fb89f21552a7ac8131fde0ca41ab94f4a2b70db48ad54f98472194c1598298a9b71284a6d54f786da0a62a7ac16312e953ce2dc90daa9e31cc499454ef87aa13baa76c629225153ae3238a76a9ab1924a6a54e986da06c2a73ce2f1c1e05cc0bf8e010e963542a72c2390535538e2fe86050d0553861a189f8a9bf4ebc14d54dd8106020418d54db8c4e1faaa6cc24904ae184aa6bc1791acd53563238a1ea9a70abc9e954d1872e0a241c854cf8ca65082a66c2b927a5532e0d781b106da4a7a7e2c6491f895326307829c876b18b420a83b500614b9e11e92e6876b0ed421c54c782c61f4aa51c64d0d8217142d3512d8c9a528c2e286c1051244b2a62c6290d05530e32694a2a9831abc54b54bf845a415aa5ecfaf1d120bfc7a254bb85920bd408092c0879f0f3c1d354ad809e01340d653c5855e52b28dfd005278a46faa5cc6bf091d50a61579428a60b08a49fe93048ef707d43bd876b06014716205866b238a1122a5bc623225152d62dc94b38fa6446487054b1852e089412054a38c46528aa57c407095952b611c89eea46b4c8409182d1067141661a990590bfe48d2a55d44721c112c632384b10dd916660fa8598a953058c29354a785822162050c0a102d9529671793211d6d4f1e04c93c68fd70ae43f5511386c6192411a91129897036c62554a38b8a1a0a3f3c64b08161f9aa31c40f28c552861608392a93f0ae414b549d818e06d2a4dc21d219d5266303826aa92f18a413454958c5209aa2cdc6410b3549061b19240a92708d419654919f2e3e843628f70a91f1894370548d8e42) (ReplayFast.packedGroup 6 0x338616a82c7198e15e42bd857f0afa03fc9ac931703e233b4045859519c204bc1ed53038336063c0d28c5118d62ffc0678d410e361d0c0dd8121269d4bb6027805125d9440e9818cff0d3a440c99d908927234dec55a8a69068e25da9bdd37b06920d0c585537b93d20d144c3533b94ae27ec1a48960a60733fc163869d05de4c0c99d4c479866311c2ca8c38a6bb180430594f6a67715ec163869d05de40cc300860b201607ac99d935d067a53dc52b8a0d068e258299dd00b0af20abc983ca450d56295a981c57b20661804305804d10da0abc14d5147a6063192526c57b22062f2c67f8a4d228e0db466f51478af61a74844933b15b1440e2fc8fec99ff33fc1b4914699ff440c2bd857f04e2081c67f8cb0a5db30dc17e8c9ca28f1a749175103a20615ec2bc92ed0682451c3be87db21c22edc8059306a5db0b1c2bd857f04e2081c2bc85f91fda4bb41cb838f032e32ac0fa9307176d4bb634782c725da1b3c36884090af615e41609108a6770d1c4ee52ed8af609c4976933b0af207d43528bb6a60f1aac5e552ed8af615fc1389111840e32c2881c68f058e16bc3679111177533fe56c81f5141921ae3538b88858f21ac699910310d6180430585f9058e4c1a322c313265a099a163c2c719fe440c182860b0d3a15ec151837f066e0b045e28b050c8a0d7c3b642c799fe440c976815b10d6180434e85f926f608b49c8831329162eec3409129058e1014436808ca72308b4976815b06364e441578a50a72317e48818fed25da21ac300868122520b1c3ca840510da40829bdc5f9220621ac300860b260f15e42bf868317760c5c189937a99ff50ac189958f0afe15e418b81f10bf2440c7f68cff0c161a742bd90e906fe0cdc98383452afa2bf2983ccef220721ac6998cfd26720de41c2886b22064c1c65895a719f54c1e2bc857b149a29442d88a44a5db21ac34786cd260e4bb299dcbc903ea295299cc6010c160e141bc8298a60f21ac888c5f90c024442976cbbb1a65495692a8d02a2c7458c6384bbba85615e42bd8bcd17762f123b1c76307ea0fcc68847638ec6347a95ac5790afa4c1a92acd170b2a32928b1cc650b2a31f27f8cff11a6533f62bd857f11e9323667e85831919305664884bd18293fc665885951a1933fe2bc857b2859327e175926a991734cc6808583192d242e0b4816b210921aead08313262e325c485857b0afe08c410192b506f25684365857910d6469c2038c9f070e0c4c98b88e900fe37bcac5881d21a63fc4092900b0aea322c2a886c30afe15f48b1841b015e00c499c8107034231249768ca51972495467f52ed8fca330c10992eca67334846808c7f262330a499c8c5e99ff34446398d0319fe307c06d8145097a4e72976cd21196233ec6868d01181609d49c852b592165684189931721d3182c2fc82669217568418983851215437e52b835f1615415ea858a68921717e47f6857912162f0449cc6af1541242e2fc8fed0d661aac55a486bab421b2c2fc886b25da242c18c82c72b364ad2485c68f0c02182434d857b009e0134029893908da13ac46790df121524de0d1833c90d756842ec8c9f0d9615ec2bf8231040618042fc86872282555c874886b0af6013c49c886d264a07d44858ca718661314651486bab420c4c87485d9193e18042fc8687095215ec2bf82310406415c810893710d623cc0fa9467182d43a664f86010bf2568434384a90af615fc11882030c16460c14c831906f24ad264fd5a30c02327c305857b0afe08c410190e8a5db15e42bd84072675327ead086cb0af615fc11882030af2568c1898319193e4c4420391a72b4a4bb4ad48cfaa5db21ac97655a98af215ec20391a70cfe569e13a8cc2a56b3fb495a55a58af615fc11882031961327e34e857b175628f40fa8c9f06be48bc57955a3ab42182c2fc831306fe0de498b8266a623568418993170d96182c2fc9309070e0e2c13352ed90da4c4497655a18af615e42ee82312af21804a10514da29a567e0bd81711821567611785e2ab3718042fc83850d0d440e30085f92205566630585f90582099a98ad3151851565e1128200a29b4534609559584421d7a642c21504323212ac9c68f0da10ab610c80db0559564664d8595199932866418583194131be6378c62857b0acc15e875ea85b50b45e0558f8af215ec55085b115512d4e31c863d16a55636112875eab1715e42bd808501061782aabc57b0afa555aa15c57b285616f42d88bc8a85715e42bd942b177d56263348cc2814b03fc05255878da210248845377820e4ddaac2c68f0af215ec2ee82250da2560e20485e09e2b0b6416d8f14aaff101425953b7a76e2dbaa33d467109555e620385e2aaef2ad44f48113171155962ff86070d054636a45918caa1f14f437c4c4b98961d729dbc6a716e544062029100a5c35594409459ba1ba421c2cd519d8d4e2dba8a4cf051fae154c7e750c38bb2176c0464fc99e0a05ec0b88e4724ce3b1a407c4af0ace523a3e6c5f7276d18ae7e4804d00a618ac3e6889b101e22446f688929f931f3444d85670c563f6a448c48d08d5203e40788a111221f3444d862b00e2014c02680771f92224c23585671fb53f262228479095e3f42407c7cd113618ac7e4880f11593f2602680530c561f3444d914920e2224a6f6cfd11f92111c6f6480f809a)))) (q (q (q (ReplayFast.packedGroup 6 0x34042bc810b27ba342a3ddc1471a0205ec0b88c272432317238bc1471a021c5c3dd817b02e2306490c8c4e8f77340469492b50e2e33440a380d5006650b43b18b3d27ba333238bccd1028e0354019868f0da650b46808d29256a1d8c2bc857d19ba1eec6109313077e042c044841b1a0a499c9438c570e2e05c45dd47bb828e03540198d010af21b14420817102162dbc95a85790afa4c4c1df8089083614b486985c100964c9c9ad8c1c8b8315e4037870f0f261eec2449109245a1702884c6ad2a71434e60f926718a921063628841028d3376668814701aa00cc34786d3285a340469492b50ec605ec59e8cdd0d8a21064208cd699bb33746824cd1828e50b46808d29256a1d8c2bc934321a64cf48848cd119ba042c6824cdd843a051c0bd80d51a02012c2bc857d077e106c66e5109828e340469492b52686434c99e817b1a3a0354019868f0da650b43b180410d3615ec2a98ccf0d8a08749b993751a06012c94387090e2e1ca4a8584f322124c4c601807701164ddc98d84eb24aa2e4aa85d275033a30ea9bacb3d1a014dce0a3817b1a0234a495a80d526ea4dcc59e8d02a6e7024c01985790afa4a1c38b925f0155434e0a380d5006650b46808d29256a15e42be9313077e042c044841b24ce4dd4049817101561c5c86992871a0a154c68150d3aa1608749b940ad8e2a02b2602c23121a52eee05593e9012630145dd8c56aaaf2f749a28be0aa17087410b8ccf268a323aa7bcc5902de308aa45cc5902e6339a67fc04f19fd519e3b082a8a8b7051409b8c3c9947012c0248ca2a85b05140a18cd08ebf08243af8c949a83516c6a0536f81ba4dba9bcc6010c124a7c0d584689993347c9bc8d0a986b326c61a8cc892f743d44bd4aab8c1617e4956826a953b15ec54e8aab111616f4551539d81fa4cca92fc41b077d051e0a38c7f24be302a987c55f1a5d4c1eac48d32a55b15fc2be804d012e00c434d869d031a061c0884aab8af62aac54e525f832a34ba2dbc04d0589167e3409336828f051c2db8d0126260ffc2bd84450b3e15f42bc93cf24be48a4347939d0d9a4a5a92fcd17088e342a8c7c13524bd32de30085f9196e0e2c3414b4fa6e220aa155c0910555266e7f888fc8b6f051c5a78d01255a34042bc857d279e02d43008609231e11b468586010af217e42bd899d0b6e266a8c7c6010c1217e42bd859f08de4c3c3409185266d2d3e6808b4f255a3462884c5790afa0efc689841b086a4fa45f34ef38af215ec33f9108969f051c1e180b508ea2d3a634cd1b098a30fa5a7c6090c0211b42bc899b20161aac4d145b78b621a044cf41479a022d3c2db814718ee2d262bc857d2695051e6268045016a1a3c30086090af215f45ed8033229a03340bc922918ee31ac63a92b5167a327c7798c7308da31c41df93cf18d21b4c223841b18fa051c3628b488b6f2d3c68085790afa4c1c6949229256a2cf42db918f279e4e74a168cef02f22fc2a16c68f193e0e24368942ba6462f3499dcd332b1234628c7cd01016a34a459e85b7231e182495a860108da1a3ca15855f032e4ceaa15cc2502ea2fb28c7cb3d24521a3c34d84e5032213aa59ec579021516de5ec80cd0066340469492b518aa011405a86010c1211b462984470b6e4c4c68080410d1e1a6c34e869500ee463c0c88c5a8b6f314c95a8c552452315c1f8868f0d3615e42bd857d077e4f3c9ad841b18ba13ac616813b098a2cec2db8b3ca73b18042fc8680a60f4c1c6808d290abe10d4670533b8dee153a983cd010af215f49a58d24a60718042bc85f90af61774ace8686969f2d3c69752ed809e041c66352ad87fe4c4a5a7c18b18fd2d262bc857b169e2d242dbc5b10b6e121a90cc1012626022408f514b8d1e1a6c027805309d5451e0269218a2230e1cac9510384f20aaa818c4310a7133fe07f908499f310c4670d00b0a692eee0268bba99bf15ec2be92ac99b7140c3538506998f15fc2be803b2abd078e110828b0ebd00363a2874d0e5204fc10a82db022a00340f14cb784621b2cabc42c78d3a094c1789258857b18042fc82bd058e563434142c7858e17e489487eb044a55e2163c68f19fa0b1a64ec68f2b0a1b3a445c5b30b622f32163c2950d9d02961638cdb014a0be42bd857f222202941ae82c7111634cc300860b0af215ec14a8299057230dc2ee4c3585fe30d2628c22b04cd0c1e1608c36814b0294183837b19f530de34785790af6561c3674bff8af615fc1108202949b451c6344307860e0db44458a4c977700f42bf857d013e04040184a4d8c02182c14c829519f1222e163868f0bf216bc89486cf17750c1e8058cff0af24c1a14ac57b0afe089410140a599fe29348818cdf014a1a74305833d058e331c97682952296242a14ac2c7052a1a7484489fa852b1a74305833d198e4bb4aad890a814b0b1c66392ed0c02182c34e857b052a30dc183955b05de0bc481980ff0336063c0d2908518a231ac5ff80a5011e050c067829b016e283438d81630b6b1d0c0dd4307860e0db44fd40a58d3a556c17782f104aa029214ac307058e331c34e85790af615fc02382fd027232741018207052a40c48198209044a2ffc65b82ef19da03444458aa12b1e16d43a943078af615fc1838c9d06da081a183c2c7198e0c1c16a85790afe0bf461b8ce12606021c0a481f126b1) (ReplayFast.packedGroup 6 0x564443e838926b10f2665782fd19b1078e3dd869d0af215ec5ff838b03c6079401f803d122a556c43f92a700d60ea42c18ca119960bf461841e5809a1eec0ac84050d1e1a6c88a86cf251a13bc2db845d2515078e5fa8bf905fa2ff20dfc01318fd01965f8801300ca01a42b6856718ed01a606c8d1880cb2fc406c868f0d36019427584e90a762cf468c406597e2004c0df81e500d2078c0328c2f0ad630fa0f1cc750ad6346a034c06b075218242fc84410ad631fa032c55101ae0334009806500d201ac2bc857b051e2fdc6338c710f76078c1cd84c522c60f2c58f8b8f0f1a0eac3d98502851f15ac69441e597e203640098c731a26157c68a41bf97e2033406c857b0afa337c1ef8c0308ca3452033c3f92649004e034806b01aa033c2e08013269a2f4c3dd81e317de2f7c0f38be5073616540338bd7051e2f6407e81bf03ca0f2c39d932883cb079c5f284c3098a2fb45f48561080a055428d41bf802603540338bd700d24d340678bd30b82078c5ef87bb17de079c5f28595037e01ac1cd804d01962f540f284c517d2101487f82fd17c10a3e0d08bec83cb4f643ae41bf80d615e42bd803f122a160c5ee4067802603540678bd3034e2fb2009c5c101ba01ac1d4857b00760954009936f04b2323c026809703c6338c65280670b06345c0f283c918aa0a3c67f81a5183e33cc16e81bf05f2069c66792891a390f2612a8c8f1046492c60f428f81ba004c61d85c100d6095464780670b06345c9b781e3194a013401d8097210a032c34d869d02220a3c17f8cf2851f08bc01d868f0d3615ec2be828f26f206ac9e6903902aa13a20f2c0dd0026170412a8c8f26de078c652804d0076025c84280f704b201943a7872b03ca30ec17f82fd19e60dfc66741e599c600ec0f2406781ba170412a8013191e4dbc0f18ca5009a00ec04b908501ee09646718065079233cc033874f0e560bfc61d81e5a5da33fc9a78c1f05ba0452033c1d500ce07921e4c5c106fe004c06e85c126de078c652825919c615e412a8c8f0d3a15ec66782ef05ae2a6417c81f519e60a3c4f94013819e004c60541e788b22cf2009c01327fe0684692405580d60ea464685951941004e026803b012e42142e081e30f76095402a80cb0d3a1c5c1e480c904e21fd457a8b3d0026079c64b401381ee01ac2bd8c2d186230cc61c8c4703aa0e6c0fb8ad900261d5259ec57b0afa4a620f3caf5012e170401d8cff034e2cf4612809700d6160c026803b210a03dc0f181e705ba09646754b3d84b24d3a0f3c065022a1cac3a781e719552bd62e087bb1a650f2638b804d0076025c84280f70b821eec12a844508ba11641e4401380d600e40ea816500250f2634e85c103c6015403580390c1615e42bd8cab1926316c6218d091a5a07541cd85830b2a0f243c781a500260cfc0b28af48f77101c7794717812e4d4c38b476387360f1a38bc5c103c6032c654871701920a3c17f8cf48e2f117469245c181b6330a035cd01245201aa1dfc3e52199070e1f490cc80d734042bc857d279e17040e1806b1a3e084467e8ca680d7070c2e0876300d5051e64c8255192901ae0e183bf04221c5c2e08d011a524ad40a387bb194a154c03547bb99fa1702035c06b00ce33f460b8bdf192a4cb416a93d4877f1c5c0e1806b00ce17046808d29256a051c9a18c27077e4cb416a82e919da05f43dd926d17dd1eee2e081c30ec70efc12a8cfd19311c5e0e185c1268a0efe67e8c94838717046808d29256a1d8c0a385790afa1c5c68881c32696054c5f4926718ae4f849ad8c3c83871c5c9ba8d050f76051c6808d29256a344406e8d1f0af215f49b48c21006a4a1c3a383bf086a070c5f447bb9a0234a495a814703724c2238bcd011a524ad40a387bb028e2d242e08d011a524ad43b1937512021c5c0a285790afa2cf401a8709222e0efc6808d29256a051c2a98d1d028a106c21a8be702f64dcc9f481a118052cf60a38b490aa617046808d29256a1d8c9ba8901028a0c142bc857d267a4d2c0a983bf21a62cf45f3841b0e12445c5dd4b499a0215e42be925f1a0234a495a81470f7634a468092b50ec617049ba8c191202051c0a28305189e2d2459e8bf10e12445c5dd8bf3183a50ec6294bf3a56a2fcc0a9926718bd2fce60f8c11088e2fcc0d08c2496932d246804c4f9a52340495a87630b824dd44808147028a15e42be8035220e1d1c0e1934b17e1070e0a3817b038530664808147028a0c1468092b5008215e42be9313077e01dc0448435269a2cf4384806f222e1e4c2428d0317ce2eec8698c5502f602ac9f48007180613149bb8c3a977705c49de4b3d806a00dc019955717a9240667e8ca2908305bc48047bb81964dbc9a6809727951c5e68085790216051c6808d29256a345c06e9343028a1d8c685804b0e2e2fbc01987bb19ad1c5e6808b491a5117066808d290af215f442087170b824d2c5f7490181f64d9a2e0cd011a52210438b868f0da6051ca1692b50ec615e42be83bf0216106c21a8be517d22f9c5f0804b0d8a154c06e8b6f0a5a24049ad8bd5006a1702480cbe500962fa4347869b09d62f5c26289010f71210630585f90af615fc420821b043a085c1088cb5190e326c129933e908308242bd857f19b2083c1018cae8e2f33440a3942d1a0234a495a87630e2e1eec0a380d50066)) (q (ReplayFast.packedGroup 6 0xd7c182831328262464a22863f0eda24522c6c015079201048f2885c8ac3170400a401b80360806100801480370054805804123ca006c160893c8037005400d82a304030d5ca20401ba0162494331807d00fe006c2f3900b0792219c31f85b712a6005400c807d0b8222a40ff823506be51143ab893280371cb400ac75520160f242c682010036005443388530b8a1a8c4304201807e01042c740158b1a006403e83c90dfa1f9c87b82010ac200522c6c6fd0fce43dc2c6807d00fe1fd42f045619f6609f47a4401b8dfa1f9c87b85610eaa16343a7801b0b8a24bc2d8891e8b8b1f9c37e85c50b1a181200dc8b30b6222c200ac7e7002a01e41e485c50192376c00c807d07921bf43f390f70402005403c85c50192006c01e803f1b7636c46c9827505ba0b6c6e28dd5070a37323f3c3710df9181603c803b008201fc90d93f70bee181421d84410aba12ca2b0c58d0ac21f9c48c45618eaa16342b088b48fcf163480586ab12791d5680585c50eaa206c465475587921d54805881b10cd1d5600d858d20161d54357893c8eab01e403f858d0b8a106c25786fd002a0f24064803f08f2206c3aa8dad0f7e0dc478c47bf8c3609e413d87bf0fce1fc23aac03d1c7e006c16d8f7700360b747c8900b00760e1c4238d8302f63bea37ec5b70df917162db85c50dfb402c40d89528b8b206c805801b06e2153490d88b88037163444085b7111a01e400d807f0b8a1d5443d884f10f20dc437e90f7096621c41eb887f08fa0f147e1484f8b6e123c44647558b8a16dc5bc888c8b8b163444083c9109e16dc446801900fa01fc35e86b7040221fc44185e5232516362e28755069a225443a875506821aa41e488611146247c89d91190b192256359887590ea171680585c490eb21d444144d189a2146a42bc235226d1d3e42b874e90eb1a9c43a488783ea41d243ec6b716f1215e2de85b3125520ce20790728b6f402c42b8833007a00fc44385c1115208d487a887d0b6e2522443c833112a221a45cc6a91291225641987f50d66249243ec8570c9220cc2e090c51151215e1e488332016219a425c345222520ce41985c1103520ce1e488330d5a215a419c8330d5a2252419d113068e1ab4419481b8d5a1abc43a47958c9a51923aac03b007e1f822e2c6290f2916de1a0881a8b1b00fc02086230b1a16dc2d790e1125d170601e803f069640222dbc03f008217121e4c3c90d5a1d521e5ce0d1c7a154c72043c98b820f2c1e488a8879716dc1b08755007a00ec01f804104720f241e582af0fea24941ab884704d2221c089863511720eac1b68e308cdb18ec33647f5807e01048f147558eaa00fc02091e311b51ece0b8816f1aa11d561e486ab11d91d3e2dc89148e77186496845c1869a0f2a2dbc5b7205617021e4c35b07911706425873b11e608e44468113007a00ec01f8041055e38e4134862f0c6a1704493473b8b6e1cb601e803f227117061d588bc8b6f17042db47179a8e38140b88dfa8b8301ec03c807d00fe0dbc87b902f2ac516de47986a7129d16461ec84ee8ac318b42c843cb855e51021e4c2390c664d92183c051009a184430282a0851f0e6c037878724d20f1a008c58300220eba0f2c0e703c9079ea3381c083cb0fe422c84ae837f039c1fc8459270e0f6206cd2b10e5a4e3a034d065244e07fa033d19d1351019624b942080ab06fc032828f037e01540ac8065080a0f2c0f2868f0d36148c28d830701b2079c1e440558796079403281bf00aa1a3c34e806719be158468d8d0718d216dc12a87bb05de1b4c693933500d22d7a2dbc1bf079615840328055019603642fc860b04ce00ec55593af02a24d5ca01931b26ba122c94f4561879606fc02a82591976034460381951a490f2e8058065206201520f2c065037e015480581e50ad640c20f2c1bf00aa00ec30585f9070e0e2c1339345255a036665d80d1180d01960df805500ca0f2c06c81e50a0700ec95643cb80d60ea430485f908724ebc68980d3180d036606c81e3a01614da06cc065037e015403583a90d1e1a7406c825505e6078c29685690da20e249b89315150a1a8c54341e381b206fc29985f907123fb206cc065037e015401d92ad03c501960df869d01b24cd496f8055037e036403280cb004a402c2fc860900d60ea405984390d1e18042bc857b04aa14cc2b4855f28321b442ee9323179a4c1c68a406582a21a74032812103c609541c482ee81b306fc02a80d900ca07961c581e3a6be2fec0698cb881b34d140df80550196182c012838707162002032c03b0afe15f48a3405597e2015406b80cd17f6004c6338195197d0156032805500ce337c5f880cd002601ac1d485790af61eec06c8bff071630bc5fb8c7518fa31948b18c7105fe13146368b8f18de067c9a2914d137103660098bff149a036462482fd196103665ff83831869019e347869b00ce13aa034c06b0af2305425e86a7184e303c2c18b9080cb01a45f8405597e2036468c806517e2035c06680cb080a06fc0ac805517f601340f381e309660f2c0f2807d002a4c6c9ae80c887971a3c34d928d0793065427741e58c0217e4861868283c701545f880d7019a2fec22e8cbe80ab06fc0328bf1019a01540f38c0a80ab0e2c0f187bb17fe311c02a81e5181230042ca8bf880ab2ffc34e8579007e00f4aad83c900aa) (ReplayFast.packedGroup 6 0xc1418c8317060207cc2d685a905420a6407288b08b171ae42e386ce865f058c1974581a0064ed22aac55528de19aa260d0bd02c6234a170c1c9038a023214dc033006e00e401a8e131a8a10d470841ed86d645420e5c36b24064b8a0c1c34d20160d5c0e581830d5e21ba0c1d00b06ae072c0c186af1051060e80581cb0682058c019803503061cfc3a08777101a48ac19641cb8682211440888a6838f186483490b08187174c90040638b620172030c3ff095d017e0e381cb0119017686d90872001000680588e700be24c447381ed2016253c02f89230b2e241c00080610b5e175c3658825117a074447585150a2e13c401c803500ba2214aa888a706c2018c3eb87ab0981018e41287a321b643840f988c901862192030c05d2402221202ec6b511d5000647381ed2016017c4a7892305361b5418c8597120e190441282e1090a23241e288e110ca0db40008791056e02fc2c082972066162a000c92300020174031806100720edc45b90d12ace1f0c05b87990e3e21743c285c2890b07342a191ad090a15d2170c1cd05361b542cb890705c20edc45b86231192150c24985748c4719041e288e1081621943ec8479296e24ea14dc597120e19042d785d50ba624ec170829b1192238443282af22b50a6e0e680330072150c2ba8475091a22dc210861b0f2e1e6c83c87f921c219bc43282a322b5030e32f808d056e1264061829b0c22446a170c825060a0c4c18c8791110a209401b8035235a232486d88e10fae21943b282b705c20d049e94597904a143435d921f2256460436888850baa175c49d830506321e4446d85af104a00dc01c80350a7e46b42ba88c90946246445b885d0f2e1d9c83c82e121c20d049e9886480bf239c02f85968b37436cac087d68b2f21f435688f0890b124c3c8405f8b2e017c35688be80bf1ab447381ed129e165c2cd82910c82017c28b85150a1a208447186192162205c3c584850c4616bc2eb86cb0cda22f415181d1072e0d048644623891a18b401a8ffb0b16150ca0e94031c91121683788ae80bf0a4447190b1102e1e2c83786190aa2017402f8063006e00e431185af2a0612143d287b70a123ef42c38f1c8c471b5418988728523174c1484597929e165c2cdc6ad11b1165e0f688e711a20f143209001102e1f6c2cb85af102a1eb43d0859b12a6253c019803511c2188c40f86fd0d5a22bc410862d076e3fec8028d811c7610bc4338fc30cd23d7c15b8854903f154402e805f00c601842e1885f0f0a1d1c26482ff038207341b68eec8c47239c0f683c50c82400440b87db0b2e16bc3119129103e0102468c9530d5a23424a9d21f0d5a21ce357887291cf239c80586ad128d253e355900b0d6223aa470c88720f22054470493190fa25420e7c4a1039d23861b2917c83db07b48058930902300cc01a81630306513439f41ed8d5a2382020c2c10082174c0f686891022129c18c86d48f3f0f14321840f0f3e112200ac0152201242e00a890a92930054861493d802a4f8a499c01529fd24be00a95249257005491143d3802a0f4a1dac0150769128e00a84a2894f00542534929802a4fc2493c015216d249600a90fe923f00549cb41cf802a073a48cc015203d245600a924291e7005490448ed802a462a15bc015056d236e00a91a89197005484b48bd802a32b2408c01510210b1600a82c4917300548514415802a105245ac015210922ce00a90409163005481c4031802a00c2046c015011922a63249082851f0f8c14748a386ca551a44ec20523d6089436a4895838e45a2446c015080a43ba1dfc04b077d16360a1858c8023085c008488385924632105c03704152206353954c90ff18a4a1e487ba36601aa0fec54903f91bf623c86fc90f315ecab4487588224c723bdc35f0ef5045609a81148fe303ec3f8476387c61d8a01ec3fb007921c635f950e879f12dc1e7486782a6055436a486185820d34a0d4585a626161223fc63d08fd217630d945290a70054204822f2229045607c8114877f03741df484f87563eea423c4c51bcd206e73f84471d05177e85e91550bbd1fd60ea80d88fe305dc89a467da23e336a01dc6270f2a45142bd86d7227e4ba401d8d0f20a619f22e6c5cd1d1d1e4600a90208e4300549dc43c7819e3502005c7210f2202e400583c687630e6c1f183b08fcf021404185e48fb3165c3ec844886e7031c32f8373236107f600a865f0d820f542d69019176207f4851918b025e13ba3b6c0d517751d5e1f583f31f6d1d5601a80331a851d3e0aa93a48e5b18f43c587a108f2471237ec40b0c7a1122302c27904ee3ce22f3cdc11b6e09d46ec45e1890242f485a87cb29f5172e1579227052e418c9fe45c5802a1a6487d90b88b8338bc0bd8d7a8b6f00a4016816c8b1b05c482d456181ce49fa1edc3ed07590f2609d81391ef1006e0b8801a80b7050406e855302fa016a136c2cd05e9080609d812880ff120423c8ac880fb1dfc87587c5101a42fc295407b802a023487f822f0d9d01e600a80f3203e43fc36740418c46174c2c5403f802a013c662403d89ae137401683da8077189c326849f0b961a0200dc03301aa4e8a00cc5f70c0e09b200ac01b0d56158400a80410032479444e4019802a16dc1e4807b00f200f401d8019007e010403e807f0b1a47944948357040207fc17b87e10546))) (q (q (ReplayFast.packedGroup 6 0x317662e8ee6848f091419c8246997f09f479141118d3a1a6c0884cb9924e0bc2237d28508dd32ce52c848114bd32b617882f70d3a0982655c69d29b130e60bd88ae810b012c0238e5681030214040851e8497096c1254bd998723be23f7d16b1bfe05c46a645c382b60c6a007c7ef001e170c6aa8df897ab45345ed959f17aa05bc5ec4ca982fe3562652cee31ac605e474940ad815a416a64cc96b13920d144be498393ca260c1a2897299272f8c63b46058c0a179a3b9c21d02861dca647c2211431323601381f098e3093412e861298df0dc40d84c6da57202ca634ce2902de3ac262eced30cd23b8262dc5f72931305e62d8c171c15316ea1f817f02fa353260bd3c51ac5277e33189de982b305460b48af8cc622bc45b847d1311277e99889de87bb0fec1ee4c57a76206d25a9c63b16a52a6e7338f6d05fe3ca2130c26127cd2a663318a9b0b7a2a6262ac14f2761314ea9c8e1d1769210609e8840989f2b64574879f159d311e0258049008a36d2610c035007200cc6a544e389c649cc6104c17982e37c409c8e028eaf0f943ab4c3f987e3dcc73a82fd1e6d30fe61f8e6905f2398261fc2fb05fe3caa61ec54d253d22d604a85b48223044445a4c3b8afa44f261cced70cd23c0a60fc03901ba307a61ac0db01ba3d8a3f2c0db0fc9302660487e4986303740678dc8982b04f460a4c0981be302204ec4e3005e075c04e4c2d8122416c9858744984315fc3504c1f87d6335a60cc047183130760288221011930660228d96823700d408d49299252458260bc13f027a04d472a494f809a253a0f5c1eb061e0bda1f4cc171fa60fa47e14c1787e60f947e54c0f981e36940668d5c982b050c09b8df298230134070808c8fcb3b543f28dbe981f03540678d368ceb102429046738cea17a43394c0b8cb2517a604c0d11b4d300e0128130980304f40dd40d781a2035c69a4bfd829a4ec25fdc2a5219d16d605c871b0b692fe60c594008387012c0e14bf781da12d25fac75d248a49d25f9c039236d2fbe26288fc97db05649e04be98bf2182421e4725888e4e4c392876285cf0b9c350428985123b425f3cbe71e96084c7894be7842a08647874be59e5a08347a74be183ae0a225efc1bb224202da1d8d28f07612f7649e840923812f5e11081fe848f091c01847ef801e05fc3f747178d8213aa1b9c36904890ad683d908903fa0dcc15a8fe68b8705dc0bc8d42801f357c38b40099fc612f4004800f0b8510767e78d89083a3efa37ac6f5032e1bda4f1d0f513c52f4e27c87bc88430ea4210499596be2b62426c80515b10576096815c85c70b2417187f3a0162614192c6ad12f10b8e34982e3204a0c923f4c7f32a190c961af92ca863f152c90d42e386ae0d8417189cb06be25841ae8995109a278ca7e936d0b9626944ea80b5032a061c31e847d0c2e103c225879d0fd20c7c1928eb4909b0d841af8961109a0d7416582cd0d3a1a643149125082a50a24cac36106be25841ae920c85c70d841ae81cd06ae0d7c4b08bd3132a1a7c34e86930d3208e431a82af04ce0b8c1c64bd386c20d7c4b0835d039a0d5c20d869f0d3a1a4c34c82af071a0b8c2e593af04c92eee189839085cb0b9481f4bb1a34643422a0c5410df5207e40f9000972310548234b8f82ae03c439045c58d3a17125bcc7771fca0d8496d4b5fa3fe42a200ac04d00292d3607e83f1273a141e35385069693087401a813f250d2cf6301860d08d92c7e304860108d9161e2e7808c880703b41ff93c2873f03cc33f8407095d0a360eb828d00a2100c2c394d9082a0e7a57ac4c501f2141255ec1590a352aae93782250cbd017696a866900b92a161518394949b13cc80b90b0865b058c813832c9433077410149f382de39224ccc16d2959130611a84c092a7154c75f492fa83a24ba0aec1c502b9253e072808c91b7043c46d493b9dba3dec2a98f76926318eca7549239b0e3b0c0ba8e448eff1dfc3e2946091e3104432b846c91d74bc40db81b101c60232473c051044a0232471ce4902de3c1a1e0cf8907823e42206c79921261c0c20648dba38e05b246cd00d0dcd234e31f863d0c722862468c18102fe3832464c499092602323cbc5fd0bee013402984728847108c6b08edf0302381a211c42302fa1e5a45fd29d1fa122de2408477133d22be4e3898f08f22662453c313258a0bdc3a79204910b0d94965488380fe48dc577407f80fe2af423e8ab690e73aac75f86691d9521be0b692f090cf1aeca3e86cc90bf217c579835f1479217e1b08365140521760b190aa90ab4e9c9d4816c908b022c043851a9053087409c80d107d21c322c1c58307de1c2a410c79107290d4e164835327d9207e40c8703169920561a19112902307140e489488a53391c9248fd6884735dc713440d881a186c24084230a5120361b890f6900b07d462247ab8ab2201436f47a5a5a61f0a3d1c17d1acd0ce6168816906711e5e703817f1a911e1604491e88ecf08ac11882f28ecb1aac57e47418c424b3c85e45ef8bde200a39fc4550a9d1c66320863b242d0ef620183a107791bf682b836106ca27aa337c2392a11197e17782cb03fd10be21783b88137026c9f2462382760f9c2628cda8a0f04ec2838cb30401108e2ac81710845155631e847d0aa9170e9df841d0e3116b61a588828b2f05549e043018d72) (ReplayFast.packedGroup 6 0x382c0d7435981b603747b0401b886e110400d815506b2337ca0b85d78d7616366958cea8907012c662435980360d6492444378882006c0aa84c3086e100498985230d76120a220c01b1c0e198c202844127f2338c25580e70a924d6c0d745558c0618342394441803610140aa84c30a461aec22084838d8605549ad9249023e0b5407b8cbd0e9e31046698139025208643ba830c888348a422043bd832a3f6a14ed41719e5006e70683bd1c0e402c14e801b1b62505c0ac8c38803710dc200852302b2053c3f780671e0a3f3c7bf8f691b123b1c74484830432006a14ec3bd1c0e175c2898511053a0ef470384370aaa064c0ca818d021623aa2aac29d072a06ac7ed429d877a381c14e85d7083610dc2c6840104dd0a761de8e070bae0ef467992911c0e106c2c68511254a144c278837d03920a7447385e719e616bc7e78f691b5a0c94333855512b5175e7e78dad115d0ef67038e0d0e29042e35d86cf0bae0ef408547158cc6389c70284ab0836163606b8ec71e0a391c7bf8d8927a21c542c64e27880a387607884b29c2706b426a81b29c23239c14c4bd99c922f647c04e079fb6062c7034e0d8a923f6a705c549025a135ca9385228217042c277488196de22049db4e0783460e52391c159282e3342154c0d101761c8c15445819b12391c6f58e890b021d72616c0d728f630b47824e0581ce55fa701c54908d5236e35082e311b537c636d922486631b6c1984d63980206ec0a18e2286630cc448586a08e3b36a438e8d629b831024363851e97b30b6c7904bc99efe3a2417d8fae977f1a3c3468bec976f3f447ef8f6a95f33a2c7c082fb1f610c961928dea9533033c06d8dc09147228c54c835f16112a664518a54948337c45ec4a3f98a628fc2de85b121c62f24524884b15b128fe52085b9153228fc56c884b176d29068718bbf15f2212c520466da0fe42043364dffa03a06c23b0c761038137ee2fb85ff053137e60a181371cd537ce937820705960bba6f8cdf11f1a05cc75e4df19be205cc7cd86691ea137c675386691d89379e7158e2305ae384a338c63b257a19c26edc9cb12b627244be884b12d532f665e8cbb0e9d367e19c953d0241363e6c78d3902ea367a6eac02703b620026e6cf051b1205c47634dc9a6564aa26e2c099020205b26dfc313072d369e1b883949a9b2bc41a18a94810310142b6929480ff369c03f91710a3202041b88541039a520c0a795208b83170477446fb86e21bea681cd0319511ece8a187b31a9a3802607cd5302f637da06bc0d7181d36ee80d957e9aa305fc0be8d50985b30b47444db7827a04dc6fb4db5827a050c7124db18cc612ac66f4dad9d8e391c0ba8d889873198c2558c389b4f01fca954b01845a170a03fcb01275601fa6cbc92705e934160d1839296032c046824d039a1605ec67a4b018a8a2c0260fc06b19ae307c1f18d02989f056c28d4b01989e198c80d8b012afd357e06780d51a79352e40e86ce989f357c62786cb00fe068c0c584bb9a960e421d2c3a50975357e35b807f03461bdc8058d5f0a6a365a6b8c17b1ae136960b582cf0061365e35b807f0346062c2a686f7252230e2627c07f1b2e068c35b86f71b4a357c80590d70a663344a1a82590802313a6afd00b1abd369603f8da520361d2a6d2c54d1b2e402c2978c389b073bec6c1817b1c7d30e67828d891f9e30e47234d97831601fa6c9cedd1b1b396c17e8ed080ff151403f8663203655fc5808518801b003478f4d779c9e0bfc74f4d6182de05f475b4bed8c6a0944309407f8a321adc80d90d700fe40946b08c3d20160dc437b8bed0f2210046bb4bed86e2402c28c86b70dee14cc6c68bed286933462998cf2997f32a44398cbf02de33426c6c5190d6e06b40a78d009aef14cca1a4d618a321adc03f900b06e21bdc6afc533252132b61ab8cac81af036c06b4d5d82ea05dc6bd4d558c6a09aa6a6c17b1ab5352e12c83949a9304dc0a18e6c9a8f3a3473286691d0930263348fb28fcb1f94604466f8cde49bc1344d4585fe0bf47ba4d439cf2398c17c8e6c99bf14bc6794c4f87260e440758924864b1c746c4407f8a8a198c80d8ce30a32337c2788b010a621b9c03f8371115e43dc91e8ebd1f1a3e9c1908325189d01fe298901b00fe337c65293af016600941b88391035a056c098407f99be198c2b185192036402c6718b0106e214bc91e8faf1f3a3b1c7e7832100fd35067ce8ec702f2362269bc6cb19e534d617781209a4f3c14692cf9d02e63b1a03dc0eb00f534760b9816f1c59345601282af0191342e6b88d8d0cd2360a290c07700e6148267accf51c41337e66f8d058a8a146267ace4b0cd238fa66fccdf0d6e341467a4d09870a30da682c1550ab6327c680d1af0a3530b609b8d89185a37aa67fc219219d33d666f86b70db233aa679cfcf1ed219a47ee4ceb9a521d3a671c4050969337e66f8545160214c433184ab199a22bc7e74cdf8a8a2af420486b7070e1b3a66ec0e500f5334671086691c95333e77d8e3f02de3afa665cccb1db11fbe3f78f04999b391c782816f1d8d32fe4398ca902de38fa302c5d10119179e30285e7197e3d5a665ce2102de3aaa654d0371db1267631c863d133932966528ca91af205c47594ca982e632a250cd03314320bca662c0471cf910e62fc8609087111062fc86090881)) (q (ReplayFast.packedGroup 6 0x4b1a616ce591dea131477e4c218c7642aa1e4cdf907923962252c4a5093e02322c1c2170b05302611d8030916b033c45a4beda872068c8ed48bb96de1a9c9db88bb15a92b5e56b8af097cb18a48534bb5935a279a4f1d0f50d4e2e0a276c60b0d3a242c27645fb93c62f3221dc5fb0876512a4f1c9e313012dde7648d8b02ea39225a5d061294640ca595d2830d0d1d866b48e1702f63b3a156c2ad01b61d82593ce331d7205d46be4b0fa1ea27a243bc2c106da14a41b6887695af43d45d948b7916e2642521c6c12ab128965d790f515dd284e6ca82771c31239632688e4935b1a9c4da494997522d7c51d48ef86d206c2472c7ed2a89237e30085f926061a0245dd11314452226327941e90ef08e4a7686531c21213e1f283eb1f691fb620484050d111e065819113149d1bbe1b284b0800f0f8c2238006801b402c00685331a510ade026805308d5032e7e392b71e8900361a6848f001a0b04065400da016032c2898511001a0adc47288ca856f032c2898511001a1bbc2a486ad127e0adc5e78a9909622d52377c0cb06f60e2428985110cef5094465461f8d5e2a02294c653017e489a1f7cacf07773f1450f43b995e23f1451d42ab809e06ba065c48f069a032a0f8c2790555032e1ab88770a521aec5f286d70e9e0d0406581f10a221aec3778629227e402c29c8513077653b41dc895887771e0416191130d562892161c6ab15ad07c628886bb0dde402c29c851316362b7c4d988ef16ee0ee44a4861f0f020b0c5158b3706c608d492e40cb90ee144435d8be50dde51c48058629227e14e436b874f001a19dc34495650d061944a8f89030776020c06580e704d241840f88c21005e0f646238f691f7e391c7ee8deb1e0a3d1410d83ef027a4c32377c6d71a46473c61d94428cef2f94314913f10ee14a428983410f021ab42e99471201614e435d86d70e9e19dc37747818c5244fc3298239230630244a446ef93922c9c54a8e37174519de80591730ba651c429c86bb0dae1d3ca9b86772842194437787ed0f02284c5218477109d1fb65878a7b1c6e2d2a3c0c23506c61e0459587ed17691bbe35889d28cef14e42e994710d761b5c3a788890cee284c4fc8e37148519de28986770ba654dc31486d706c6237c16189490dde22ea46fc5390d761d3c28889030776512c3f7488992ea1acc4e9487797ca14a444483570a261aec2888341185a237c34484a50d9e1e44357887692b325e44d68de912b1237e2e98bed0d56237a616d00b15be23bc5f694ed222628aa444c6ad17ca1aec80585130a220d5c4448bed0d1212943c886ce91131ad4444452986ae14a2604c6290ca60ac43f543b98c52144434495650d061944a8f89030776020c3f782690b6e0ee469192a303e12fde3578a688a5314a435686af15112fb631485d31292129405894210876181c9c582688a530d5c80584f12aee14a25f2c357001a2f9435686af150514a6299852897cb402c0068aad0d6a2e0254ccb0306c6293a48bcff1122d1dd63ba8e2491b7236c783400d86b6003239ac04d19b916a66f58e891d8e1cd478245918b5216424f9c2fb1c490036006838506f6555426a88f38a662f223ecc7d92285236e724817b1b15203e8bb827504f236f2306c3e50e2917ee2fd860d08790036006835b0a651f664f98ec88f1b08645f2477582f635d2392cd711c411c8e77887251ded1c563ae800b0e6d001e02b9107000e1bfc38f878d01721d8c6ef46679c7605ec6c045d780223d72281c1370375135e805853288b303f49944441a3d637ca21bc68f1a9510be0b48da48147028c0b644178c3254321e9c0e91b9107ae1ab81ea879f0ffc2174359882e0f3a169c6b911e501e62028078853b4624407428f8a920b4a0efc6430fb1060e36083d282171cc43ae408198123ea200dc17117d500360068c9f001a056c040800d0036013428887912016039c3658cd0803700341c3801b001a056c14e801b1a6e003200dc00d02b6198c202810b01da44345fb8427252a22cc1e785490036026493d825f04a2077c1bc81b5284a041c018410b801a056c20285230d92006c0858183009e066c267833128f63ebc6958d2911b5060e1bc81b482170674616401b86f2384a006c00d02aa006c040d4170a461014679401b8bae00361ad800d00361c8c00d800d1c0e130c6668f051c8e3b1c67983591b6a03eca0b81bb029e1d0ca788e888037020400d8663080a2fdc213877525290206006835b0036381c33180810e461102040c405252a148c0ac8436801b0d6c00d86630a22144c35d800d01d20df40c18195031a140c60893af0216098c128808119a24aeca1a88e705324a7a040c08108b2114c34b84ee8307003400d837d06b603a42898511030633444738f7f1f5e0be47a24183801a006c1be8e070a261444331910d010211142a492f1036e454c26b82090306199c7238f7f1ed237ac7e3828f1f7d003600d8e0715321c542888513182233347828cf31c8e3dfc1ac8db5045600340dd47159c0e2a6466687e51e0a358c3a1871b00ae3f3c7238f7f1ed236d438a8035043211ec8674a998a22006c3318bf7084e4a54220877588be34ac6948bec8883006c70384408e2b3b1c9298dea8883097c2208f048ccf012c0228de0851f04fc068828e88832a646668d631c8e00347bf44378a92) (ReplayFast.packedGroup 6 0x376c65f8ccd12421f6212dc0c5033e096c42d85a9072e056c18b901b0a3624f4a9345a9a01603141b6836902be0d741a0845f86522b4c1dcc61905950ca61dc8bb285971b7c4018fe50eee0ca4579907f15dd096e6dd900b176e2b4a125c873195205c468540c5818a1b2c5f2900b0496216c0a784bb02aa0e4412d949d069a0d5c6ed885f1afd096e42d8cd08497031442d8be508121b1c39a80c798ae06ca062cbe5058233745f2885b284a402c062840501e64a6c3c88411018e053c0aa81b5293a117c125825b09da411a12dc85f198a16a417b86991955092e684824b0d1a1b3a063c0c5080a2f9442d8676818b33745f2885b284a402c12d815b0d920c4c5fe83850e6a031c06282cb08470ce4122922f11722fa401842cb90be331212dc25b2026315457c425b99ba2f9442d94252016096c0a781550362527442f8929198a16a417b92010d320434165825504ae092448a84230ce124a642f900b04b20d5c6bf8dda84b733745f2885b04b606c40d99263018e337c1c8425b99ba2f9442d942520163154aae81b5293a217c28d92670802096c66285a919721a7c4944cc5969a3e1212dc25906ae096c6ed94791989337e805825906ae337c6ed4cdd97ca216c66e81b10366053c09880e51a29337e29987ee99bb2f9442d8c5519a30abca914be590b62f9465bc6cb07292f9642d8be502b60c5c5fe8015196d33169d7853922dd2ff60d98bfd036932de5f286890626402c5db8c43975a1abc5494be590b60e52460c9cb12b63f144be485b8a322304365815903920e041c58317127a263c62187ed0dae1a24a719565196e1e543c8801517ca216a4c7c98f2435310e460838b20161b2c55e8405198921e666a8c4305fa21e2460c8c1070633443f68abc99a32ca48058abd081233166688ad2993309e413e8f2498f33aa46b781751c3d31c62048abc985b2bc48648af294732ebc4e38aef20da28e2606c2f10d261b3a5f4c69f22c123064608ba7a016555242dc051052e216a5c5c2c1071d2d0e1b08ff29653101455e498f89e201fc2a6952d21ee263a569cbad0d5a2db2520c16315e502060408f5a9183135c520485b921e23dc48988c111c2216a520c1911791263e5c58b43174e254e1e28bb0917f55cca68473f9abe03346d54623858253121fec3fd271a239a2c0c06b07522fa227ec58109fa550a2c0d5071709126e56e84f915a512564a98e9688c322fc78340938126025469e43c7812a440a130c26520a218a483081d72986508a0b2ca8709e62a3a005cd2900163f6a055c9c90d5a26a2005d00b0015023e0b18eb28017023c00590130156153c0d394fd10be2ca2055c08f001602ac0d4816505aa153ca7e926310be349c6ec8eeb1d7238cc067953e82cb40745a68d271c563acc7c98ee31ba23e0c4e5897d02820d8c1e340ab811e002c2a7844501563acc7c98ee31ba2051406781c12242494a055c54f011e06b41b6835d00162d340558ca501760d1c5718af314061a8c4548b6f02e6126c1898c791cb230b476d8aef0e7e118c23082fd18e23b3c5558a40817727145d940ab888a272c4be80bb12b649045b788a91026126c18981652126270c1e490bd23ca467c4c780ab221a0b3416580af076902ee35189c8811f06840ce800b02be068c2e5808f0db60dcc5f6833902d6153c01888b904c202ec1c982bb03fe125479882ff1ce112562c08365092a272a2c0c95b069227c205dc4451f563bac73b8dd9019e05140e087430e8e1c6c3db93b50176188c6be8fa308c60f4463882070bcd09865d98a3b01730d94454408f8016068c2e5885f1f563bac73b8dd91f06033c0a28b4d03821d0c3a3871b0f6e188c7d1854f034633dc222846108c64ed405c92a30b6e35f404780310b0209841364b4d9932353464c83470692297a594c45d035611947d38eb91f5639dc7d184c5169927162f88af09387270c4e4449b8ca2126ca10471d868e444a33fcaed1f8a28d2338c9cb181a256c5af89c48b533ffc440458f975a2ea44a485b1174512561a48a9689171944a10445189e626f2192c3251361002e96e800a864b13e44d3400b9fb6452419281a9072205342a785a908a2116c93180f30e42002c693822d007e12541ff8131067200940168d2b091611d415194d91b2e163c6628b291f3a19c433f42e385c60bc22dac0cf05b254fa2d4c32503520e4a192cfdb00160c940d6854f08ba4522192d1490a9e1cfc0d58445001616a47eb8e89098a3f1a005c00b033a3f6a005cfdb22920c942c0854f0342068c39f800a81571c7466e81bb0e8a445c2da80ab1a71002e222839125ea0e4ca5f83e1197a002a2c0c1a3020202640b691db26410c967ed854f034211142c0841b19be305c1924cdf8a9e16040d1914908b60e4c1268d2b250516068a48cdf0a9e11140d0873f1fae3a247e384c50b01337e61d91488e2b131438a40ad81aa02b266ec0d5019e34e2005cf051fae37ac7448fc7028a033c0dd84c500161d22669c36320d533164d786ad13c122de45788b6997b3e74782817f1b11311e782817d1c8d31061a18ace93034dec5348347156925c68f6897113c20d144c04c3b81da1d2a587c2c11b7d19fe9bd8976874f0ffc1fc83a68937126c24a87910daa19fc1cb486b90d62f424c2c985161e27924afc95f29c2282a61cd37d0132))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c54386b1153d1ace5a18bc10d662ad2338c1cd0cd6027433842c38d5a0b0a363cafb0d66299a338c67121a21f1440c86ab0d5e400455046718cfe19c45ab8b43159519fe1a4834714b519c696188031fca19c48588ad08ce32d0c35589388cd70d5c5dd409d8d72470c2e383f70b1646ec8c38229013902fe2a686fa802f402c00b405d86e21f4200bc01716de1a9ca824017817e017400b92068c3f1f2433540bf817e1b1a02ed00b00b902ae32b943280bb017405545c586da172a1c6c6930da1017602e91d5071a01742e28b7f152d17161c686af1765002e314823d20260b041a6800b04d507661b491db10c20b041a6922f07260e3c34981c5260a07648c0831a8b531924847438d80ba475402e838d06d21b6c00b823d0c5248bc80982c1069a1a740af826b00160c9c2d48653230617122d4d4812155002e29a9349278e002a1c6d00b071a2b4a2c7d0ad20250e3602e838d20250ee630d872c80bb402c02e4333878a077a194c2b920ea436c0f985af1bf644a2165c81110410176194805d10762eca02ec05d0771030e32982b3276502ee0f9907480bb0b2c02e833301760db406140bb868e0db405d42cb8b1e02fc165805d002e0ccc15c865306261b541ca85d90bb652c40e2818d032a061c475458f817e005c908833386662dba165c34700ba02ec45d80c38e3a1aac0618a348177444c35789f080bb005c02e82cb17662bcc1a380bb17560db45d986af0d562a5c5d28a3d22764f6c3be40bb97661aac5d280bb05310b2e165832995e21ab456a42cb80ba0d7416589c4860328945b742cb868e01741b6867080bb01745b78ad700ba0a663518b6e80bb017414c8af317662ebc30c83471482153c16594fd10bd0a66180829915de2b8c5788ad92162205c3ed86af14be0ca4576936d2402280c2c3c5af16bd0ca69fa9541140653f4564429986020a645d68aff068e1904864430d8e020d1c9614301802e0c0457880bb28ed0c0600b8299175a1aac05d8ba0853320ec31d80630dd502ee35c91d080c70d1c383405d817601745a6806315e60d1c5d9406380c62e345d68af11752439440b87db053253f49b68b452a822e8a14cc58f288e2522031c34715de2b8c56c829929fa4db4564806315d90a661a38ad914062d7ca23867e80bb02ec14c8b8d17662eb45788ba90c760d8486291130be628ec15794fd168a01747ac429986020a64a7e8777175d0a6618082990d5e1aac549936d17410a6614c863b185a0d84186430190be0c04186c3571f090c0642f8329298241fc40986af1fde297c89d89f0817f1ab430f40bb817602fc1898c4306262d3432c830d17662bc431d8361218a5214119876b06010c3618994c106262d3418982998d5e297c5bc81fb90064b0a05fc0bb0cb21ae460580170b520abc11c9227061a0a6405f86d3038a07ec2c345a9802e1e8c2d48bad0d562e822d4c5a917662bc441dc361138916a600b87a3107618643558aed16f21092194cb4d147102ee05d8313169a28e42d48bb315e2444c51d40bb90be005c3d18329017619fe1a394768b53217c2d44329802e1e8c194885f017619c45204329865219fc41dc6ab174919fe355867e8f471ae496b477797661cec5a3477191ca1a1a199d0f50d462bc200bc0170a3105a60c087a2802f005c1b8898e802f402c055900b002e2dcc3568bb2802f402c00b83330a9e14cc328816910b618a480d86d722ae146c0aa87ef1a4e096442c956f29ee31da00dcc77003631623a5d34f18d51c967178ee902de3ada199c33302d2216c805853306d254f436fd24919990cce80580170a9e05a419946c98a663332199c53310b653f4693834106ae28e41998b4d0dd6204c38092c30d8f2dc435a8a948cef1a4c9574671a1920cce31d923a82d3005c0b4883b0ce219dc4be86db1216153c4d486ad13921b8ca478333064e14c233bc67102d2272c41d80170346057c42d8fc512b6406c15c86c68ce305a44e3838d139505a600b81a310b6153c0b486510ce105a60b48b730d5a402c5d941698cee005c86b890b02d2135c2a793ab2036068c0af885b069a091460b88b90e96411c31b90aa8cef135c00b854f2756068c42d815f201653f43648341169a305c18986768d93308451c46c7872a1fb43c8467786822d34a35830c8ce30b0465b862288bf17a436f438d82be3082186c341169a0c4c1c64017aa56005a156c8e31d91096e3928ed8818b311c7ce4017802e0b0442d80170fda435c80d87910a3604cc331900b0a663d9c7be82ad1e01005e062836906da0d74805885b002e0dfc1bd830d04b602ac3388155023e0b3429982ef04aa329212dcb4d04b50c361bd837f06ba402c361815f033e066c460845f27560bdc12a830d11a235940be8d4e861b0b54186445f969a117a338d46b001d0c367748f711bae352406781c10e8e1dc4186820f042a3ccc9378f168b534b0c4018fe520fe0ee63568b72802f216c00b86cb072e03141b4836d06ba0d04805835704b728e46ed80bb0c320ee436f8a4110063f9483f4017818a0da41b6835d10b6096c00b85a91b7e49222d4d00b0b5214cc69386708b532d346ed800f1a4e14e4569845f086231740b78d1d1c3619a47144017908a406c12d80c506d20db4805885b068214cc51c8cf3080a005c2d44671a402270a2d4c3571472) (ReplayFast.packedGroup 6 0xd3417282d306e60ce43308b90865b0da40e6847b21a21f0c3ed86af13f60cb43518ab2865b223c169832c88f71abc53e40b98002005c8388369039a1134809815f0a4e1f1440c90b10172286a172c369039a0d34809922f07220e4c0b582e5057e02cc29b8c16889b0d34a5043f383ea3cd2196c887155105a61b4834d2026477c1c9839102d60b9415f80b302d102ee32180ba80cb0afcab5403da8f64bdc6e64001a016005c00090c7000253f4032803d002e00045858a0b07e61234196848b16050cb6574844d15b22b7c1968b070b722d7a196c48d039a150c44a85750a2a0cb2226c48d15be19242a1865722f60f0c1b2847f160e42948da43f39616282c2d48ac2865b22ac35a844d14cd00f60008017218e00f20b8cee91af605c475b430397361a9c5b3403d800253f401e4169a9ce05a42e042b79b123e740c08e46807b00f4032828110d6058c45482368183314c5dc403d802e0004032854308f600f424c848d0a6e0a041f980c1046a07d415b889d1e890ade2b68517056e0c0c08f802b004a081c7518ecf02e202cc6b443039a4e1fbc1a093af20520c0a15bd2a31876499c103876085030d8486f403d802e000403281cd08f600f41f940c18be22f2a01ec2350a8615cc29b85750a2a225415b8281007a1e44465839706820cb201ec0c1283a00f40d7428186be150c2ba8515056e057c2db87d32a661df48bd8891283a1d6431b80b5033e1e44542828088f7195c35c945f0a86073423f8499091a124c3c885370ae211ec48f447f8a86073432b86b928be15cc2ba85370a2a21d43c888bd08f7174436743f38ef2295a119c36302c622a2032c0170002431c00082330ca2019400b4233846600041f98640889b0d5c4658dbe87e753f41f986ad14590fce11a835f00750eee0a692ae846708cc90a832b8d5a2b6a119c0170002073431d85430466071a150d08f158108ce39d90aa80fb1ab43518adc80831ab440a8a8280770d1c0b1807d0655000600b80012956000400b8041007502ee1e290d12ace20cc3e180b504661f6c05d82a08083533415c94db06da0d5c3298629047253e491393af0faa09a201dc03b00822c2c50586ef159d010601d804114ae0fcc5ae4041802e0104a3087c510320d848594041943e0eec836403b8076010439695490d46422c56640418082058c1a390270d46524c52a4041a0e20d1c351906d143900ee00b8001089a00ec45686ab00822bf201dc44d007612c41b2847b0d56281223dc851008109fe32685c90c4500eeaa489ff06ca1bb440b88130eb21f6c84990bd0a4a2adc2f984a100762b640fa90e1217609fa226d215068e058c81386ab227621b40208a4487df43d45584237a1ea294a05bc08d058a173204eca2121ea2872000c017013a151400080b715d22b3c581863d081e08dc505837723ce46f435b8ad9160e0f14a7987d70fba424c87887b10a561134264815f016a049c0db42378a8a473442640b7816e2d54a3087c721d6531ca8c8a4e816f54642a2887d239a02dc5cd8a33046e2e5205bc0b707de0fce0b1946121f21f4a1f7cb5916a208de0b194b4816f287c43280b71495000600b809d000208dc43e86a315cd08de43e8545239a54641a381cd0d4628c411b8b928003005c04e8545000221f4a8c91cd15b20fbca8c8545239a234c1b891cd15b20fcc1e286190d462824419956704f63ec21f9c6a315990fbe5658805140d000600b809d10fa3fa431b86550cba00048fb423790ae1dec15183051b4d0006351861900021ab459a80b7149207ee11a8832813b02741f781fa813b02741f783f317962d744a88b0b179e02de1e28643081e51843e187c10f421f6c3d6844d089211fc86d84c70992199423d85bb2816518c2fa871f046e02da1f9c3ef013a162c8fb8b57178a0f14321894112861b0c20790d12ace2ec43e187c10f421f6c3d6844921b641d426486ab07e6034c108813b0e15162e2c586418d5a2b822c5c34702c64b0c03e8803216a4c621f7c64107de2d54323858b16050fbe00b809d0c822d4c1f7908b159d0fbe5a983ee87770d040b194d307750fbe375881321261b1ca30834102c6534c1f746c78dd6204c84981630a5617cc8624641813a485456c86410df61baa0fdcaeb173e0d1c5cc81fb1682103c0b191f48b170d8437688132126518204ec09d002d0fdeaa58b58858707bc1fb409d813a0d741b686c705862d745858a57065f08d43bf832e85871b1c3bb8b050f461cb4189858b05851e8e53483490c324b445684777813a0d74910476b8d5e2aca363c09d06ba1b1c2f884b1159d1cee0b98f068d8f0d741b686c72a921bb437dc81321261ab48688ac68d8f1ab41a395010d670d1c83f911310261c044ae409d813a1acc36386fb16162f445ae816328c21f1c87587d314ae4db43528bc08df71de48388ace8d8f1bec363872d8d462c22363c6fb0d461b1a37dd2150d4610968388acc88270d845bc841308491ace04e86b30df61c1e55a86a917a11bee3bc8b070d4e2b7a359c09d0d661bec5348ad1160a0d2439d46fb813a1acc36386fb0d522aba37dc3470c324b443538b388d8f0d1c5e6873b16b51ace35986c68da72ac440a8a528d8f1a8c3578a648d67217435789308ce3232c1ca466b868e297204ec6710cd6162c189809c8cd7073433586c70d66)) (q (ReplayFast.packedGroup 6 0x41e42f587e881730f145bd400ba01607b40058a8f0d5a29fa005c1ed0226002c05c823314f60a8455383c502ca2ec2150c3710caa1af49fb8b1115622ab414fc47d17a508ce0f68113001602e4119832b21a21f0c3e087a10fb61e2c3d6834f06aa0dcc14f84f90aa20a8214fcaa5053e221c4fb4373979a1a2c5514355881e18f423e8bd308920f14552434fa05654b41a789f5110e2a8a1a7c6b700fe472420b432b86e2195435e957b27ee2c448fb90d10f8a202c3e1857b0c3211f496183b9257e2f4c1a08a6f14ca091419c8b9085533e3c2a98ee48467002c05c81ed022615441198a772a5a0aa453c423381720cac2a8807f046640ac4f68a75113a07d42998f4486570dc432a93f7046507b60f686af0d6a2d9a0f6c11300160cac35781ec8653154429a84ab229107b61b880b903da0d3c86887c30f821e843ed87ad06521af4588837321a242d43e587c721d61f0c3c587a1081e18f423e94fb08922c1c1e1834328e643b42d785ed2a190d3e0f68371017240aca96840f21a21f0c3e387a121d61ad41a78b0323da293c11a90ec869f4fdc31b834e83db0dc405c81ed21a21f0c3e087a10fb61eb435a83550653103421186a9178e0ca44438a5288472f0c3458bcc881b103c31e847d17a611241e28bc686ab1af4588835506e71aa45e6435588fa2f4c5c241ed86e202e40f686b720564fdc31b840f21a21f0c3d086b5069e44bc4028a4e869f43dc23e8449078a2df2195c00b0d5e1ad459b411382260cac0058a7b20e22ad2195c11300160cac838811308450cae3568a7284671a8c53c4113801608cc08986af173e2e6caa78b3f173e191c809815f081e42320b4c2b906da0e540e288768227002c0898168846705a4119800b0d5e0caa165c5d905950cae838847f159d0a7e1b683288467002c1b4816902261abc48481d9167e2e5c1a6924702be4b848584113a0e202e42a8854f0d5e15440898b3683b30da411e834d089a0b040ec9531071e07143f6831722a5044e29984f3022639149248fd482d31abc1b9400b817e002a020c5ef069d002e0b4952906aa05a4328804129fa002c44f823309da4272005d4fd05ca154400582338656103414f86a3046627e2206ca6502c610ba005d013069a30e4005429f8d46299a11bc2371415002e32886db047a4274005834d2a620a7cab74169a01605a21e8cb630d6a2a320b4c355008205a4a7e83d1179a25c4351878087a318ec858881321260cac1e886a310ba299a1e8d4a914c90cae35786a907a105a61aa832b02d10d56020924e855313e4150c5192a2905a602082e5055205a4a7e82a106aa117c5464355890a10341aa8a6c881b18ec40a8a11081a1baa242cabb06ab103485842a185420d5423f823313e911fe1a18b4286ab2afc2d48a068543154431d90b110321c0c150835529f62174659435590ba2992150c63b0d52217415041698aa205a431983550a621b920b4c5510a6a0d348098169038a4f1c08e82b688bf2b9440a8a2e885f299455889f7068e3fda1e8c6d3160d0aa602082e505520f44a7e842f173a1aa4548442f885e2acc55785e114e110be21786a9165910be217834306b6154422f84f90a3214c47c9445f8686130452a442f960a2b142f08b0887a3010438386a30ed50aa68ea82e50aa214d41a683d11f39010615494a7008109ce7a68f1105b6387a020c27305520b94a7e900b00820caea7e86350db608f4809904502be10ba020c0410656257c1a4834713d50cae19589f90d6a28aa195c1c713ea1ad451440418c921bac40988191fde1c0c22f80410656299c0b2855702e6334a195c6ad0cd5010622f80412226299a020c1c700820caa22fc8150d6a1abc56f42a9a0160aa21a7c45f21910aa6172834f0aa214d432884450c5253f4a1082c10c46455c89f85db040a3f6c7b48f450ed208346f58277055110867a38f8105fa3a2a1a7d00b069d103640b8813081a20621a7c34f05ca09cca7e847f12e21214357842102c6298a242ca991fe62c0a23fd0b11026424c23f81c70d5e0d1c85e8a5888ff42c440990930c76217485e8ac2869f09cca7e8369202648bc0af82cf069e10be38c90aa8843154421791ed068e42c452c8cb3102e206435587990f161c0c53092cd0ab218bc2d7817f08424012217c1c714c63fdc4fa43b78baa0eda139d00b085e0b94a7e84850ca218a4a5382c122b2188c2ed80a50dae55bc31482c127662604337848b0aa214d423f8f691e8a09cc13a803b0ec9121621794fd1302122c24992c3100612140b18bf689272c14528913b02c6409a245cb0b02c62c2c86f91ee890b42d4293447f94ae1d0450a447b9ce23dbc17e8f30885f402c1e8834d05ca15442998f9c87a30f4455a84238d5a2a221e8c34906e71ad45c4434f8d26195ca2f92fd07a210ba196c34f00010b9603291d5000101960008b7f0172000400b83690a860734a12832d00ca0b92196c3690a860734a12834d07220e4c24282bf0a2a2492172c2e50ae901961b49013069a05ac03283910726108c49242e5891a05a2169c567007902e600b8001017215143ad40b980020b940008b7f0172000400b832d06e6255405282d30e0d0dce0e6836908990cb605c800129aa163a05cc0b900020b9600b81cd241d02e60008b7f0002005c05c832d0d5e2a42169c369039a) (ReplayFast.packedGroup 6 0xe5405b800b098603f41948551010a066c0cf81cf2642305400380d7000a139c12d80f503821d0c398800300ae303c3ae8e251c860bf410c80331c320ff472540f58016130c05b83290aa20e54042819b033e03f40e79321000e0014273825b01ae30543aa8c191dfe364c76e83fd043200cc7844005800a001c1698328800b0ca407e8575072a02140cf800701ea002c96c8005127a082406b819b016e4c8460a81cf0aa2130c12d8373037e079c68181c1181e0ff43a1810b1425001607e8329001615d42858395010a067c00380f525b2035c0cd80b7264230540e785510986096c6f6812f1b060dcc0e086671a061d241f288e70f1a0012003c395010a066c00580b701fa0ca4990855106d20e5c1b6848f09860944131800727fe30ec2468427093a16dca2780f7097205bc27783d9182a3da413080db03821d0c39881291d1109866c98c8120a905be3608260800f0e541b48397010a066c07e8329264230540cf85510aea15cc3f2816f03821d0c398800700164b6412f84c300ae119c14d8536890f33d43ae8d4685371544261843501620a6ca27893d01ee082409489111cf60fac742400786520e54042819f0aa21f940cd800b01fa4c8460a8369072e097c0b781c10e861cc42b985750a164b6429b84c3086a02c414d8e4910aa1d74104800688cf38843ae8e6482df03f4194800b072a02140cd80b72642073c0cf84c302de06fe6c9837307fa32a20b7c7e5025f3bec7078ef71b56396c6f6860c810b0ca400581cf065203f41ca83970016021480e81a5025a04bc027855109861ecc6668ccb04be025c2ba8ccf09ba142c29b8057086a02c414d808d041205bc6da891107ca0fac7dc416f9d2e1c8c6d54097886214da042c00b01fa0ca41cb80b7037e492460a84870a6e02140d7804d0f660944a65809708ce04442148c2b18c205bc6404487835e1fbc2b994cb091a4eba042c50f0a1606bc2a887b3199a332c12f826329964ebc60885670536111490e841b086a082497d8ccf0bba037c3ab8cbf090e1e9c04241bf80160e541b680fd065206bc27385710aea14dc21881bf0d82126609587b2881b1b040df437386e61032194d55501fb0e5407e81a3001614fc36440fd801614fc1cb80fd0d7609a600686d081fb002c1ca81a30a7e0da41cb836d016e123c24c924901fa14cc6e640fd81fa021c09242618cc22efa07ec549065202c4128853f04c206a407e903b0a664522130c6970d221a6ca2a40fd86521c5c2758661040a1a3434784290b7502de05b80fd04d2061413044c180a607240e288b105c20fe4344409d813a27fa201c80f1eb63c9c13e8dc68793149c7be426981fa2be407e80b703160986160839482d31aec9f784ea800f3a0473d8d9b000e3a1207ec2c106da02dc1b4816901f9073e286917482d318a495182ac81fb02dc0cd81a3084102de160900b01fa02dc0ca81cf1fb502de05b838f001603f40e2848f04c205a41e490fd0806404c12f8268879303f40e280b704c205a40e78663098105a631483c922521fac2038168898313046b94557811612b2201c0fd016e06440e78bc88793048401582ad879207fa130c0b7039e0ab413081b7203a248a156c00b016e0e3c2478261036e4074809825f052e09a2130c0fd039e06442dd40b781fa0df405b8261039e100c07e40b786da03f41be81cf016e53d49378402816f0ab41b680fd06fa073c0e481c50c4e127c201805124de02dc6ea82068807063c2dd42ad86da03f41be818f039e072434483ef0b7509a67d88bd90df9073e07e81cd0a6503f60e780fd1fb5073e0e7924901fa0ab20e7c39706b603f41ca800b04d2013c20184d7039e14da201c0fd2aa60e5400580fd06d209a480e87b30016123c8188461093109a6314836d035e139c2998575228215840df929f004e08fc360912d0c9a4bfc13440fd8b521b7c2d4839506da173ca4780fd1f9a227207ec39506da173c93785a9035606a400585490a7e0da4331848f09861264314914901fa100c2ab866f0793173410340fd97ce0f242c580fd00ae3f5c7df8f6907da2d8207eced71832396477e8eef1b523a4c07e820107da03448cc45cf8b520e540d485bb9d123d1417e8f7e8b530e5c1ad800b0a7e14ca150c0eb0541163e54d82fb05f2397a2c5c039006e3c6a150c2a1286d155e0ed946c8aa71684acb45279d0e0bf47a145259c8a06046c341f19ede3d446e88d79043207c228ad1b928a2081a264c22300d108de11b8a56813703b404d44c78d7604aa260cb271ada363c10c83c7220602446ac44b1841a0f1a24ccb6f0d462b5a154c2a91f290fbe8dc926f1ba90d0e4c090a115b20d0c1a383ee808b011424c443b8b0237c421d449984f21d4a249d01d001d0d3e33f8c41069d122e80e9321035d117e7b78e2302ee3ab2198c12f2736133c198944e80671b14a344003806a00cc00181291a7d0ff61fe85a10fcd105e20b845e8107081c102802701060322237d3fd08dd01663db8058890b144c288808c88ff173c302445f98d23b82226cbe318d510be03a80730635108e0eb8dd4882f105c0b9817d1bf9105e74881771c1110368fb8aac87731a9c5154373979a1abc1aac6a7170104ae0928123249204aa1a7c67f14f50cae1fc84b285430934214423382a24e820f6c653284d05962a78f9e8227))) (q (q (ReplayFast.packedGroup 6 0xf8c28d814f264e0154099806b007210dc33182bd081a1c32198d3ab02f10986189924880f7000c03d868f239501ee214833f0d96006c03583a90c1217e403d843d086a098400685390662324a21ac33f08520554204801b0a3501ee19f815508121b2c00d868f0c021a742bc85f90af610d4180851b00f60034343843b85de10e61159582886b492419f4429867e1b2c300869d0af217e42bd80030ece0bccac182c70d0d10361e9815287fb0a048914373a91631da1a1c31324d50cfe3479205000505d6805801b0a65054e6428cb480231d3438980108037006c697413b98ea04ec617411d8092011c619401b82ea0dcc08e855b0686006a08ec68f0da20ff40a9833f240a04721fec68f06e605d403583a90d3617e40f881c117aa157421d81e286e70d3c1b983fd24924eaca1c43fd86e60cc419f437386e6156c694437386e60cfe305834f0d3a0cf434786d106f20cfa1b9c68f0da20d3c305869d081a0cdc1bf817506e6103404c93530d1e1b3434e83fd1ffe4c5a206c34d069d0ff6300860b0bf21a1cac5880087b31d2c9a78c4d02ee304a1e9c213041a320a1b9c68f0c0215e42bd86cd0aee1b4420387bb187650648d3417997c611345ed817918990d3e2a8853f00010d0e0e083318d1e4eaca1d86d082eb01ac1d4868f0abe158c2b291850da210e41188157066205d407483d3278e4ebc4588b1f18b2344c68d8c231a0e301c25e844702c62b1a0bac5630d1e1b442af856522be05d418993348663182c34e838707020cda0bacc5917d605d4611412b825649bc96285a6865301dc03884b485770aec12886e30a650c0600f8073023d0b4e07684312add0aee1288d270582094468242ab96de24342d9890e853709640e0427780ee01d42f1426985fe4652133c443251e11c212dcd4305f6096a131c1390286396a128c3570005043634c810d0141092e300959905824c5ca62424784ee3cb211dc36b224d07c66608bdb18d6060460941c19b4631da0dfc0f1207506ce24a8ec08333009c00e8025047e24aa0b8cf3b1a8a39e206bc725037e035c707416f87fe12b20b5c43109550576218890282570894a8440fd84a205c201ec1f11f0500ce0578411085211b411d80530061000e14d8003201600ca005c24702d600c2001d00b00160a6c00184c701fa143400680c50006002c07e850d0a65000e001803d025e49ac0958199199904ae001829b01fa04ac01e812f0ae649ac0ad8015044606cca5e412f82de03f40058003160204ac2b3803d24d6142c2a8815b0986057460893af046208a420d843506e632fc6548cf5033204f424387390e661cc43a887130e86070406d80dd186a175c786403d81fa04bc01e812f02df000c07e8b010256499493585670d12340c1b9412f800603f4005829b160210bc935812f055605bc0d9c379018904be07e800b00060a6c580812b0ace06cc217812f02df0e4c19881b4825f000c07e815b063608a4005829b160204ac2b392650a16537445981b302be15441b48379033616dc9fe846f23fa0f643f2800324d60a6c00584c31bda04bc1a78db702dd06ce00180fd05362c0493581b324ca0da41bc8689197e47b4392412b800603f40ad91f3063503f6001829b01fa04ac81f88da8257002c07e829b04961ecc80e94e90255092e07e800b0536092c35d8262849703f43d980fd04ce002c247829b000640748d081530362139c477802506360dfc1b682310ac2092c34484610601099e14d8003036606bc1bc849281fb09a414d80030016123c15d85750ae203b49ff843126a6404c9a4925b275e009c0d981af06f20dfc1b6812d117e1c84895800b053606bc09681b306ba000c18d808b04524c1413393fd095e18cc31787cd23fa0f0c07e872485770a6c5d342ab83660de469341c38422070a14dd00b053606840ce81a30316000c81f800b0a7e14cc0628385069a4a8c26494bc8537402c0058003053614fc1c38269016d0a6e805800b0a7e1b24134d26b0005098e24c800a84c31aec1348fec84b70bfc796425184a2535c74b425182e605fc6ad41e7926e0cda0e7c1cf03ce09647b841e78eea3b720e7cedd02fa3892095c53f025505be7748f551ce6312ca52415da75e536c42c929e82534ffc07a40978b1e2a6c73782fd1e5d00163fb88b10da9000e001800b000a04a40e6809702ba4c841ad816e82bb002c0ae87b3199a03ac296825929ce1c940dfcd6102ee3a5a0aed01d200e04aa04bc129039a0014001800b012e4c840b7837b04b25094a3d815d0a16143c465415da64205740e6837b284a15d4338849d0a6d05be0e68391018a0da407a80eb27fe0aec96c85750a16215207ac16f0b81025e09481cd000a000c04b837b1bfe03d204bc129039a0014001800b07220db409587b3199a025c96c85750576142c60882ab119504ae80e81250916492409592d9081a139a0b7cd511ace06047074129800a2e9a085cd5f0e7e359a07ec343147e47b207ac2590f65035e0b98e00800b402c005853f000600141c4818b266a02de2998006800b002c29f80030a663c140028391016e4c8425d947a816f09646e6400586f6068c6924003800a000c1ad838e8007001400181cd06fa2362042c25f16ed0016001800500670734aaa40079c8e3b1c0bb8f9c800b000c0cb8191039a23ca001c39706b6) (ReplayFast.packedGroup 6 0x1ac01c868f0c021a7434a85790bf215ec02a813b00920954075805b05de2ffc08e807b0d024c8c09f8709024a048c04480250166077c20d84c3232233240609297153a00441a48c8880f7002498180890249016e009801b1046002430085f900b61a0499b8c7f19de05cc62f405b8026006c024926b05aa15e42bf82550276015430581c1001215ec2ee880700f5012630585f9268e012200dc01300361a7497683d900b6095417a80a501ef002430085f90b3d02962bc80090af6092c2ee405b801201ac30085790bf215ec34385dd252e4cec68f8c27097a26ba00dc0130036331c07b855100b6095405286010bf21a0434e825505ea01540a081c100120abcaca875f025e04740f0811a814b1a7417a805502820704004860b0af215ec2bf85dd014a201c9b8807a80b7002403583a90c0215e42fc857b0d0e01242ee933b02224cb416a805b262a00242bc857b16e9016e004857b0af218042fc86870bba33b468f8c7d1a2e016c613411181320024305869d05ea5374400401b80260f6408880090c021a742fc801b04aa0bd40a3859f014b002498180890149051e34e82f500124dc44b386a712e5029611780090635006e057801a8027004c03cc5810a6d006e00486010af217e42bd86870bba054a009c01b0025012600486010af217e42bd86870bba50aa00dc0090c0215e42fc857b04b21a1c2ee933b179a327c99140138a6e096420d814103821544004806b075218042bc85f90af61a1c2ee933b179a4c8c14a8cfd028e004c024891b194232ba009c0090af615e430085f90d0e177499d801300d600e4037879309123462004c20b001201e400f92a900361a742bc82111ffe42645a74079814a002415e8159042203c4202808d041617e4347860b00f2314436740a5857a002434782c5014a214c36740a584160af4162801b0d1e180434e85f90af61b3c0ba8687071e16bc177958524924d749b8837112de255c5af80a4858b00241c586cb0c0217e4340801b00d60ea42bc933b139e0c4c9968c8a857b1a3c368821180120e2c105860b0bf21912105c68f0422082c367421184221024694800d001205642b4851a84234444004420b870e002209fc13f043a084464d413f99b2083c6574009827e082c004869d057a0bbc12a860b2a6230da15ec20b001230dc09f92592b31098603583a90af215ec6458916801300241308d29041615fc09f869d058a0bd412a857b11ea17e4004822d0d96056c00d806b07521a3c30482bd25e610f403c893d058d0af609f85f91fda0af429c42c78af63fc441f42c580121b2c2fc813f041649647f6801b00d60ea434e857906fe48bc6778c8b12d9082e09f8397062604fc99690e882eb1a3c30085790bf215ec34384390d9d054e99d8152827f04fc694415380d615e44d789cf0756264209fc009001a1a3c09f8155193e0af4680400d8a1a003209fc009027e402c2b38532827f0ba434786cf00120ba4204813f00d60ea430485f904b210f40a9900b00d60ea430485f904b210f429a4153986e002400d806b0af2145c10582c4827f0024174813f0c0215e42fc857b058e08ac3439582827f102430085f90d0e054c009881d02ea0ba464e8009003615ec2be85510a1a156ca998ca300d600e463d8cd5184a04fc60f42e9857a15ec2be8009001a54cc3658295003601ac1d4857919fa3fc464589cc857b002414dc55b1a5d0a5603583a90d1e1a6c34a857904520ba427140099a52402c00485328027004c63980df18cd0026004959283bf01ac01c8c950e121ee43a68c91194e502468f400980120c6423a801b0d1e15e42fc857b0d9a23e42d787bb0462469c8a084a1094e20fc8a58839106220bc1e2840b03bd082e41e8837075620ba004c68f00121b42099c53f24c500261a1800880f7325c1058cb08013154403d800882373394676887b183501ee8c286010af217e42bd829525da046c12a868700f6469a08dc11b0aa21a7417a8132852b1b0c2a88c7f00d64c4469041e180d600e43848cd70e9a304c632924b18c5054e0a98c850426321a09dd45b0275070603583eb07da34420a0d36926d5046e34786d1070a046a004c06b1a420fb400d86c300d6348468c8c2900122fc2099c01b0d8601ac01c83a90af2348498a8c7f192e30a41f6814112ce20d44d5801303c21c3a08dc68f0da21b3400d86010af217e42bd8687234e0f84474890102660b5417582e9052a01ac1d48d21262a34646618c290282037c1e9811a82671a3c368926b0d1e1b3430085f90d0e37bc368834100360de467e93f726720294276806b075215ec98a895880f723a41f0801b0d8601ac1d48d21262a34346148af51891006e03d81c10006006c189868f0c02182c09986cf10221eec0279183071e065c43c41c180f618040e0838b284230da0e0c5f90c021a1c00183130267006c19f868f0d3a15e42bd843b0d9d006e19f807b00360034594833f0036003403d868f026631c436741338c0201ec34785f9067e006c1c486870dea00342bd857d2a6615fc36588f526763fc457f407b867e04cc0e08331038204cc03d833f003633e49d58372838304cc19f815500f6101400d8175801a146a099c07b026607c41ec93ff19ce31dc0be8c2282670cfc00d807b080a00340ba8c4f0382097c14d8cbb00d615ec2be95331a0e)) (q (ReplayFast.packedGroup 6 0xeee23082e985d22dba150c25d05410ba635382428533013c8bf424384862b540a989a884870a64540900b16e2090c9b686ab16d1090e1218b7305d22db48058b7106c21acc4d4434980fe481a121c34905d22db414c8a81240e2dbc00b8243273e4faa121c2e916da090c8b38a230c7e4e7c5b5812f081e44c4597434985d22db4247807e85d30ba45b9831d891e005a174c6e9063a220400b834905322a0446b86bb0d9e1b442ed848503920ba21a4c29906262a0214cc2d5000626a20f6c34900c9030616a8002814f029c8058b22814f1b74053855100ca2632053c98d0006402c591853501822aec1a383571f32029c3518b208183054c4c640a7931a000c18980a7157650e41b4834b03160e42053c98d02c6409c4c6900b16460d1c053913b01822c92095c251007903068158a10814f0d848058b2324262632034c47d0f7900f61b981970c52000c0c5819506aa198c31281c90582476405380690182194429a8ce907b20a5401e40c1858207b433183d31d6e3e1c6eb8f5509623cca053c2c10c9e153444494af298901a60018373032e07b40348625068e029c0c583550a6a058c75c406980060dcc0cb81ed0c520b048ec86250776062c8fd819503720d54034823715e22c2c1fe86490de211d406085350bcd01a61dd835500d20f8c14c406980060dcc0cb83bb032a062c1aa86250a6a0b040f691fb07b201a42f386a3141101a6328862923b201a40608441209e115409543e3800618a416091d906e60724312819703da0eec0c591fb032a06e41aa853507c60f4c2f343e3813a27f440f8a0c87b353d4176800687a701a42ab80c0811f0dcc0cb8003031647ec0ca83550c4a0b0402882970a6a179c428808f10d100f629a803c8777000c1b9819707750f0e00183bb86262e2a1d5d26f0cbd0dce15d835580060d3c92b817886a70c4c174434980060d4c000408f868e023a1a1c23f18110cfe2ad8086866322144b0835f130d0c3635689ae8263171c31791be8253123c2a285752a3202fca888371018e027c9fd8c0318dd02d624b910e810f402c04340898252035a043c1410aba02d402e8141016a0c34a8c855d239a1544a958371091e1504000808901ce4feca418025010e04c2044c5510002157406381b5010f0224043814d0bca4254198409f813e4fea198c9e50d5a26c2193c9bd0d4e269a186c55d0eb50ba6160919683331ab44cb40b5816a05042ae8537083610c47838fd91b160514056412f846a40d205ac1410aba11d40978537091a10c40a985510006019490f886b07ee103c0cc87d926b606bc0d880b506ba1bca0ccc86b07ee191c207815f0b4a1f0c3d084490786139c9ad88da801300240cc42d380120b4a04dc00901350436004810c8067002401942e7801219da150c009054108ce0048232858f00241dd42c580120b9a15ec00916550ab60048b90851b002414640a180120282155c009114d0a7600494d8853700243a74295801255ba143c00922490a06004941084ef002419342618012441212cc00908a5094e0048286821f0024087424b80124e62117c00927bd084600493a48213002408441f18012442a0f3c009209907860049282820b002408241478012184a099c0090d4104be0a084750a6e10ac24684a103c2054c2a8800300ca487c0a3812f0d5a04ca097c619025e41c4404878b2a0616bc2de94590d4e2cc20f0c5510006019490f81e0828f2f340f88813061a051a0e0c30f0622129a0a0c141038104ee35689b5027626c20e0c1e70aea08444f48543038108460f386ad0aea26d42a19071132d082e2d790ca83e343940a341e782f215d20f0c6a30d5a2e1a0efc6190c4226420e0d071134505e62a8853f00c905d61aa8bcc80170914005415396fe000a0a3c425161105062a28574827f1544032413ba1ea25e2099c9e315b504be961834700f9047635686a31361046e35781118d5a259a07bcbd7055903065eb8514814f0c7414040a5814e1cfa03dc2b30a510046044801080f31444433406b828a19f202dc3691b3d01560678bde803700dc2c14013880a0a72008c08b17b90026694900b0022004c34d868f00d615a40048077251a55c40c5805b04a2000c0cb943919de33ec315832118bd004e80580110026006c02a406b8022452c004827700a60144027857b1a4231247f88bef1a190156004827700a6013c347869b0af215ecab8852111aa241447d88fd0b6634b200dc05b0022007400d935300a9016e008800910921a8c4214055802201cc038807500ee182c34e825102f2079c42a401b80260024008827700ee03dc128805b26c2015400d405b801209dc029804f0af215ec8a5930911ee0aac66440138012004413b805300a2013c347869b0af6004cab8805b0ace23544cd405b8022004c34d868f2ae201cc03b80090a3e15d2009c009002209dc029805100ee156c2ae88df00b64cec03582611a6633bc12a8013252d01ae2ae8009002209dc2ad807711be016c99d805300a2094c130405ba296002413b8053009e15e42bd88ff123a24b44458cc8809303cc02440558d3a000c0f8825505e9012620289248023402c008401b803634141ec401b801218042fc8683266d004629980110aba34ba008c29b20164c3c008401398fe05fc5f8401180f2006c2ba81330036004c0e085510012) (ReplayFast.packedGroup 6 0x2220b2c0b500a6013400191d317f254f2084c04300e6007c8ed81208113022406240438086017600f801d06d205b2021c0430042014c00e804d00ee017470e93f90702065c208838306fa11cc120935318b5017602180b500a6013c2a885650ada15ac27381ec808702d400180b506ae349c05a8357003a4d4c07e40318ac615a47ed40218042073402e4021806202d400180211226010c5b790f516fe226a021c0b500ba010c36e802100ca000c189920b001a0c1c0cb808e804302d402e8003003e0074010810906fa0d2c437410980860174028804d021205941c5838105730a5c21a880f0d46218a0b2c0430212008405a8b8b06d205941a3829282cb18ac45282992266226204bc04f00a2025a084c0b500ba000c189810903122e2a084c0b500060c4c0298795004200c4021943925e20db40b286d50b5e04241a388ad132a2142084c0b50042000c189810882cb02d4010800328720c4c021862b068e042608480b500060c4c047803100861b7429a889f02c90426028804f08f5023e35d957106021a7c1784021816a0174018818b032e0ae4047889f0a9e02d408480030042014c52194390062010c1a1834702c63ada1a1c051115a0d0c0f88f3a860f0f0c05a42b98572010c36e8532857301741c3824180a2013c2dd405d848202d402e807100e601d403b885506d20aeca12426b80a601346f6424180ba02d4039807100ea01dc1aa942506d2215202ec0b5009e01341b981ae806352ac02e957b008602d415d82510a96062c01880bf048209ac0f88ad911323114449426b816a0144027834702c635dc91040438086054c05a4241a5de02d400194390a8a062c15d4043a01622ac05a816305820ae4120900b10d2014c3ca89351156209433180b500a2010c026804f00060d5c1898353071e062413594b31d4239346ce8e9b10523a72120d00b057221a4455839b060e0d7c4aa80bf048223321cdc37106f30c1c4aa436f80a6014402783599cc63cf42628f4086870d944284307915643d44a642b984720acc3299182802715c403886e10f2e004a149c051009e39cc79982fd1ee109ae1358868851f014c0268307280909ae0fa893484830424434805300a255ec9f9893512120f141f9423f809a01bc029804f2a5e3a02112cfa9088e3e920f8cad903ea2142099c04d00de014c0288f3d088e3cfa084c051009a527a06fc8471f8102d605a900b109102d635688368063193cabd804d00ea0ae41b78240802b0d0c05a94ef029e48c4a0b86c10cae517c9188409213e089405a94ef029e02342e4823f283a124400a8ffd256615541ac8419021207c40998031059e0a3a05ad2310812427c11286c10cae517c05a9417011a003406f80f3002a03b43e6940104d502d62678657016a11a490e85fd052502d68b29231016a475c33d8293a2da42ba05ac6972462427c32b94490f0a10443168473028e0a4c05a40df81be11aa1a1d2310812427c11286c10cae517c28788c9125d04ce4938132847f0f548e14105847e0d0c0828cb885070d7c11a863f296a16e42cc81f502be1dbc3ef81270e0a0a0c0db43678d4e11421a2c55f067d085e00189728303444c965417b87f6156c26840a58762045a037c0a506f2375c0378dab02fa0c046ca406f80de373c0288dbd009e366c1c08216814b02941bc8dd6814b01cc03880a5003a02cc31a806f1b9e014c6f180511b7a013c6cd801f068205ec090882b1b2a0b746d990991fda21241a2882d085e470c17f883f1bba16548738367259505ee0378dcf00a236f40278d9b05aa0bfc6ee837f070210d46d580db0602365407c905e814b06046d58d3d00de373c0288dbd009e366c039801f014a04846ca817b10560de46eb82dd1b6642648118849068a20b4973837f042d0de60378dcf00a236f40278d9b06f2085e17f8ddc814b34f40c080a51b5601bc6e7804f1b360b5410b82eb1b2a03e40bd905e842f01bc6e78313009e366c0c08dab1a7a01446de8dd702fe210c17f8ddd06fe09940f786a51079060669e806f1b9e007c0c08d9523420bb4175838b04c906060378dcf00a20e1c1c583811bae10d414b8181101e209a037c051009e0faa00dc551073600e4025821700de1e1c3c183af090211dc00d93bb0d86130c28c444d8b3a118c949405987e2005c261805888871ca43a28c00887b000c965443b83ae4d0221ac43509ae3da221cc00100ca416400144359ed210d47b2855b1ed510d621a8f6909e2021a1d1c029074631b221bc08b04120f5c1cc8bf2821f043ca2744359ed6157c7b4415d88aa461a004d353124205743148008886303e494082db29bd10a6080809923b605b2212c23111610c5640d8d98828318fc2dc861f0b3102d632b909f028e426ca84405fa25614fc0a085d90bb61724286805f016a15d46ab84a68283143429f8298827327a44df89a311c2276a071d189117a050206fc4cf099a12dc25c84cb0d2e144435d85130e6a003428684c3088a11a42fe861108223fb42c2852f1f9e3da47e38fbf1d12120c42780df0ec600e43c78787222e038c104806f026a04e47238f7f062a50c2071c5130a22013460884851b12038c7e4935080b3016466d440d84f20152205c4092a3602321fbc52f1f9d0fae6de82fd1b350f8e91c8bac87b3143403f43d3810e15c21d5c2210755)))) (q (q (q (ReplayFast.packedGroup 6 0x402c20d8537038e106c331829300ce402c08289e50d6e26cc36c8199038e0f6431e861b0836198c7e795110422521c1d4841f0f361b343fc92e4820b1ab4147806710fa26c2033d00b03321b0c0828141202a019a0a0d00b020a050429e807f1fae13d435689be8283071c805810522e24734965861b0d5a05044ed429389563f3a147c41b0cc612ac0e38fce8333066413f41c788f242444d2828f083622bc35789650d46071c4d0428f88f209fe80589a284d7402c4e442698542116c0b542178d461abc355821713de2742120c32704822704134952d1375070603f81c084d3402c4df82690d4626f2134d00b137e09044e0807f240e1abc4b44241848225a480586af137d07062a281cd038215c2005c3390015090612089bd12f60d4435289b6848309044db82c324024db44dc85af16be4b2a120d00b0d5626fa009d2c50c1e004a11fc56b010d08961598239292d06b680581ac83fb1ac44da41f1a0162c1a0f6c1ed2016282a0f6c6ad1401076629f83d282630ba41b383248253188c2039420814f11f48799460811b023458e8129091e029a094c063011a2c74261807f0cc604a40468b1d017e2c3480580630cc6090c255847d07ed04a60e68128811b07640468a0f20162c6c355936d162502360468ab906c609c4031900b16361acc4c5408d83b202341a88b130d4a2c648058b1b0d721aac0988b12811b2c545af900b163602343578a6a811b2c5403185b1162602341a88ab8811b018c8058b1b162a212c535808d0b5e16c40f8408d96be2c52031cb1700c618940ec406383fa2c5c0468b1703fa2c6c0f68b15157254b458e90dd00c6262a0fecb190d462c6a0f8d201162507b60ec8b1703da189458d41ed84fe1a8c58c41d98006262a0e3c3d9240d07060e6848f00fe021a0d9d1e1000506b635689e882db06b40d9816d0a1a1ac483b89d0836714340b686ad13c906b6353816d8a1a26c480581058d4626ca00ac3d50029004e009810482cb004c20540e38026038a099c0130569042600985ac81bf004c0e0400b8026002a024c013009102de0098b8e816b004c23f409780261212047c01305c1023600981d88103004c16540778026129203ac013055901ce009881080e3004c602406f80262232032c01303f9017600992ea80a7004c499405180260ed2027c0130945013600989248087004c48c4033802623b2011c013119500860098414803f004c046401d8f22004e8058043016a019400f804d00a6004c00e846b0086008403f80331212008c4664033803a010c35180332a562412019c6a3008601fc02680530026007423580232a56231a011c01d0026014c026804f08fa037c18a4021816a000c00f804d00a6004c00e846b016a008446788cd038e1aac1a388c306a2224a010c01d002609aa00fc04d00a6004c00e846b004201c200ed00b003a065c05a80750006004c0108051009e01dc011957b0a9a007c1c383130716469403784351a8e09a4040401f80ba14cc00f4023816a01d40108023128a1de44504023803a065c03a8051009a008c1bc803307160ae2019c023003a06e405a804300ba005c30c803300e6023c1a3847d0f55008e05a805d003a06e40018043002e0c4c0118619006601cc1a392bf0f56200c23e8fe521ca233a039c01d032e01d4021805d002e004c028804f00e6224a019c01f003a065c03a805d0086004c029804d051e14d420888f108da18dc01988990c5607c41b74033803a065c05a8051009a0d1c95f809710060e247f284350dd6203c436402380ea090200fc01d032e013c5e4401d80ea00740d181ec803b013c02681ad016a010c02e80170026014400f801d06f60dfc06b82931b264e140b981b2803b02d4021805d003a0134001801300a6153c59e801f00460d5c06b80fd1a4e0e5c9a482ed27fa00ca00ec075003e00741b8899880eb02d45f6800280e711f461f405d816a01740018179069e068c82c405d816a000c0bc923f069d010e02181cd009a010c29f804f035e0174a124043816a094402140719bda2312021c043016e02d4039807100ea01dc180885501ad01be02680b500de004c0108053127e228446283471f22111c7c540b7816e0b24ab040b7800602d2021d00b016a010c001818b032e004c02680531c060424905800d060202da084c04d00de004c029808f026608fc17f8224811f233435188c6808702d40398071000601d403b80430312476c42a4043853201cc05a800300ee4bc41c0837d011e148a009c02100e601c403a8077008605b400984b302121524978816510a90426010801302da01c403b84b30a92010ca12401382da042418383290026159c14c432982da0424010807100ee14ec8c484ae860f05b42b2856d053105b60848043004202d4001816d0c620ca20f6c07300e20134027807500ee21540d6416d8006154482c80008213042402180b502f20734a124109804202d4039807100ea01dc2598109017e05b44a288a1127e0d1c42a81ed0bd243220b6c07100ee00842598109017e05b4120c9550c7622ac42e80b482db01c403b80210966042405f847500a6013c0b6862b115a226ca038899149a225a0b6c0b5068e042430c801f003a05b40f6c07100ee0084259804308ea4bc4a56854903721eac00b4109869a008403880770966010c0b280b50212) (ReplayFast.packedGroup 6 0x6c717844500aa012c38a8f8a80ab00e47cb83e71f16012e22a8f9e807f00fc7cf404587fe015201fc007007201147c5804b007d0156104804302ae007a025c0391f2e00dc73984c501ce11740ca85510072006c71780371ce602247ce8bf528fe10ac0b74045800e154401c801b1c5e00dc7398465008a012c0ca905d01ce0fe42568f9d085651fc5fa404b808a11942a880391f2e00dc739801b1c5e03e409a84c309e64e047c481170e561e2401f80e707f21ed4256839908360f6a022c039008a00fe0ca905c800f006c025806b1f3e00fc00381950342035a022c01b011206842b283f9001100fe01c8f97006e39cc2628f8b1f3e130c1f883ed00a9001e00d8e2f006e39cc09a806b007e375c02584c300723e7c03680451ee210c478b8f97098a3e2c01a804719e2005c1a28565000e0adc07493c704aa18d412784350ffa411410c82fd230e1c3c79983a3286a079ca48406d8036031419f8016808b00e47cb80371ce601ac2628f8b1f3e130c025801b1c5e04d401a8157002e0d142b282b71f2203a41c084251f0e0e2c7d084350cd2086c022406b809600e47cb80371ce6006c71780f900d64ccc025806b00723e5c01b8e73003638bc07c850680d700e47cb801b07e20fb41fa83e71f223e247d08f8b011202dc7b880371ce633c417e81db1e65012e01c8f97003638bc02584bf006e39cc00d8bf51c5d012e01c8f97006e39cc00d8e2f01f204d402384c31f3e13147c5803f022e1cac025897f26fe01560358f90809700dc739801b1c5e03e409a803f022e1cbc3d480391f2e13147c5806d0a12012c774830b1ee20e2c092404b807e00dc739801b1c5e03e49c1403f80723e5c01b8e73098a3e2c261801b28fe13d401f804b16dd00fe02a8f9e807300dc739801b1c5e03e409a80390aa202ac774803f02624e0c0de87450e521ad408a4131807202ac00d80c5068a3e7a092c435041a086c1098f331f4210ec78b40ff806a4d9c86680030e564f5a004ceb7003638bc6788009000d0376221811681b73e8481e8f3281573e74049c56909ad01be0ca8f9e80373e7c00d806f007101860a8856900c101be2af8f9c80d705747c4401b9f3e006c02ac3451f39006e0358eb700aa006c7cb8f9f1dd200dc7398cf11f3a06b482e8cf91af601bc26184c502623e2ca0786b905021b42037c4590e66445c3b6841b0a6101ae7cf943b03460e4202acf9f00720cfc373817880733e74016d00d0a65006e7cf8ee9006e39cc0238cf102aa006c092811f27560a6c7ce82d5005a009407e84d31b82156c0bd932f26a614647d083e91f121b0c117804900721dcc7b8401b9f3e006c2ad8f9c803706b47ce8ee9009205547cf80371ce604dc0238cf102f63e2c035851b0b2e14640e383e108123e247c88fa10072006c78b805529363dc2035cf9f19e2134c14d406184860a6a02ac22f24a100fe06e803f1f21012e8c3904924c23794055404981aa0ab46bd403f81b60354067803f1eaa35ec6eb848d00c100fe67880db01aa033c7aa8d7b1bae4ebc94f84270866094a01bc0371f3d00260048d5c806f064477481e5006e012c0248f9720ba01ac0ce81a91d6e3e1c0d381451bae02542068f55045a03cc01f805504e209f4a068f3280d706a41c84049834e067475b8ee903ca375c04a806b1f16024c717813d00de06a47c3840d1eaa01247c88447116901be0358f8b033a3adc6eb814f03ca01bc0d48f8680d7053c0258551006e0fec28d404b806e3ba412681e500963e2c0ce8eb700d6069c6eb80ff027a075207fc1bd0e861c6c92984452ae9012e07f8f7100d6067475b80931c5e3ba409e8035029e012c12681e528ae06f48a787430e8e1c6c5a493631f423e44204822b07ca4e4c00f8cff1bae03947aa40ff80d6067475b80931c5e3ba409e8035029e00dc12681e5037a1d0c3a4871b26c64f247c88fa127260efc0e1821b1bae08247998f55129e0a2ca064093806e498a037c0951dd23dc40a188b500aa1034223827d1eaa3e440378f3280d700dc9318ee9049a0794717819d1d6e515c16a80fe80873dc410a828d1e2d00de02180371c5e00d4774824d025a07da021c04309aa3e5c26f8f8b07ce3ba40a284c3049a07940ce81a9034e152429f8eb71f0e375c0358f9d012a41740b5840d05823d52021c14d006e38bc26a8f9709be3e2c1f3804b1dd20514261824d03ca06740d481a71d6e3e1c6eb809300d603ec206905d1eaa08440218f8928fe3e8405288410b7e141207fcf9d010e070201bc0ff09b613846788ee9049a00dc1258148806f33c401b8f17058a4072126c0cf034e375a0a4c14903ef3dc426a8f9709be3e2c1f3804b1dd2051426181e500d633fc82e8f550086433c10e8fa083cb4d6c0ce80d683ab498c71740e1a04614e2030c0e119e20954126825d1e2e096494f839f04e20acc1458fa100c207947998f891f160754a04871103ed0ab606e80cf1f3a3e449aa8dd6851b3dc4678820f043208747998f551f420a34016927885330b341774293861e544c177428f880a15b455e426ba4fa0f3a121c7e30a35076e1ce9395085a4d042d081db089e051a108c22d07fe03cc01f41c7880a49c2037c22100dd070613586af12d506b613586ad048506662789204820b123c0e0406780ce04140a0c1ad13690416838819880cf)) (q (ReplayFast.packedGroup 6 0x4ff41f784230c46081c0ff85fb2912022c70e8bb68093011c0228009038a07241c080550092000c82180f88093006c24791db2016172c03c8403009203e203cc125099101560e684d70779011e02280070392011c0c98195008601e400e40478d76402c022801b000e07340e281c900aa0e040cb8079000a14cc2dd88e7043e472c02380ee80ab1aec022801b039a00240e4804306260c5c00180ef012e03e406d84d7008f34ac78f823305ba391a022c1cd06fa0e1c003835b11e5001e003818d031e002408c8297008e06140c880ff2596000ca1c804500860c4ca5c8ff90092006a022c1190322011c1c38044800f06340c7800902320a5c0238191038a001c07f92cb0006015493182f5070e0bca003c18d031e002408c8297008e06140c8926301fe4b2c001943903da04d40038c791d52097c1908f52800f4b2c931808503da001c1908ec8800f034400341359b4234ec190825f1ba5046608c8357032204641c380ef203a04d48198bd8826b00240c6818f0322011c08c8387203a04d432c9226826b03bc001926f259604d413c8272826b372c6c882db1b5d04c630194c8823304640c78009039204940ff822300850496937842304c904660c6818f0b95011e0c78046822f11d41e5411582fe3c1a088c311061e007a07fcc991b7209d46e140fb87a6118400b4071a40201c48f240f9852e100c96540ef800602da073cf151e260b747b7409381ce08f404980ef01f203a49d693c706d209148ed804311ba0edc00e40f986760cf41c0838c81df404c07380e9047a4eb40708157070208a48ed831a812708f47f5809301ce404c16482cf05a203a411e8335278e061c9d680750b96418c00185e72595039e11e8d55201614dc7ed40e186d2010a06ec9df263e2f3206dd061206637948e140d388525472066c05f0aa204fc19686e28183021c2bb401587aa0054a0340bd839a021a05bc111201625d2055c34d008502964c9806713c1025635b86cc80df0d5c189804305820e5c0c786d704e201cc0cb86d50d9e30343f686b900c211041e4406d87fa437a035c0090981016e1a2853280ab1a64173404b8ace08fa021c38f00120e42002c097000900461f58dce80130e241c583830012010c00182af07564d6c008404983da0d1c11b40459f020be47a3404380120e241c5838300860614a8e804b0021010e021800902a20e2402d804507160e0c157833107560122022c00902a20e2c1c1901d02420044015804480870e0c87b800902a20e241c594b924c600441108203191e40cc0158d348023096c0b8400980220e241c583830012010c02a825b030a01ac0bb8ea505f23aba035c3830716010c02a825b030a403c1c5838900860b8c0048011055e4b2c1af82df12c5015602183890706343c02a806b066e01b4157833080d70774022405587120e2c001804b855e0eaa021c3830086062c7d84043809600441c4800907160e0c7ba82d9039a010c75d80fb0fe21c9c38d873d00d639e48c784c300da3ec400481951bba02540b3832300a901b61c190f7055e40b202ac1f30546153c22280bd04e2419c02a406b8706011a02ac3ab12ed012e1c58383009305c4023c1911f6101161578bd680230044024838b05f23892008ce19008a0e241c583830022011c71a401181de052c60e82210322000c1d582f114321a64349869f05ce0f3400884e4808f011c1c48009008a06147008321071638941c18d0f06760bdc70a82d712c501261c18e34808f0abc9374045870638d46fb838b13e5010e75d81771c6900fe12883bd1a4d00e6346869709d1003635d800d0da100de006920a806b1024473401b800e00240248ee88013001c678806f1bae034c06680d11f2235ec7aa8f9f0aca3e74150867904d1001e01a8f71000e00e47cb804b09e600247cf905d007e375c01b8e73003638bc07c838b086a062c0cb82011d6e3e1c39b809504f2523201ac01b0072012ca3f80071f2e13cc0048f9107e200dc7398e2f01f204d401a8047060a010c02286fe809700dc739801b1c5e03e409a804b00723e5c01b8e7300aa13147c584c300123e447cf83f1003638bc09a8035008e33c439590cd00d63dc4218820f0432087478b8f331eaa3e840eb85a10aa6113412b8fe1050a051a035c0371ce6011c00d8e2f006a04d401c8f9700123e441f8872b219a01542628f8b0986001c82e838b086a086c10680da80ab00e47cb80371ce6006c71780f900aa01143934055806e39cc00d8e2f026a03e4025c11701820462022c731040100267cf80070aa200dc739801b1c5e03e409a805500123ba404480dc8013001c2a8804b00aa01147c583f900723e5c01b8e73003638bc07c8135008e33c407881bf095a189c20d8009098613dc8c383d7281e412c7c483990c9a10dc5f983ad028e007c3c181570e5e3dc408c8219229e09247aa4009800e154402a80371ce6006c7178bf5000e15440228f8b07f2062c00440458096001c2a880391f2e00dc739801b1c5e03e409a804707ce13147cf805501fe01ac07880451f1201b4052841b0182099a052c03d095501b601c8f97006e39cc26283e7003638bc07c81350a0a4aac052841b0b7e52bc7d0406b803638bc01b8e7301122fd202ac47500723e5c00d8e2f28fe12f47ce842b01c20f02025c03f1bae00e47cb80371ce6) (ReplayFast.packedGroup 6 0x43dc5238a1b12a648cc2cd4127806e082208dc3a70b2503c600a807881b73e0c71981771d71003600680f104a2036c5da41198d4641c44d040f186ae03c2065c4d7019503c60018341069a0abc0c087f2801b0e1400680c281b7123c061c34d04a201e2055c0150039024e1b480090126062c807401d815e01e41b4801d015502be0188519000600d40e480af003a000c1ab8042813b37b404e40af803a05641be8165181900760e68159003a03c4202801f062e0074202826e803b005400e8518813b100c04e401d8702072400e808d070e01e42008339048a002c01480af19c202cc20e80c2815f008426b92b881370784174408d8626000a042c53f03610126024914880f70b9403cc01304810116001800906f60dfc022946b01e901be3f98013048226b44f3806f06620d5c965863f06261aec0bd861903fa275490081ef0586467c2d782f713ba1a6434f876f025e0a6c093840f09d215244d2406fa6da01ba009c01300f20502037c1fd13a9004e042801300f602340a3936d24020b0c03792ca811b004c0b1407b8026026a037c5870309004e04286af016e004c03d830d0c761ab4847808c802702143f986af016e0c4c1ab836100de0c3431d907f0c32205c3c58013027101be1ab86d700de4b2c11c8118802707bc96492f9002501ee1ab806f00f653d405792ca810b01e409d81f880f71ae402f4079810a02fc03d80790d6e0dc487b80db133e275c3578953033202da06dc4c30692046a03cc37100f602fc01281ad00f22f3406d899e80f3021401281ad21ee02fc3f98619133a04c44d089d908fa01e49688323106504c6351808480f701ec10b8085817e09fc1b88025035a43dc0c2808502fa11f43cf84f30319021605f827f06e243dc0c283c50c8600940d6807b036a13e43cf85df0f5e11d4105818281031864042407b8d6e017e02f813105820db4a76807b010104c6965806f013702dc04bc6b50319017e02f92cb00de046a02fc05f0482025c09891ca812f194c16086d729da17642ed85c90c52533c143809b0562113c5a5801d012e53943fb81a702d104c6039835280bf130c02f82c10d5e02dc90287ed157a0d4a061c1310305017e061805f02731aac35689aa81870b0469185d3230254d420086cf0952007202fd52d0582017c0b181470522030ca6181392595058e358818c816b1ae405a86ce822305b40ec410586e2009201dc003007605bc1288b7f02c607b201dc03b036602fc08281f1033a0dc40128b6f022206e405341118546000c1ab83710725041601d800305460d5c1b88393007606cc0828b6f00060d5c05f81b90222058e1a3801a82231864566847d0ab21f3c3c5950d0d56517201dc00316fe18fc451816302222c2411a803a822318fc0b1871d0221058e0b581f1046a058c3fd41118d5a2b7204fc1930d5a2d92041d0930e024302012d5190aa221c42a286f9047600043e890f70a8204140e683d3004a159c1ee92cb13ae07d44cf8ded01063d1a012c3d30ae6009408880c6804b027c9fd81b1004a4e6a103c393030e100a0e8c36b245d026e32986290472533c04d822482a34db4900858703d904c6356808c824347dc0ba4035806a074480d4035839a00d410681510262146436c81208263081c004820d0a32083c36d8d3109ae0654098833119ed083e01a820d02a204860218313045e048201ac20d040e0e1c5d384d7051e06540c5800901f200d421a8deb1f5e3f747638f7f19e608741e3420d832e2e9a103c1cd0006001c26b820707020db41064207840e010c0e6800306261462106c5bb24de081c14c92a884130c4c0214207839a135c103800706fa2f22103c2eb0005080e204815b003d01a6279806882eb402c0ba40a5a016029209cd00b0271080680583e283f3402c4c24179a01605e20fbd00b272107ce80583b883cf402c11b41e5a0160c0a0f0d00b09f901b6805806c80b7402c02d41dda016260a0edd00b2829075e805894683ab402c4a541c7a016292a0e1d00b146507068058906837f402c56741bda0162cfa0dad00b13c906868058bbc833b402c5ac4193a0162e6a0c7d00b15d1063680589b2830b402c4ed4183a016264a0bed00b13c105ee80589e882e3402c5e3416fa016294a0b5d00b17a1059e8058a1e82bb402c5ca4157a0162e5a0a7d00b16a905368058a4e8297402c5e74149a0162c0a0a3d00b13a5050e8058afa827f402c5c2413da0162df209ad00b166d04966fa81771ca100d60ac803481cf039c6f341198ca6533c0f09050822f402c3538bc680cf2624033899e8223053c0da40ff844e49ca06dc29f0d4e26ba057d03310fd022e0888042810b18744e74079881e0f143d2852a80c3012c0b5405582b61b2c33a40498aa2135a023c2a9082e045c0be81771d2901169d5811f26b60b340d78293129d00b645b81ac802b0114024804306da0da40cb8189000e0734004804700aa00b49378441155609949fe865f05de4b1417b829903f20054311808b0d321a7c27481831c3a01840578fcf1d8e058c441402d800e01242dd8045039a00b202ac0450092010c1b681970326002421a92cb00aa45e2023c007008a011c02480431ff20db41b481930036002421a800301de4b2c02a89830612091c0084055808a0124021836d06d2065c023848f039a00240e4926f04ca))) (q (q (ReplayFast.packedGroup 6 0x32017c6870019002e11d90250016478421e400b84e247841b581d1069a43dc807907d0006081c1a6800a803b0e0400e86d0800b00dc002402d869a024a014c2310405008e31382bc8033008c1c9400d801a00bc01480191706010483880831666204c85490dd005a28a2020c02900822b6c1a08045200242a45998133145101161a0802906d2091419c851d20de057c031833b0c0e01d2020c029003201041a389ae8083104c00c402f805e00360068120805f011400c80410d461abc1a08bcd01de0c4c01780e100f100be00c86af01de1a8c5e686ab068e01240178af6809300643578b7f01dd01160148b82805f05441618ad8800b049c0028dbe805b019457f401380260e5a015c1cd022201e2014c6ad003100361b8800c803305f4014802b029600642a3814f0d7e000c8b38109029a05240ed832e805700a40be80190ef20524001834b23f20174220814d23e24042014c17d06d20dc40a48779029500860e681d880330064014802b029600641ba8025017e053c11d815700420d2c0e58261067208041d28953202100ae00c802b029a0d948ee87c502fa000c86c943880570064014d1f90043000c0be40198032052c0a483610be205f200cc15706e200bc0ba400b800a008c01284d7000a00ac19c800b048a0b0401180bf004a00b4010801902361a7c8ef4019800a00ac1228339005a00840058029004608ec012831d0012014495c83b30742098400c80b7008a08f419b80ff01ce01348a44045800a03acab692910ffd00b601180bf055e0b040338005004a12ac0168fa7014a077c965864b106609ec88e402b80460014a5c807880470abc00480230222135c9658023000a3ebc19880051f5e0024122800b117e00a47a2827d1bd6039470680c88047004c002800900f21b6c1228023055e48bc45f8693058e52f2011c00909ae021c0ad804b067e078c002822d018e03940718b7f0b8500660028b7f2469005e08b813c802700140214011a422055405a4005802e00445f0822700320dc41bf835d05460da40d482bf058201e409680050046004c0f785fb03f20204037866d0b5e03741e685aa802700440d4801706fe0dec00c836900f204b411382bf000a006c1b887f303ee43d40ee40118092005c12a82af0012004c00c837f0056042c02282550a06016c3a291170152024493780108057005c12a805900c203540154061802e00241bf804480b3067c024801704aa0abc00c801306fe0024022805900b70bf49378d6a80b3140c3a2911725420bf49378ea48093005c12a80090026098c00c8e5b1aa603540dd8745222e02a495080911ca6067c6cd404597c2364a015c1ab1b15005e01581a31e42005c022402b802e004c1bd801b06fe002402480451cba0bf478594d1005603bc16c81231c290116009837b008a006a024c01900260dec00481a5203a012474b8ecd1c1e03643fa81d30511012600d80451d3236cc2da8e14808b0b5c077401980060dec004801901fa095400bc37b06fe0bbc34c83710556005a00cc009003215440d182e507a6143c285804480330dec1bf8009003203d412a82f7000500e608a8d8a80330064009837b00360dfc1b680030346066c1d58fdb00124eac07d93ff1b1605fc6c6401982020b041bd837f00124eac00c80f306d2028c00181a3033600e4273924d06560bbc22b829c80334eac00181a324160eea009c37b00360dfc0048edd0026073c7bf817302fe3abc6ba819f03364ffc9d58d4912763ddc0608c3100b23dea009c37f0026068c7c0401386fe004c00c8e6c80270dfc757836900123b7409b80490356373c06781bb0e861cc4009845880930dfc7c0401983523e0200bc017009207e4004805509ae005c02481f90012016c00c808700c209b4a2780d680c3002400b855103f24d6c9d5938505320dfc042843880b707e402ac0c5197a371469340498092006c1a3811c8093005c03e401981ea03f400d935b28764eac02d8d8505de021c926809b05d20d1c356849a802f4b04a5d829906fe54f2006d151063e00bc006807f003a025418983d0801b454418f802f001a1adc90283d0801b1adc902831f2a76486c87b800d113a000c02a819501f10036012800d00860c6418b86b72a7643dc44e8009240a00bc18f86f70cb617dc90d9151057e008c2c48003002e012461e80c9191a0062024c061009206f43558b3a80c34c040e1404980922a2c357815c809311f40fa8f3b1b7a3b4479f8f410f7e05147a280ad00c235aa017c049005d0156061839280930c7c00e80950d6e54ec18b86cb0dee196c024802521ee08141ee80ca80930c7c012802f003a012402a8095808600341ca4049863e00bc35b90f722a201fc80891cb1fe900be0178113063e1adca9d921b21ee1b6404a8049086a22742018195072a04bc1638275027104be163889d06b1012635b812f0dee196c01285a300120122017c12f02260c7c35b86f70cb654ec90d90f7281e4e241ef9293005e1b54a1784030012016c8a4412f804a0c72089c31f0d6e1bdc32d953b21ee0094097807f022628dc50b81590b35044e18f812f00fe1adca9d90f70262051c08981598b5e02520a3c1c70d5a289a089c47d0666044c86d41318d6e54ec18f812f0dee196c098834913d904e68cd8fa482631abc0b3412f8d6e1bdc32d953b22a2) (ReplayFast.packedGroup 5 0x5e400883d300964eac03a80c480230734005c01d002201a400e80bf0022007400582e90d46005c23e80130372123c0538034802f00740058011002d00d65e9818e803b004c0088003174e09440c5819703220654174805f086a00540e481c5015600d41f0806f0076010c02b91fb0b9601c403681e71d763eb400e8e79054a0a9c0b0850109f20704a3a406f8d4600ee2e5803a80bf0024009405580ea355201ac1c9011500763528142802f005c0df401389ae00641288054802301d4008808d00250046046801d00be4d6c00180150392065c1b680350022032202fc08d0085007600183130026000c00d801d0316135c93b8fff0d321a4c0878524803b000c26b805f07020bc434980150039017e00d80db00060c4c003845f05f6049202ec08909ae452201bc1c9001a065c01b808a805b01d407a402b8026020c8d54005800a006403c805d0056006400280ca805700ac37480050032017c09d402b800a0504015805d00f100ae0058140800b01ec0028019005a00ac2a48ba6805b025c016806f023201fa016c02d00ff123c03f8005800a025a03fc01903f101ee00c8078804b025c08680a102020bc200bc00b002e01fc012802d002e0ba403481e5053e1a9c09a402d8d4601a2012c0250aa21514000802d07a5005e03486a322ce4e7c2a58371002e0a0c0f94069891e203405f80690016027c03d809b081e18f4356958108fa1e7405c844881371ab459a40698016026c9cf8069000206d2034c0bf033a4e7c04f8069027d026e0828b6f02e218e405f819d0136185c0d080b522ce02ec09f816f08fa103c0ea81d721a21ef427d84ff0f8642d43d0878b0f96112c339855901a200ec5fd40bb8b5e480404b40b588fa05c404f81e10f3d026e05f819d02e2002c0f8809b02de19741bb91670176027a04dc1710c7207ea016c36b01e100665bf8003001601d41b4802d003101d61ab809680cf0114054835700ea004c03380b501360302065c05f03f1025e00180ef0d5e025a02fc0790d76017a064c89d0841001600a8004801b04ac006405f80be0032063c0cd0019030e094800c816f0d4c00640b581be003201ec03d001902b6587800c81530b0400640a585a60032051c2bb0019026e3b8800c812b03dc006406b80d60032049d495001902463e8800c810b54c4006407780ee0032041c7ed0019008e011800c80e701cc0064081aa2e003203ec2950019014e029800c80eb27bc0064067a60a0032032c43f0019018e13b800c80c31a14006405d8c2a003202dc7e1001901668ae800c80a32164006404da1fa0032024c64f00190116314800c8083189c0064037893e)) (q (ReplayFast.packedGroup 4 0x2400081eb0019005e004807501ad003e00b800f000202dc04b40178012004a007c00101521844303860f001201d404b801300a6349c00780a305d202946568ce1008e018405880288027025c0f580010c0e0036061808e8013002400680bd001a00242b480118002031c0338002801b135c004c0110026006400480151fb600342a7800901d2000436c8049002e01f42ff8022801b0004028800c800f001c0748001275e02cc0db804500ea17140138381012a16ea00cc1cd0027004c0bc935b003900466e681cd00223f6c00080650032007e00a854e803300040208017800209440248009000600dc01740119b9a0054008803f24c606dc1be8d4080230004006400b80e61b52000c00b02f2002c2a882e5002e002c00892d900060004933811f0206073401081af0a1601d41498c1101f9005e9ad800180160734016800b02a6025c2a88001002e021c28581e300224b6405881eb003d005e008800b0ae600c42b7401180161544172800b02f200441e984050006012c287801700764eaca3d80c504be026461d927b04d600d400c81e921aa013c2db810f289e00cc3b38603020e164201dc58d199900d620293ab28f6031493d803a802f002c0bc801107a6012c26c8017006900ee07688b305e500d60058179003b00fc0d740178016) (ReplayFast.packedGroup 3 0xa054c03a80090006004400040038012000c6e28006800300040048097015a0ba4054802b00b9002600181870002062c00580590082025c00a80af0012062404881c50152013403a91d9001a034c0f581ff00ee01ac04e400d80ea000400580410152000c02a8c5b0c1e004c08080a08017000404b80a900064f1c022807500b6024c62d860f00260bb401240098626002a003c0110002028c01c801a8007000400380030012019c0e680068013001c00080c6800f005c000800f00ea02140018009007a33840034009800200240f58017038a01dc040800f001a018c26b801f1fb5003604b8603002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27575 : (runProg 6 (evenMask 217) (s27575,get4 s27575 0) p27575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h58 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s27575 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z5225 u106 106),Z966,Z966⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z168 68),Z4298,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R Z5375 u106 106),Z1153,Z1153⟩,⟨Z2044,(R (R Z6348 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2906 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4609,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u59 59),Z5579,(R (R u27 (R Z1363 u25 25) 27) u59 59),(R (R u27 (R Z1363 u25 25) 27) u59 59)⟩,⟨Z2261,(R (R Z6626 u64 64) u128 128),Z2261,Z2261⟩,⟨Z3331,(R (R Z7483 u46 46) u47 47),Z3331,Z3331⟩⟩,⟨⟨Z669,(R Z4822 u78 78),Z669,Z669⟩,⟨(R u96 Z1638 96),(R Z5784 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,(R (R Z6868 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3596,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3934 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5267,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u46 46),Z6150,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4408,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,Z5407,Z1181,Z1181⟩,⟨Z2070,Z6418,Z2070,Z2070⟩,⟨(R (R u121 Z2945 121) u122 122),Z7325,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z490 u106 106),Z4683,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1450,Z5677,Z1450,Z1450⟩,⟨Z2293,(R (R Z6686 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3386,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z746 79),(R Z4856 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z6929 u47 47),Z2649,Z2649⟩,⟨Z3684,(R (R Z7768 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),Z5300,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z6220 u46 46),Z1975,Z1975⟩,⟨(R u53 Z2817 53),(R Z7164 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4528,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5529,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R (R Z2158 u41 41) u46 46),Z6486,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨(R u121 Z3039 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4717,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5724,Z1500,Z1500⟩,⟨Z2435,Z6732,Z2435,Z2435⟩,⟨Z3458,(R (R Z7626 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4875 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1764 u106 106),Z5862,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2690,(R Z6978 u46 46),Z2690,Z2690⟩,⟨Z3737,(R Z7820 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4242,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1121 86),Z5334,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2014,(R (R Z6292 u64 64) u128 128),Z2014,Z2014⟩,⟨Z2857,Z7221,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z361 68),(R Z4569 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1309 u25 25),(R Z5550 u106 106),(R Z1309 u25 25),(R Z1309 u25 25)⟩,⟨Z2234,Z6542,Z2234,Z2234⟩,⟨(R (R Z3205 u122 122) u128 128),Z7447,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z605,(R Z4783 u78 78),Z605,Z605⟩,⟨(R u27 Z1566 27),(R Z5756 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2485,Z6784,Z2485,Z2485⟩,⟨Z3548,(R Z7674 u46 46),Z3548,Z3548⟩⟩,⟨⟨Z879,(R Z4899 u78 78),Z879,Z879⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2715,(R Z7018 u46 46),Z2715,Z2715⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5232,Z970,Z970⟩,⟨(R u68 Z1864 68),Z6094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z7076,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4308,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1160,(R Z5381 u106 106),Z1160,Z1160⟩,⟨Z2056,Z6362,Z2056,Z2056⟩,⟨(R Z2910 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4616,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1398 27),Z5585,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2268,(R Z6642 u47 47),Z2268,Z2268⟩,⟨Z3351,(R (R Z7488 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z734 79),(R Z4838 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u96 Z1646 96),(R Z5788 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2607 u122 122),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3637,(R (R Z7747 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3985 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5273 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R (R Z6166 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7131,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4414,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5411,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2076,(R Z6434 u46 46),Z2076,Z2076⟩,⟨(R u58 (R u57 Z2950 57) 58),(R Z7340 u47 47),(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨(R Z515 u15 15),Z4692,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1470 u25 25) u61 61),Z5696,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3413,Z7578,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4861 u78 78) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨Z2661,(R Z6942 u46 46),Z2661,Z2661⟩,⟨Z3696,(R (R Z7786 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1103 86),Z5304,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1998 u47 47),(R (R Z6230 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4545,Z330,Z330⟩,⟨(R u121 Z1268 121),Z5535,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2215 u41 41) u47 47) u59 59),Z6498,(R (R (R Z2215 u41 41) u47 47) u59 59),(R (R (R Z2215 u41 41) u47 47) u59 59)⟩,⟨Z3088,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z574 68),Z4722,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1519,Z5740,Z1519,Z1519⟩,⟨(R u79 Z2445 79),Z6739,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3472,(R (R Z7632 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4887 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1788,Z5867,Z1788,Z1788⟩,⟨Z2697,Z6986,Z2697,Z2697⟩,⟨Z3756,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4248,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1125 86),Z5339,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2024,Z6306,Z2024,Z2024⟩,⟨Z2878,Z7242,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),(R Z4579 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,Z5557,Z1325,Z1325⟩,⟨Z2238,(R Z6556 u46 46),Z2238,Z2238⟩,⟨Z3211,(R (R Z7452 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z637 79),(R Z4790 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5768 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2493,(R Z6814 u46 46),Z2493,Z2493⟩,⟨Z3574,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u86 Z895 86),(R Z4903 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1828 4),Z6010,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z5249,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z6106,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z7087,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4376,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5389,Z1165,Z1165⟩,⟨Z2060,Z6382,Z2060,Z2060⟩,⟨(R u121 Z2937 121),Z7301,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,Z4663,Z436,Z436⟩,⟨(R u96 Z1432 96),(R Z5665 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2276,Z6654,Z2276,Z2276⟩,⟨Z3357,(R Z7509 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z738 79),(R Z4845 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5804,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2611 u122 122),(R Z6898 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,(R (R Z7758 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),Z5282,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,Z6178,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z7137,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4490,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),Z5415,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2080,(R (R Z6446 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u58 (R u57 Z2954 57) 58),Z7356,(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨(R Z543 u91 91),Z4701,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1479,(R Z5711 u106 106),Z1479,Z1479⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3422,(R Z7593 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4865 u78 78) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,Z5850,Z1736,Z1736⟩,⟨Z2667,Z6957,Z2667,Z2667⟩,⟨Z3722,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4200,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),Z5309,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2005,Z6254,Z2005,Z2005⟩,⟨(R u117 Z2835 117),(R Z7184 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4553 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),Z5541,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6514,Z2220,Z2220⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4729,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 Z1531 86),Z5745,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2454,(R (R Z6747 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3495,(R Z7648 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u96 Z804 96),(R Z4891 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1803,Z5872,Z1803,Z1803⟩,⟨Z2701,(R Z6997 u46 46),Z2701,Z2701⟩,⟨Z3762,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4270,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,Z5362,Z1129,Z1129⟩,⟨Z2028,Z6322,Z2028,Z2028⟩,⟨(R Z2883 u64 64),(R Z7253 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4585 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1337 u122 122),Z5570,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2242,(R (R Z6568 u64 64) u128 128),Z2242,Z2242⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7467 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z654,(R Z4795 u78 78),Z654,Z654⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5772 u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R Z2503 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3583,(R (R Z7696 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z914,Z5201,Z914,Z914⟩,⟨(R u4 Z1836 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z7038,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5263,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z6126,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4388,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,Z5403,Z1177,Z1177⟩,⟨Z2065,Z6402,Z2065,Z2065⟩,⟨(R u121 Z2941 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z464,Z4678,Z464,Z464⟩,⟨(R u96 Z1439 96),(R Z5669 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4852 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5813,Z1659,Z1659⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6914 u47 47),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨Z3675,(R (R Z7763 u46 46) u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5294,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨(R u53 Z2807 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4506,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R Z5522 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2125 121),Z6470,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3027 121),(R Z7366 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4708,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R Z5716 u106 106),Z1496,Z1496⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6727 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3428,(R Z7601 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4871 u78 78),Z758,Z758⟩,⟨(R Z1760 u106 106),Z5858,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2671,(R Z6968 u47 47),Z2671,Z2671⟩,⟨Z3729,(R (R Z7802 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4220,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1116 86),Z5328,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2010,(R Z6278 u46 46),Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R Z7198 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4565 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1300,(R Z5546 u106 106),Z1300,Z1300⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4774 u78 78) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1539 96),Z5750,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6775 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3540,(R Z7657 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z845 65),(R Z4895 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5966,Z1814,Z1814⟩,⟨Z2709,(R Z7005 u46 46),Z2709,Z2709⟩,⟨Z3787,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4278,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1137,Z5370,Z1137,Z1137⟩,⟨Z2033,(R Z6336 u46 46),Z2033,Z2033⟩,⟨Z2895,(R (R Z7264 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),Z4599,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1346 27),Z5574,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2248,Z6594,Z2248,Z2248⟩,⟨(R Z3260 u128 128),(R Z7475 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z660,(R (R Z4816 u78 78) u106 106),Z660,Z660⟩,⟨(R u96 Z1633 96),(R Z5779 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6844 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R Z7723 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z947,Z5206,Z947,Z947⟩,⟨(R u68 Z1851 68),Z6050,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z7053,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5228,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z7071,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z169 68),Z4302,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z5378 u106 106),Z1155,Z1155⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,⟨(R Z2907 u128 128),(R Z7280 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4611,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u59 59),Z5582,(R (R u27 (R Z1367 u25 25) 27) u59 59),(R (R u27 (R Z1367 u25 25) 27) u59 59)⟩,⟨Z2264,Z6630,Z2264,Z2264⟩,⟨Z3337,(R Z7484 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R Z677 u46 46),(R Z4823 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1640 96),(R Z5785 u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2576,(R (R Z6873 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3613,(R Z7737 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3963,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5270 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R Z6154 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2780 117),(R Z7124 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4410,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z5408,Z1182,Z1182⟩,⟨Z2071,Z6422,Z2071,Z2071⟩,⟨(R u58 (R u57 Z2947 57) 58),(R Z7328 u46 46),(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4685,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1455,Z5678,Z1455,Z1455⟩,⟨(R Z2294 u106 106),(R (R Z6688 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3388,(R Z7574 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z747 79),(R Z4857 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R (R Z6931 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3686,(R Z7778 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z88,(R Z4040 u78 78),Z88,Z88⟩,⟨(R u117 Z1064 117),Z5301,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,(R Z6222 u47 47),Z1976,Z1976⟩,⟨(R u53 Z2818 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z317,Z4532,Z317,Z317⟩,⟨(R u86 Z1224 86),Z5530,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,(R (R Z6490 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3052,(R (R Z7392 u46 46) u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),Z4719,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,Z5734,Z1506,Z1506⟩,⟨(R u79 Z2436 79),Z6733,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3469,(R (R Z7627 u46 46) u47 47),Z3469,Z3469⟩⟩,⟨⟨(R Z784 u32 32),(R Z4883 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2692,(R Z6979 u47 47),Z2692,Z2692⟩,⟨Z3738,(R (R Z7822 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4244,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u86 Z1122 86),Z5336,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2020,Z6294,Z2020,Z2020⟩,⟨Z2859,(R (R Z7226 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4573 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5552,Z1316,Z1316⟩,⟨Z2235,Z6546,Z2235,Z2235⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7449 u46 46),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4785 u78 78),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1568,(R Z5757 u106 106),Z1568,Z1568⟩,⟨Z2487,(R Z6789 u46 46),Z2487,Z2487⟩,⟨Z3550,Z7676,Z3550,Z3550⟩⟩,⟨⟨(R Z885 u22 22),(R Z4900 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R (R Z7021 u64 64) u128 128),Z2716,Z2716⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5233,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),(R Z7078 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4309,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1161,Z5385,Z1161,Z1161⟩,⟨Z2057,Z6370,Z2057,Z2057⟩,⟨(R Z2911 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1403 27),Z5586,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2273,Z6646,Z2273,Z2273⟩,⟨Z3352,(R (R Z7500 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4839 u78 78) u106 106),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u96 Z1649 96),Z5798,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2608 u122 122),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,(R (R Z7753 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5275 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,(R (R Z6168 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u117 Z2784 117),(R Z7133 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,Z4416,Z250,Z250⟩,⟨(R Z1207 u32 32),Z5412,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2077,(R Z6438 u47 47),Z2077,Z2077⟩,⟨(R u58 (R u57 Z2951 57) 58),(R (R Z7342 u64 64) u128 128),(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨Z523,Z4694,Z523,Z523⟩,⟨(R Z1471 u61 61),Z5700,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61)⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4862 u78 78) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1729,Z5846,Z1729,Z1729⟩,⟨Z2663,(R (R Z6945 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3708,(R Z7787 u46 46),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1104 86),Z5305,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2001 u47 47),(R (R Z6232 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R u121 Z1270 121),Z5538,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6502,Z2216,Z2216⟩,⟨Z3098,(R (R Z7397 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),Z4723,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),Z5741,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2446 79),Z6740,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3488,(R Z7639 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z793 79),(R Z4888 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1789,Z5868,Z1789,Z1789⟩,⟨Z2698,(R Z6989 u47 47),Z2698,Z2698⟩,⟨Z3758,(R (R Z7832 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4250,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1126 86),(R Z5353 u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2025,Z6310,Z2025,Z2025⟩,⟨(R Z2880 u64 64),(R Z7244 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4581 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5558,Z1326,Z1326⟩,⟨Z2239,(R Z6558 u47 47),Z2239,Z2239⟩,⟨(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R Z7457 u46 46),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4792 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1583 96),(R Z5769 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2495,(R (R Z6817 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3575,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨(R u86 Z901 86),Z5194,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),(R Z6014 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5256,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z6110,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),(R Z7091 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4380,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1167,Z5399,Z1167,Z1167⟩,⟨Z2061,(R Z6390 u47 47),Z2061,Z2061⟩,⟨(R u121 Z2938 121),(R Z7303 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z459,Z4672,Z459,Z459⟩,⟨(R u96 Z1433 96),(R Z5666 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2278,(R Z6658 u46 46),Z2278,Z2278⟩,⟨Z3359,(R Z7518 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z739 79),(R Z4847 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5808,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2613,Z6899,Z2613,Z2613⟩,⟨Z3651,(R Z7759 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4010 u78 78) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7141 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4494,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u86 Z1212 86),Z5416,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2081,(R (R Z6448 u64 64) u128 128),Z2081,Z2081⟩,⟨(R u58 (R u57 Z2955 57) 58),(R Z7358 u46 46),(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨Z1481,(R Z5713 u106 106),Z1481,Z1481⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6710 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3424,(R (R Z7596 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4866 u78 78) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1739,Z5852,Z1739,Z1739⟩,⟨Z2668,(R (R Z6958 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3725,(R (R Z7796 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4206,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),Z5310,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2007,Z6266,Z2007,Z2007⟩,⟨(R u117 Z2836 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4562 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z5542 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2221,(R Z6520 u46 46),Z2221,Z2221⟩,⟨(R Z3102 u122 122),Z7424,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z586 68),Z4730,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨Z2472,(R (R Z6763 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3498,(R Z7649 u47 47),Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z4892 u78 78),Z811,Z811⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨Z2703,(R Z6998 u47 47),Z2703,Z2703⟩,⟨Z3763,(R (R Z7842 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4273 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1130,(R Z5363 u106 106),Z1130,Z1130⟩,⟨Z2029,Z6326,Z2029,Z2029⟩,⟨(R Z2884 u64 64),(R (R Z7256 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4586 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1338 u122 122),Z5571,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2243,Z6578,Z2243,Z2243⟩,⟨(R (R (R Z3237 u47 47) u59 59) u61 61),Z7468,(R (R (R Z3237 u47 47) u59 59) u61 61),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨Z655,(R Z4796 u78 78),Z655,Z655⟩,⟨(R u79 Z1593 79),(R Z5773 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2504 u128 128),(R Z6835 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3585,Z7699,Z3585,Z3585⟩⟩,⟨⟨Z917,Z5202,Z917,Z917⟩,⟨(R u4 Z1837 4),Z6030,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z7042,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5264,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z7108,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4396,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z5404,Z1178,Z1178⟩,⟨Z2066,Z6406,Z2066,Z2066⟩,⟨(R u121 Z2942 121),Z7320,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z466,Z4679,Z466,Z466⟩,⟨(R Z1444 u91 91),(R Z5670 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2290 u106 106),(R Z6674 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3382,(R Z7542 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z743 79),(R Z4853 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2639 u49 49) u59 59),(R (R Z6916 u64 64) u128 128),(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩,⟨Z3677,(R Z7764 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4024 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5296,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R u53 Z2808 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4508,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5523,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6478 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3028 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4713,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,Z5719,Z1497,Z1497⟩,⟨Z2432,(R Z6728 u47 47),Z2432,Z2432⟩,⟨Z3430,(R (R Z7604 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4872 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1761,Z5859,Z1761,Z1761⟩,⟨Z2673,Z6969,Z2673,Z2673⟩,⟨Z3732,(R Z7804 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4228,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1117 86),Z5329,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2011,(R Z6282 u47 47),Z2011,Z2011⟩,⟨(R u117 Z2846 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4566 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z5547 u106 106),Z1302,Z1302⟩,⟨Z2228,(R (R Z6530 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7440 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4777 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5751,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2481,(R (R Z6778 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3543,(R (R Z7659 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z849 65),(R Z4896 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨Z2710,Z7007,Z2710,Z2710⟩,⟨Z3789,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4286,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1143,Z5371,Z1143,Z1143⟩,⟨Z2036,(R Z6338 u47 47),Z2036,Z2036⟩,⟨Z2897,(R (R Z7271 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z392 1),Z4600,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1347 27),Z5575,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2253,(R (R Z6598 u64 64) u128 128),Z2253,Z2253⟩,⟨(R Z3261 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z663,(R Z4817 u78 78),Z663,Z663⟩,⟨(R u96 Z1634 96),(R Z5780 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6847 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R (R Z7726 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z950,Z5207,Z950,Z950⟩,⟨(R u68 Z1853 68),Z6054,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z7058,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),Z5229,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z6082,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z7072,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4305,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,(R Z5379 u106 106),Z1156,Z1156⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,⟨Z2908,(R (R Z7282 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),Z4612,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,Z5583,Z1394,Z1394⟩,⟨Z2266,Z6634,Z2266,Z2266⟩,⟨Z3339,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z732 79),(R Z4824 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1643 96),(R Z5786 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2598,(R (R Z6877 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3620,(R Z7738 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5271 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1950 u46 46),(R Z6158 u47 47),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2781 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,Z4412,Z225,Z225⟩,⟨Z1189,Z5409,Z1189,Z1189⟩,⟨Z2072,Z6426,Z2072,Z2072⟩,⟨(R u58 (R u57 Z2948 57) 58),(R (R Z7331 u64 64) u128 128),(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4686,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1461,Z5679,Z1461,Z1461⟩,⟨(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z6690 u46 46) u47 47),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3390,(R Z7575 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u79 Z748 79),(R Z4858 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1700 65),Z5842,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6934,Z2659,Z2659⟩,⟨Z3691,(R (R Z7781 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z6224 u47 47),Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R (R Z7167 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4540,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1226 96),Z5531,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,(R (R Z6492 u64 64) u128 128),Z2198,Z2198⟩,⟨Z3072,(R Z7393 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4720,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z5736,Z1507,Z1507⟩,⟨(R u79 Z2437 79),Z6734,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3470,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4884 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1782,Z5865,Z1782,Z1782⟩,⟨Z2693,Z6980,Z2693,Z2693⟩,⟨Z3739,(R Z7824 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4245,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1123 86),Z5337,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨Z2871,(R (R Z7237 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z366 68),(R Z4576 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5555,Z1317,Z1317⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨(R Z3208 u128 128),(R Z7450 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4788 u78 78),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u27 Z1571 27),(R Z5758 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2489,(R Z6790 u47 47),Z2489,Z2489⟩,⟨Z3564,(R (R Z7681 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R Z887 u22 22),(R Z4901 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1825 4),Z6002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,(R (R Z7026 u64 64) u128 128),Z2717,Z2717⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z5234,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6100 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2749 117),(R Z7079 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1162,Z5386,Z1162,Z1162⟩,⟨Z2058,Z6374,Z2058,Z2058⟩,⟨(R u121 Z2935 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1420 u32 32),(R Z5653 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R (R Z6650 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z736 79),(R Z4840 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1653 96),Z5800,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2609,(R (R Z6883 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3642,(R Z7755 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3996 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5276 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,Z6170,Z1962,Z1962⟩,⟨(R u117 Z2785 117),Z7135,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4420,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5413,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2078,(R Z6440 u47 47),Z2078,Z2078⟩,⟨(R u58 (R u57 Z2952 57) 58),(R Z7349 u46 46),(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨(R u79 Z526 79),Z4696,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1472 u25 25) u61 61),Z5706,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2388,(R Z6702 u47 47),Z2388,Z2388⟩,⟨Z3418,(R (R Z7587 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4863 u78 78) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1734,Z5848,Z1734,Z1734⟩,⟨Z2665,Z6953,Z2665,Z2665⟩,⟨Z3719,(R (R Z7790 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1105 86),Z5306,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2003 u47 47),Z6234,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),Z7175,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4548,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z5539,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,⟨(R (R Z3099 u122 122) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4724,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5743,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u79 Z2447 79),(R Z6744 u46 46),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3489,(R Z7640 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4889 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1799,Z5869,Z1799,Z1799⟩,⟨Z2699,Z6990,Z2699,Z2699⟩,⟨Z3759,(R Z7834 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4252,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1127 86),Z5354,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2026,Z6314,Z2026,Z2026⟩,⟨(R Z2881 u64 64),(R (R Z7247 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4582 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5566,Z1328,Z1328⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z7460 u64 64) u128 128),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4793 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5770 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2498,(R Z6825 u46 46),Z2498,Z2498⟩,⟨Z3577,Z7688,Z3577,Z3577⟩⟩,⟨⟨(R u86 Z903 86),Z5197,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1833 4),(R Z6018 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5257,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z6114,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R (R Z7094 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),(R Z4382 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,Z5401,Z1172,Z1172⟩,⟨Z2062,Z6394,Z2062,Z2062⟩,⟨(R u121 Z2939 121),(R Z7304 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z461,Z4674,Z461,Z461⟩,⟨Z1435,(R Z5667 u106 106),Z1435,Z1435⟩,⟨Z2285,(R Z6662 u47 47),Z2285,Z2285⟩,⟨Z3373,(R Z7527 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z740 79),(R Z4848 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5809,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2623,(R (R Z6900 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3671,(R Z7760 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4011 u78 78) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5292,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1968,Z6190,Z1968,Z1968⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7144 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z281,Z4498,Z281,Z281⟩,⟨(R u96 Z1213 96),Z5417,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,Z6450,Z2082,Z2082⟩,⟨(R u58 (R u57 Z2956 57) 58),(R Z7359 u47 47),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨(R u4 Z548 4),Z4704,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R Z5714 u106 106),Z1485,Z1485⟩,⟨(R (R Z2398 u78 78) u109 109),Z6716,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3425,Z7598,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4867 u78 78) u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2669,Z6964,Z2669,Z2669⟩,⟨Z3726,(R Z7799 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4213 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1114 86),Z5311,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2008,Z6270,Z2008,Z2008⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4563 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R Z5544 u106 106),Z1288,Z1288⟩,⟨Z2222,(R Z6522 u47 47),Z2222,Z2222⟩,⟨(R (R Z3104 u122 122) u128 128),Z7428,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4732,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u86 Z1535 86),Z5748,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6764,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3500,(R (R Z7651 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4893 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨Z2706,Z6999,Z2706,Z2706⟩,⟨Z3784,(R (R Z7843 u46 46) u47 47),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4274 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1134,Z5368,Z1134,Z1134⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨(R Z2885 u64 64),Z7259,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z384,Z4595,Z384,Z384⟩,⟨(R Z1339 u122 122),Z5572,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2245,(R Z6586 u46 46),Z2245,Z2245⟩,⟨(R Z3258 u128 128),(R Z7470 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z657,(R Z4797 u78 78),Z657,Z657⟩,⟨(R u79 Z1595 79),(R Z5775 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2505 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3586,(R (R Z7704 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u27 Z935 27),Z5204,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1838 4),Z6034,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z7049 u46 46),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3895 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5265,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u53 Z2758 53),(R Z7114 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4398,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,Z5405,Z1179,Z1179⟩,⟨Z2067,Z6410,Z2067,Z2067⟩,⟨(R u121 Z2943 121),Z7321,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4680,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R Z5671 u106 106),Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R Z6678 u47 47),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3384,(R (R Z7560 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z744 79),(R Z4854 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1689 65),Z5815,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6919,Z2645,Z2645⟩,⟨Z3682,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5297,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z7160 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4510,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u86 Z1221 86),Z5525,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2151,(R Z6480 u46 46),Z2151,Z2151⟩,⟨(R u121 Z3036 121),(R Z7384 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4714,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,Z5720,Z1498,Z1498⟩,⟨Z2433,(R (R Z6730 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3441,(R (R Z7617 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R Z780 u15 15),(R Z4873 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1762 u106 106),Z5860,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,(R (R Z6970 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3733,(R (R Z7811 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4230,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1118 86),(R Z5330 u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2012,Z6286,Z2012,Z2012⟩,⟨(R u117 Z2847 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4567 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1305,(R Z5548 u106 106),Z1305,Z1305⟩,⟨Z2230,(R (R Z6532 u64 64) u128 128),Z2230,Z2230⟩,⟨Z3158,(R (R Z7443 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z595,(R Z4781 u78 78),Z595,Z595⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨Z2482,Z6781,Z2482,Z2482⟩,⟨Z3545,Z7661,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z851 65),(R Z4897 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨Z2713,(R (R Z7008 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3791,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1146,Z5372,Z1146,Z1146⟩,⟨Z2038,Z6342,Z2038,Z2038⟩,⟨Z2901,(R Z7274 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z398 1),Z4604,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1349 27),Z5576,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2254,Z6602,Z2254,Z2254⟩,⟨Z3263,(R Z7479 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z664,(R Z4819 u78 78),Z664,Z664⟩,⟨(R u96 Z1635 96),(R Z5781 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R (R Z7727 u46 46) u47 47),Z3594,Z3594⟩⟩,⟨⟨Z956,Z5223,Z956,Z956⟩,⟨(R u68 Z1854 68),Z6058,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z7062,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z5231,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R Z6086 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z7073,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4306,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,(R Z5380 u106 106),Z1158,Z1158⟩,⟨Z2053,Z6358,Z2053,Z2053⟩,⟨(R Z2909 u128 128),(R (R Z7287 u46 46) u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4613,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1397 27),Z5584,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2267,(R Z6638 u46 46),Z2267,Z2267⟩,⟨Z3341,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z733 79),(R Z4825 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1644 96),(R Z5787 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,(R (R Z6878 u46 46) u47 47),Z2602,Z2602⟩,⟨Z3633,(R (R Z7740 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5272 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z7128,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,Z4413,Z228,Z228⟩,⟨Z1192,Z5410,Z1192,Z1192⟩,⟨Z2073,Z6430,Z2073,Z2073⟩,⟨(R u58 (R u57 Z2949 57) 58),(R Z7339 u46 46),(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨Z493,Z4690,Z493,Z493⟩,⟨(R (R Z1469 u25 25) u61 61),Z5691,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R Z6694 u46 46),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3412,(R (R Z7577 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4859 u78 78) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1706,Z5843,Z1706,Z1706⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,⟨Z3692,(R Z7783 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4544,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1228 96),(R Z5532 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R (R Z2210 u41 41) u47 47) u59 59),Z6494,(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R Z2210 u41 41) u47 47) u59 59)⟩,⟨Z3086,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z566 4),Z4721,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨Z2444,Z6738,Z2444,Z2444⟩,⟨Z3471,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z791 79),(R Z4885 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1787,Z5866,Z1787,Z1787⟩,⟨Z2694,(R (R Z6981 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3741,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4246,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1124 86),Z5338,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2022,Z6302,Z2022,Z2022⟩,⟨Z2875,Z7238,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z367 68),(R Z4577 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z5556,Z1322,Z1322⟩,⟨Z2237,(R Z6554 u46 46),Z2237,Z2237⟩,⟨(R Z3209 u122 122),Z7451,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4789 u78 78) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1581 96),(R Z5759 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2491,(R (R Z6792 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3566,(R (R Z7682 u46 46) u47 47),Z3566,Z3566⟩⟩,⟨⟨Z888,(R Z4902 u78 78),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6006,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,(R Z7028 u47 47),Z2718,Z2718⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5248 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6102,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2750 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z4312,Z175,Z175⟩,⟨Z1163,Z5388,Z1163,Z1163⟩,⟨Z2059,Z6378,Z2059,Z2059⟩,⟨(R u121 Z2936 121),Z7297,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4656,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1431 96),Z5661,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,(R (R Z6652 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3355,(R Z7508 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z737 79),(R Z4842 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5802,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2610 u122 122),(R Z6897 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3644,(R Z7756 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4004 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z5281,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7136 u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4473 u106 106),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5414,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2079,Z6442,Z2079,Z2079⟩,⟨(R u58 (R u57 Z2953 57) 58),(R (R Z7352 u64 64) u128 128),(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨(R u79 Z532 79),Z4698,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z5710 u106 106),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3420,Z7588,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4864 u78 78) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,Z5849,Z1735,Z1735⟩,⟨Z2666,(R Z6956 u47 47),Z2666,Z2666⟩,⟨Z3721,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),Z5308,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2004,Z6250,Z2004,Z2004⟩,⟨(R u117 Z2834 117),Z7178,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4552,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z5540,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6510,Z2219,Z2219⟩,⟨(R (R Z3100 u122 122) u128 128),(R Z7419 u46 46),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4726,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),Z5744,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2448 u109 109),(R Z6745 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3493,(R (R Z7642 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u96 Z803 96),(R Z4890 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1802,Z5871,Z1802,Z1802⟩,⟨Z2700,(R (R Z6991 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3761,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4257,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1128 86),Z5360,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2027,Z6318,Z2027,Z2027⟩,⟨Z2882,Z7248,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z377 68),(R Z4584 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1336 u122 122),Z5568,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2241,(R (R Z6566 u64 64) u128 128),Z2241,Z2241⟩,⟨(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R Z7464 u46 46),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4794 u78 78),Z653,Z653⟩,⟨(R u96 Z1588 96),(R Z5771 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2501 u128 128),(R Z6826 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3579,(R Z7693 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R u86 Z908 86),(R Z5198 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5261,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z6118,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R Z7103 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4384 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,Z5402,Z1176,Z1176⟩,⟨Z2064,(R (R Z6398 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u121 Z2940 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z462,Z4676,Z462,Z462⟩,⟨(R u96 Z1438 96),(R Z5668 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z6666,Z2287,Z2287⟩,⟨Z3375,(R (R Z7530 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4849 u78 78) u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5812,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2634 u49 49) u59 59),Z6902,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z3674,(R (R Z7762 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4012 u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),Z5293,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,Z6194,Z1970,Z1970⟩,⟨Z2806,(R Z7148 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),Z4505,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),Z5521,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z6454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3026 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4706,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R Z5715 u106 106),Z1495,Z1495⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6719,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z757 79),(R Z4870 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1750,Z5856,Z1750,Z1750⟩,⟨Z2670,(R Z6967 u46 46),Z2670,Z2670⟩,⟨Z3727,Z7801,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4214 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1115 86),Z5312,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2009,Z6274,Z2009,Z2009⟩,⟨(R u117 Z2844 117),Z7195,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4564 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1299,(R Z5545 u106 106),Z1299,Z1299⟩,⟨Z2224,(R Z6524 u47 47),Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7430 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4768 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5749,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6769,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3539,(R Z7656 u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z840 65),(R Z4894 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z5962,Z1813,Z1813⟩,⟨Z2707,(R (R Z7000 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3786,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4276 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,Z5369,Z1135,Z1135⟩,⟨Z2032,(R Z6334 u46 46),Z2032,Z2032⟩,⟨Z2891,(R Z7261 u46 46),Z2891,Z2891⟩⟩,⟨⟨Z387,Z4596,Z387,Z387⟩,⟨(R Z1340 u122 122),Z5573,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2247,(R Z6588 u46 46),Z2247,Z2247⟩,⟨(R Z3259 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z658,(R Z4798 u78 78),Z658,Z658⟩,⟨(R u79 Z1599 79),(R Z5777 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2506 u128 128),Z6839,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3589,(R (R Z7722 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z940,Z5205,Z940,Z940⟩,⟨(R u68 Z1848 68),Z6042,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5266,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),Z6146,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7115 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4400,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,Z5406,Z1180,Z1180⟩,⟨Z2068,Z6414,Z2068,Z2068⟩,⟨(R u121 Z2944 121),Z7322,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4682,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1449,Z5675,Z1449,Z1449⟩,⟨(R Z2292 u106 106),Z6682,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3385,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z745 79),(R Z4855 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),Z5816,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z6928 u46 46),Z2646,Z2646⟩,⟨Z3683,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5298,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1974,(R Z6218 u46 46),Z1974,Z1974⟩,⟨(R u53 Z2810 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4513 u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5528,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u58 Z2152 58),(R Z6482 u47 47),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u121 Z3037 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4716,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z5723,Z1499,Z1499⟩,⟨(R u79 Z2434 79),Z6731,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3451,(R (R Z7622 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4874 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),Z5861,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,Z6976,Z2681,Z2681⟩,⟨Z3735,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4237,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1119 86),Z5333,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2013,(R (R Z6290 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u117 Z2848 117),Z7217,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4568 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u58 Z1307 58),(R Z5549 u106 106),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2233,Z6534,Z2233,Z2233⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7444,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4782 u78 78),Z599,Z599⟩,⟨(R u27 Z1564 27),(R Z5755 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2484,Z6783,Z2484,Z2484⟩,⟨Z3547,(R (R Z7672 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z859,(R Z4898 u78 78),Z859,Z859⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨Z2714,(R (R Z7015 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3792,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4294,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R Z5373 u106 106),Z1151,Z1151⟩,⟨Z2040,(R (R Z6346 u64 64) u128 128),Z2040,Z2040⟩,⟨Z2904,(R Z7275 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),Z4608,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1358 27),Z5577,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2255,Z6606,Z2255,Z2255⟩,⟨Z3319,(R (R Z7482 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z666,(R Z4820 u78 78),Z666,Z666⟩,⟨(R u96 Z1637 96),(R Z5783 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z964 u91 91),Z5224,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z6062,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7064 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27575 ok27575)
