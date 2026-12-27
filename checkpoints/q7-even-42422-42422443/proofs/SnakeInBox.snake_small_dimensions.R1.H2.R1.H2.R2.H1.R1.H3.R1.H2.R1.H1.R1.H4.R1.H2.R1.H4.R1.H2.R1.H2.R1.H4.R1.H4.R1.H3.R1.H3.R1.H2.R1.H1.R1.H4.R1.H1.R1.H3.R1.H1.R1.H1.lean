import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 90117) (lf 90117)) (node (lf 122606218076303) (lf 1135033558995271782) (lf 122606218076303) (lf 122606218076303)) (node (lf 1423205656064114732) (lf 1044959917515800588) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66527500754985) (lf 972865490508840982) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1253521) (lf 3375457) (lf 1253521) (lf 1253521)) (node (lf 3825606697) (lf 8855274920576303972398) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 124809066577952) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 999902482107170848) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 86870345056286) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 138550948364346) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 140752723771472) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 972881985733640252) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 14362386518) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740181) (lf 139654083887216) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311374549144) (lf 7010483402019495477262) (lf 119311374549144) (lf 119311374549144)) (lf 9445881521099734106302))) (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 10805829785) (lf 112160789856286) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 1153025968278323222) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3391851) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 981880382318870574) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1022413883576811558) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 6789194542823244169252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403111059) (lf 95666437783598) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 13690994764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080978823225868432) (lf 7674485122781442850828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023543) (lf 1153049060707205182) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308711) (lf 1135019264605880396) (lf 12819308711) (lf 12819308711)) (node (lf 1794253) (lf 1153024868229808142) (lf 1794253) (lf 1794253)) (lf 3211529))) (node (node (node (lf 1351813) (lf 3260741) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 981871588239163422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 1022401787874983958) (lf 5033746499) (lf 5033746499)) (node (lf 1941707) (lf 7231844337501482516506) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 3424633) (lf 13758505101) (lf 13758505101)) (node (lf 33538393350157) (lf 117659824472116) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 140754334122032) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419117745) (lf 8560081975002093977638) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47830836371475) (lf 918833289090400308) (lf 47830836371475) (lf 47830836371475)) (node (lf 1080961229026328744) (lf 119861129461846) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308434414017740820) (lf 1153012773467504652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1693419988264583224)) (node (node (lf 12684894349) (lf 1035940073541779532) (lf 12684894349) (lf 12684894349)) (node (lf 1515577) (lf 9298194958719975735382) (lf 1515577) (lf 1515577)) (node (lf 193520556703776) (lf 1153006176934510612) (lf 193520556703776) (lf 193520556703776)) (lf 3326223))) (node (node (node (lf 204805) (lf 3375445) (lf 204805) (lf 204805)) (node (lf 10847144907794660253702) (lf 11543543852) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112163609419908) (lf 1022413882771505178) (lf 112163609419908) (lf 112163609419908)) (node (lf 7584194605) (lf 1044953871141371930) (lf 7584194605) (lf 7584194605))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 1080962874132430900) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027415695) (lf 118760007295038) (lf 14027415695) (lf 14027415695)) (node (lf 811059) (lf 1153030368069730352) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 12482723847) (lf 3825410069) (lf 3825410069)) (node (lf 1466515) (lf 15435874400) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 5682272792713718054926) (lf 122609976631495) (lf 122609976631495)) (lf 17249050869)) (node (node (lf 34636696870935) (lf 119855693725786) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559963) (lf 1144052852273938552) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 8560226080294565445652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244321)))) (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 122608365592727) (lf 1144046255204073479) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107381) (lf 1022399588314824718) (lf 12685107381) (lf 12685107381)) (node (lf 66527500738633) (lf 999889287296352278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646745) (lf 3490145) (lf 1646745) (lf 1646745)) (node (lf 11879653543) (lf 117659421818926) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 140754333990944) (lf 7047094345) (lf 7047094345)) (node (lf 16175194343) (lf 1153025968949411872) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 918828890909671468) (lf 14027071633) (lf 14027071633)) (node (lf 97318524477583) (lf 8855401027962940342330) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 17181638755) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 8560226102284798001212) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368998033136959498) (lf 14630469639) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101716973625493) (lf 1035940071327039564) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064346) (lf 999887087736193038) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 141304291885296))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 10603986974) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 1022401787740766228) (lf 12819325103) (lf 12819325103)) (node (lf 892971) (lf 999907978994302998) (lf 892971) (lf 892971))) (node (node (lf 13624369291) (lf 3408241) (lf 13624369291) (lf 13624369291)) (node (lf 11611234467) (lf 9371909855430677545006) (lf 11611234467) (lf 11611234467)) (node (lf 12175256454401242972170) (lf 1022431475763118118) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132507192074417) (lf 1153018272636338212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 981880382318559239) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 13691191372) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933395) (lf 7231790286609372577804) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 140751985475652) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 16912523388) (lf 10805797005) (lf 10805797005)) (node (lf 16577405079) (lf 119853210615892) (lf 16577405079) (lf 16577405079)) (node (lf 14967070935) (lf 972885281181564942) (lf 14967070935) (lf 14967070935)) (lf 3326217))) (node (node (node (lf 188423) (lf 3260743) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 1035914783767707678) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1022418280549646358) (lf 14161600707) (lf 14161600707)) (node (lf 1958091) (lf 999895884634652698) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 126455917625396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432139) (lf 124809066774584) (lf 14027432139) (lf 14027432139)) (node (lf 9445818464107209818288) (lf 1153024869840420902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893331) (lf 981883683739484212) (lf 10268893331) (lf 10268893331)) (node (lf 1080961228892078224) (lf 131955757547606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1540295949585891398) (lf 972880883000770572) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1007707)) (node (node (lf 1220749) (lf 8926265428) (lf 1220749) (lf 1220749)) (node (lf 12416622745) (lf 1035947767908565082) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 6493992585651732906004) (lf 827491) (lf 827491)) (lf 3277077))) (node (node (node (lf 335897) (lf 3490133) (lf 335897) (lf 335897)) (node (lf 127005338427555) (lf 138550008840236) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736542807803314182) (lf 124809066528794) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8389501005) (lf 972867690203217952) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 131950321729543) (lf 3288473615) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 1035926878395613236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 1022425980218163268) (lf 16040730767) (lf 16040730767)) (node (lf 2056437) (lf 122060287639600) (lf 2056437) (lf 2056437))) (node (node (lf 12416393367) (lf 102263507550266) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286643) (lf 17046683744) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 7010438366023221690382) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131196)) (node (node (lf 105014166282395) (lf 119855693889626) (lf 105014166282395) (lf 105014166282395)) (node (lf 102816351084699) (lf 1022401787203895308) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805189808295) (lf 140752387735572) (lf 135805189808295) (lf 135805189808295)) (lf 3522851)))) (node (node (node (node (lf 548875) (lf 3309873) (lf 548875) (lf 548875)) (node (lf 8191210140627843104918) (lf 95668115193886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091067) (lf 1022408384407977998) (lf 16980091067) (lf 16980091067)) (node (lf 132506789404873) (lf 1153018271696814102) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3424613) (lf 1006739467) (lf 1006739467)) (node (lf 12416524453) (lf 126455514972206) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 1022420480512458788) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 8560226086891635212320) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1080958476085460999) (lf 1543675923) (lf 1543675923)) (node (lf 105015105904807) (lf 981886981401952314) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461164236816) (lf 17181687907) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566565) (lf 140752388063292) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698143899) (lf 1089636) (lf 14698143899) (lf 14698143899)) (node (lf 6936804533563976614036) (lf 981896877006602316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070931) (lf 1153012773601722382) (lf 14967070931) (lf 14967070931)) (lf 17249042672))) (node (node (node (lf 1597603) (lf 3244349) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 10604183582) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1022413882368851988) (lf 140200551866543) (lf 140200551866543)) (node (lf 909355) (lf 122060287426582) (lf 909355) (lf 909355))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 9298194936729743179822) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 140752723427366) (lf 13758980235) (lf 13758980235)) (node (lf 141303419347177) (lf 1153022670682914852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836929063844724740) (lf 1080959575597105159) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914795094032) (lf 14630469716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1153006176397639692) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 140752388227152) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684845205) (lf 17046741118) (lf 12684845205) (lf 12684845205)) (node (lf 16577454247) (lf 126451891093588) (lf 16577454247) (lf 16577454247)) (node (lf 14967070879) (lf 122060287361038) (lf 14967070879) (lf 14967070879)) (lf 3244301))) (node (node (node (lf 1237127) (lf 3375437) (lf 1237127) (lf 1237127)) (node (lf 774711505958748292) (lf 98967589650476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042021443) (lf 1022431474689376278) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056395) (lf 972881983451938842) (lf 2056395) (lf 2056395))) (node (node (lf 9961448981879765196806) (lf 3416479) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103915460059301) (lf 139650057355316) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906513101) (lf 1022431477239513148) (lf 15906513101) (lf 15906513101)) (node (lf 958563) (lf 1044953871946678310) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 1035926877187244039) (lf 14429642899) (lf 14429642899)) (node (lf 3959840803) (lf 14630518874) (lf 3959840803) (lf 3959840803)) (node (lf 122610110882003) (lf 1153030365653811212) (lf 122610110882003) (lf 122610110882003)) (lf 2056411)) (node (node (lf 1302559) (lf 139647037456468) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 126450683117664) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 972874286467776532) (lf 1859779) (lf 1859779)) (lf 3211543))) (node (node (node (lf 1187975) (lf 3490135) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 1080958476085919788) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1022408385615937568) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177933) (lf 7674638256163890004000) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 10603446279) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 12482936890) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 1044959921273897028) (lf 16040648847) (lf 16040648847)) (node (lf 2056439) (lf 140752387964976) (lf 2056439) (lf 2056439))) (node (node (lf 14563877013) (lf 13690830853) (lf 14563877013) (lf 14563877013)) (node (lf 33538930286629) (lf 16912449636) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 5903651735997144842254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720444884832141374)) (node (node (lf 122606352326807) (lf 126452897726564) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224218816401005428890) (lf 1022413881831981068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870067985174806694) (lf 7010456384819777716246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 1138821) (lf 1138821)) (node (lf 53328528793625) (lf 102265185058846) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980091053) (lf 1022425976594284558) (lf 16980091053) (lf 16980091053)) (node (lf 1080992019110232232) (lf 999902481436082198) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9597722763) (lf 3424615) (lf 9597722763) (lf 9597722763)) (node (lf 15637881001) (lf 139649654702126) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 124809066610724) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 1044957170078908448) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 9372026955618059157562) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948553) (lf 140754334580840) (lf 16174948553) (lf 16174948553)) (node (lf 7852564533) (lf 1153035866567475262) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 15436144742) (lf 14698111115) (lf 14698111115)) (node (lf 9002857884217955877012) (lf 8855473095452583051340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698504347) (lf 972878684111699982) (lf 14698504347) (lf 14698504347)) (lf 3416479))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 86869472346142) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 1022431474555158548) (lf 17114325151) (lf 17114325151)) (node (lf 109412288176133264657432618) (lf 140752387751958) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11610988683) (lf 3506547) (lf 11610988683) (lf 11610988683)) (node (lf 6862972516324592599178) (lf 7896044232040197341236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1022431476434206768) (lf 14698504387) (lf 14698504387)) (node (lf 132507057660081) (lf 1044953871812460580) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147925139) (lf 12080685108) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849681) (lf 16107044948) (lf 132503030849681) (lf 132503030849681)) (node (lf 46734814781461) (lf 6789140486433576091660) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023639) (lf 140753059430504) (lf 2023639) (lf 2023639))) (node (node (lf 1548443) (lf 981896874993221639) (lf 1548443) (lf 1548443)) (node (lf 1107989974287270038) (lf 1080981565830103126) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202699579551) (lf 1153049057485979662) (lf 140202699579551) (lf 140202699579551)) (lf 3162383))) (node (node (node (lf 139271) (lf 3211601) (lf 139271) (lf 139271)) (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1044959918186889238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 972891879056736282) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577765) (lf 98964100251700) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480269) (lf 140752723607612) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 972880885416689712) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 14630715482) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1044953870201847820) (lf 135804653084887) (lf 135804653084887)) (lf 14020088513050675347516)) (node (node (lf 18144022421519) (lf 117656670634070) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 131949449314404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 972880883537641492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395))) (node (node (node (lf 1187973) (lf 3473755) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 7896017207143898185774) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 855771896774901792) (lf 15503909063) (lf 15503909063)) (node (lf 15906480301) (lf 972878685319659552) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 86870478979102) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 12483067962) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 1044959921408114758) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056419) (lf 122060287705144) (lf 2056419) (lf 2056419))) (node (node (lf 7969822190145161576596) (lf 688133) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93091568025198314593337380) (lf 138553901154406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564376776) (lf 7305604285601620901902) (lf 14564376776) (lf 14564376776)) (lf 141304358887647)) (node (node (lf 87421577519247) (lf 1080990363332509798) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 1022424876948422668) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273498697) (lf 1153006177068728342) (lf 57731273498697) (lf 57731273498697)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (node (lf 122608365592731) (lf 1144040758115811430) (lf 122608365592731) (lf 122608365592731)) (node (lf 11658900734477227950124) (lf 140752723214348) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 66528037642341) (lf 999887088273063958) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 7046832169) (lf 837765196256067630) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 124809469231136) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 1153024869437767712) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 810742494416699399) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155307) (lf 139650460008506) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750395977) (lf 14899937379) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1153025970828460092) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 14362402902) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517816152213) (lf 16912449656) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564262040) (lf 7231844330904412749838) (lf 14564262040) (lf 14564262040)) (lf 9445881521099733975230))) (node (node (node (lf 1335431) (lf 3326265) (lf 1335431) (lf 1335431)) (node (lf 10805829777) (lf 10603888670) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705567) (lf 140752723230734) (lf 69823216705567) (lf 69823216705567)) (node (lf 893027) (lf 972885281718435862) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3457387) (lf 11476787339) (lf 11476787339)) (node (lf 3154468899) (lf 1035923578652622894) (lf 3154468899) (lf 3154468899)) (node (lf 6107537483) (lf 1022420480646676518) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992432) (lf 6936768495413189017636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 963865986695086126) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 13691027532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 972855594232954892) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 1153035866970128452) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073868939) (lf 1089656) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819308695) (lf 981902372551442516) (lf 12819308695) (lf 12819308695)) (node (lf 2072795) (lf 972881982646632462) (lf 2072795) (lf 2072795)) (lf 3227913))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 1144001175227203614) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 1941675) (lf 972865490777276442) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 119858847760436) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 1022420481854636088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014928) (lf 1153018272770555942) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256524826167014998022) (lf 98964972666932) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855234388183685070992) (lf 14362083414) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308434414017740820) (lf 7674638245168773726220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1693419988130267192)) (node (node (lf 1319053) (lf 1080976068271767559) (lf 1319053) (lf 1319053)) (node (lf 1405154423310975000) (lf 9371981935014948159574) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 23623114784) (lf 972865490374623252) (lf 23623114784) (lf 23623114784)) (lf 3178773))) (node (node (node (lf 204817) (lf 3391829) (lf 204817) (lf 204817)) (node (lf 11745435815) (lf 126455380754476) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1022420479841370138) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 140751985131546) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 98964100382772) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966988999) (lf 124809066823742) (lf 14966988999) (lf 14966988999)) (node (lf 679987) (lf 972891880533131312) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 12483354682) (lf 3825475609) (lf 3825475609)) (node (lf 12550824099) (lf 16107044960) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 5903633721598635327502) (lf 122609976631447) (lf 122609976631447)) (lf 17249050861)) (node (node (lf 34636696870927) (lf 119855827943514) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399648939) (lf 1022395190134030348) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798886) (lf 122060287410196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 122608365592719) (lf 1144052852743716988) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1022401787338113038) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500738601) (lf 972868789043773462) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646761) (lf 3514795) (lf 1646761) (lf 1646761)) (node (lf 12416524455) (lf 119858445107246) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022408385884373028) (lf 13490512069) (lf 13490512069)) (node (lf 17114734831) (lf 972885282389524512) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027202705) (lf 918828887084204039) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 963872582892437562) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 17181728984) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131109) (lf 1153035866433257532) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579283) (lf 14630838362) (lf 10671579283) (lf 10671579283)) (node (lf 134702591025317) (lf 963882477154910284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547386998810) (lf 1153009475066789902) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 17249059068))) (node (node (node (lf 1597579) (lf 3473723) (lf 1597579) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 10604019742) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325087) (lf 1022405086275698708) (lf 12819325087) (lf 12819325087)) (node (lf 909411) (lf 972891878788300822) (lf 909411) (lf 909411))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 95665565499438) (lf 12550774955) (lf 12550774955)) (node (lf 1679563) (lf 124809066627110) (lf 1679563) (lf 1679563)) (node (lf 141303419363537) (lf 6936804524210208047140) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7748434236364146507923) (lf 981880385338818606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 138552156323916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1153002877862707212) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 140751985492038) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894363) (lf 16912449543) (lf 12684894363) (lf 12684894363)) (node (lf 12819259543) (lf 1080983764853276756) (lf 12819259543) (lf 12819259543)) (node (lf 140202699612375) (lf 1153030365788028942) (lf 140202699612375) (lf 140202699612375)) (lf 3457291))) (node (node (node (lf 319495) (lf 3293511) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 9371981904228622581790) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 1022420479572934678) (lf 14161633475) (lf 14161633475)) (node (lf 1958059) (lf 1153018271965249562) (lf 1958059) (lf 1958059))) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 1044959920468590648) (lf 13758980237) (lf 13758980237)) (node (lf 9445818464106941382832) (lf 1153029267886997542) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118208171548823) (lf 98962757812231) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 14362280022) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891350) (lf 1153024868095590412) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 1007675)) (node (node (lf 1548437) (lf 8926298196) (lf 1548437) (lf 1548437)) (node (lf 101716906541208) (lf 119854821310554) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 972867689397911572) (lf 843875) (lf 843875)) (lf 3293461))) (node (node (node (lf 598041) (lf 3359063) (lf 598041) (lf 598041)) (node (lf 15503515811) (lf 139649520484396) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504451858438) (lf 124809469181978) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389500973) (lf 999889287967440928) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 810734803271188510) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 1080962874669400116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13624729743) (lf 1022431477776384068) (lf 13624729743) (lf 13624729743)) (node (lf 2007267) (lf 1044953872617766960) (lf 2007267) (lf 2007267))) (node (node (lf 14563877015) (lf 981886982408585274) (lf 14563877015) (lf 14563877015)) (node (lf 31339638579221) (lf 15435874404) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 7231799294908138962958) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 122606352326811) (lf 1144034161046044762) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227824150620029098) (lf 1022405085738827788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394310) (lf 1153049057888632852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 8191210140627843072142) (lf 783713202218582046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685058221) (lf 1022413881966198798) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404841) (lf 999900282412793878) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812045835) (lf 3457381) (lf 1812045835) (lf 1812045835)) (node (lf 15637749925) (lf 131953073193006) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 1022424878559035428) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1153035864554209312) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 94566926450732) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 9298140900131284402234) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 17181728990) (lf 14027432137) (lf 14027432137)) (node (lf 8389566549) (lf 1153049060572987452) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 819207) (lf 12550627475) (lf 12550627475)) (node (lf 9002857885867424759972) (lf 1035940071327170636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070923) (lf 972874286065123342) (lf 14967070923) (lf 14967070923)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 138549069316126) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 1022418280415428628) (lf 140200551866527) (lf 140200551866527)) (node (lf 811083) (lf 1044953870872936470) (lf 811083) (lf 811083))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 1080959576134516782) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 1022418282294476848) (lf 1663171) (lf 1663171)) (node (lf 132507057856721) (lf 972880884611383332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981044251920580612) (lf 95666438078510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914660876304) (lf 786516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 6493974566855176880140) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 127558248759400) (lf 2089207) (lf 2089207))) (node (node (lf 1269909) (lf 17046683655) (lf 1269909) (lf 1269909)) (node (lf 16577454231) (lf 131949449314388) (lf 16577454231) (lf 16577454231)) (node (lf 140202699612319) (lf 140751985033230) (lf 140202699612319) (lf 140202699612319)) (lf 3260685))) (node (node (node (lf 1368199) (lf 3440973) (lf 1368199) (lf 1368199)) (node (lf 810740302977712260) (lf 7527082324569524437036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 55531042054213) (lf 124809066496022) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056363) (lf 999903581216161818) (lf 2056363) (lf 2056363))) (node (node (lf 9961448981879698046982) (lf 3441021) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 95119232770189) (lf 9371864822732938641460) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 124809066807356) (lf 14027432077) (lf 14027432077)) (node (lf 958547) (lf 140751985229862) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 1035926879402246196) (lf 14429708439) (lf 14429708439)) (node (lf 3959840787) (lf 14630551642) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 972891878117212172) (lf 119311441748167) (lf 119311441748167)) (lf 2056379)) (node (node (lf 18144022454295) (lf 117656670470230) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064487963) (lf 1144046255204073568) (lf 33539064487963) (lf 33539064487963)) (node (lf 1859747) (lf 1153018271562596372) (lf 1859747) (lf 1859747)) (lf 3227927))) (node (node (node (lf 1253511) (lf 3359067) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 8855473077860397006892) (lf 2751782949) (lf 2751782949)) (node (lf 14430036163) (lf 1022413883174158368) (lf 14430036163) (lf 14430036163)) (node (lf 16175177901) (lf 972874287273082912) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 10604306462) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 117660227125306) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 140752723673156) (lf 16040845455) (lf 16040845455)) (node (lf 2023651) (lf 1153049059767681072) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 13691297868) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286613) (lf 17046683748) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 6493947546356924235790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884832075838)) (node (node (lf 105014166282383) (lf 131948912345095) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 1022418279878557708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 7231817313704694988822) (lf 1908841) (lf 1908841)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 1204357) (lf 1204357)) (node (lf 53328528793617) (lf 7527109338470707314718) (lf 53328528793617) (lf 53328528793617)) (node (lf 1135011022429913260) (lf 1022431474152505358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108541313192) (lf 1153024868766679062) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403029131) (lf 3457383) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 918829987132964910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 124809469263908) (lf 15638077641) (lf 15638077641)) (node (lf 1958063) (lf 140752387833888) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 11678031918) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 13690896460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 5682236762817187397644) (lf 16174948497) (lf 16174948497)) (node (lf 7852433461) (lf 122060287754302) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 16107044869) (lf 14698373275) (lf 14698373275)) (node (lf 9002857885867424645268) (lf 1035940072535146572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 1153022669206519822) (lf 122610245066907) (lf 122610245066907)) (lf 3514795))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 8043744273325080887326) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551768223) (lf 124809066479636) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958125) (lf 1153049058022850582) (lf 1958125) (lf 1958125))) (node (node (lf 13758472331) (lf 3252619) (lf 13758472331) (lf 13758472331)) (node (lf 1417261) (lf 9297996781644673400884) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 124809066709040) (lf 14698504331) (lf 14698504331)) (node (lf 141303419314385) (lf 140751985213476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147957909) (lf 12080021511) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833321) (lf 983124) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685304900) (lf 7231862344203410636812) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 66528440295481)) (node (node (lf 10805747853) (lf 981896878013235276) (lf 10805747853) (lf 10805747853)) (node (lf 1107986675349635222) (lf 117655798054998) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 17114587295) (lf 972859992816402452) (lf 17114587295) (lf 17114587295)) (lf 3211535))) (node (node (node (lf 204807) (lf 3244369) (lf 204807) (lf 204807)) (node (lf 56628003266595) (lf 117659287601196) (lf 56628003266595) (lf 56628003266595)) (node (lf 918844288368394372) (lf 140754333909014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584194661) (lf 8560226083593100328986) (lf 7584194661) (lf 7584194661))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 103915728511117) (lf 1144013269855010868) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 1022424880303865918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 1153024870511509552) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1144013270459334708) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 140751985016844) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756220)) (node (node (lf 34636831121431) (lf 1135024762163740679) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 138546787582052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 1153024868632461332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195163))) (node (node (node (lf 1253509) (lf 3490139) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1022421579755667488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 999900283083882528) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 963857190602063902) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 126456320278586) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 124809066971216) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056403) (lf 1044953873154637880) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1089620) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 139653412798566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311374549144) (lf 999883789201260558) (lf 119311374549144) (lf 119311374549144)) (lf 141304358887615)) (node (node (lf 105014032031895) (lf 1080990361923141639) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860077) (lf 1022431474018287628) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273498665) (lf 6493974572352735019030) (lf 57731273498665) (lf 57731273498665)) (lf 3309863))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 105014031999119) (lf 1144040757645852679) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064065580) (lf 140754333827084) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 62129454227529) (lf 1153009475603660822) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646737) (lf 3440993) (lf 1646737) (lf 1646737)) (node (lf 7046897705) (lf 112161863598126) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1044959918857977888) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 972881983854592032) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 11543814188) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510351) (lf 963872580610719802) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 15235530968) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 1153029269363392572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 14630469637) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447589) (lf 17046683768) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 7674566188674247294990) (lf 1794139) (lf 1794139)) (lf 9408965512754617893054))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 88521290481808) (lf 117658348077086) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216607263) (lf 140754333843470) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007725) (lf 999906879482658838) (lf 1007725) (lf 1007725))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 95665565368366) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 1022424878693253158) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510795824) (lf 972874287541518372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 963865986829303854) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1152999579327774732) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 122060287803460) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618172539877081226) (lf 1106040) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16577454265) (lf 117654187327572) (lf 16577454265) (lf 16577454265)) (node (lf 2072781) (lf 999903580410855438) (lf 2072781) (lf 2072781)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 1035914782559731742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1022408384944848918) (lf 13624713411) (lf 13624713411)) (node (lf 1958115) (lf 999887088541499418) (lf 1958115) (lf 1958115))) (node (node (lf 13758734477) (lf 3473785) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 12080382004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 1022424879901212728) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014896) (lf 8560118003799113007142) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84023517438318590189256710) (lf 98965106884660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 14362116182) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685190164) (lf 972874285930905612) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 1024123)) (node (node (lf 1548449) (lf 117656804573268) (lf 1548449) (lf 1548449)) (node (lf 1405189058262794264) (lf 1080981566367072342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 193520556703776) (lf 999887088138846228) (lf 193520556703776) (lf 193520556703776)) (lf 3195157))) (node (node (node (lf 335889) (lf 3424597) (lf 335889) (lf 335889)) (node (lf 15503532199) (lf 131952938975276) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 1022424877887946778) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693645) (lf 140752387784730) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 130303739076749) (lf 1144013269855141940) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 124809469476926) (lf 14027382927) (lf 14027382927)) (node (lf 111830139851395718072385586) (lf 999913478297354288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 918836587491065914) (lf 10268893333) (lf 10268893333)) (node (lf 12550824083) (lf 983136) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 6124994650483552600078) (lf 118211661586583) (lf 118211661586583)) (lf 17249050813)) (node (node (lf 34636696838159) (lf 1035947769988956250) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911276699) (lf 1022398488668962828) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563297027211302) (lf 1044953870738718740) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293473)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 7010483411371519295630) (lf 1144052852273938439) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 1022405085873045518) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642313) (lf 999890386807996438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 11677728814) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1022413883442593828) (lf 14027399367) (lf 14027399367)) (node (lf 1974511) (lf 972891879459389472) (lf 1974511) (lf 1974511))) (node (node (lf 7674638256168252850316) (lf 94564711235591) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458762415) (lf 9298122885732774887482) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192721) (lf 17181925592) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121131093) (lf 122060287737916) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671579275) (lf 1106016) (lf 10671579275) (lf 10671579275)) (node (lf 134702591025301) (lf 963882478497087564) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 972867688995258382) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304291885296))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 126454441230366) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1022407285298987028) (lf 17114325179) (lf 17114325179)) (node (lf 1007727) (lf 999913476552523798) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 8855473078959908634670) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 124809469280294) (lf 13758980291) (lf 13758980291)) (node (lf 141303419363505) (lf 972878685588095012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 95666437914670) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 139651667968076) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 999881590043754508) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 122060287901776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319067) (lf 16912539772) (lf 1319067) (lf 1319067)) (node (lf 12013854871) (lf 8053882964) (lf 12013854871) (lf 12013854871)) (node (lf 122610245099679) (lf 972891878251429902) (lf 122610245099679) (lf 122610245099679)) (lf 3178765))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 1080950780041494558) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1022424877619511318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 972878684917006362) (lf 1859787) (lf 1859787))) (node (node (lf 81604190059559036492267526) (lf 3375485) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 12080578612) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432133) (lf 140752723574840) (lf 14027432133) (lf 14027432133)) (node (lf 9445818463007429755056) (lf 1153035864956862502) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14429659287) (lf 98965107015732) (lf 14429659287) (lf 14429659287)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 972881982512414732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072827)) (node (node (lf 1548429) (lf 126452897726548) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 9371981937213971415130) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 1153011674492731412) (lf 811043) (lf 811043)) (lf 3326229))) (node (node (node (lf 598057) (lf 3408215) (lf 598057) (lf 598057)) (node (lf 15503581351) (lf 918828888695078956) (lf 15503581351) (lf 15503581351)) (node (lf 14430052551) (lf 1044959918455324698) (lf 14430052551) (lf 14430052551)) (node (lf 7315497005) (lf 972868789714862112) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 10603446277) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 9372026952319524274228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966939791) (lf 124809066872900) (lf 14966939791) (lf 14966939791)) (node (lf 2007251) (lf 140751985311792) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 1080966172666970119) (lf 10805780629) (lf 10805780629)) (node (lf 33538661834773) (lf 16107044964) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571270) (lf 999881590177972238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1720444884832141422)) (node (node (lf 88521357582479) (lf 1144034161180262490) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 1022407284762116108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 5903651740395191353366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 8191210140077751713934) (lf 6862999530218191224862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 1022420479036063758) (lf 139100905971885) (lf 139100905971885)) (node (lf 131957033582792) (lf 1153022669743390742) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1812062219) (lf 3506533) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 11677925422) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1022425978070679588) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 122060287508512) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 1144008871808172039) (lf 3422724115) (lf 3422724115)) (node (lf 105015105904783) (lf 1035930175722520634) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 17181925598) (lf 16174948557) (lf 16174948557)) (node (lf 8389566517) (lf 1153029269497610302) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 1106020) (lf 14698111123) (lf 14698111123)) (node (lf 9002857885867424759956) (lf 1080976068271964236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070875) (lf 999895883829346318) (lf 14967070875) (lf 14967070875)) (lf 3195139))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 12013854883) (lf 139648580960286) (lf 12013854883) (lf 12013854883)) (node (lf 12819226783) (lf 1022420479438716948) (lf 12819226783) (lf 12819226783)) (node (lf 811051) (lf 140751985098774) (lf 811051) (lf 811051))) (node (node (lf 9887797121270128132100) (lf 3424627) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550758563) (lf 1135002771931463726) (lf 12550758563) (lf 12550758563)) (node (lf 1794251) (lf 1022420481317765168) (lf 1794251) (lf 1794251)) (node (lf 132507057856689) (lf 1153024869706203172) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10182981059645284720644) (lf 1144009971790233646) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 132503030849709) (lf 819284) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 7674566187574735667212) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 17181688024) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684845197) (lf 17046757502) (lf 12684845197) (lf 12684845197)) (node (lf 855785096216887446) (lf 1144046255204073556) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 17114587351) (lf 1044957168870948878) (lf 17114587351) (lf 17114587351)) (lf 3293453))) (node (node (node (lf 1630343) (lf 3457357) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 102266124582956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55531042086981) (lf 124809469149206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 1153025968546758682) (lf 1663147) (lf 1663147))) (node (node (lf 10671497359) (lf 3473789) (lf 10671497359) (lf 10671497359)) (node (lf 103915728511141) (lf 98962758074420) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480325) (lf 124809469460540) (lf 15906480325) (lf 15906480325)) (node (lf 958515) (lf 8560118009296671146032) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 98964972961844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 126458467762266) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 1153035863212032012) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 18144022454287) (lf 1035945570965700694) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576115739) (lf 126451891093604) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139018789) (lf 972878684514353172) (lf 57731139018789) (lf 57731139018789)) (lf 3277079))) (node (node (node (lf 1384583) (lf 3391835) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 1035922480349102124) (lf 3288670247) (lf 3288670247)) (node (lf 15503777987) (lf 1022418281220735008) (lf 15503777987) (lf 15503777987)) (node (lf 16980484301) (lf 999895885037305888) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 918821194328277022) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 124809066889286) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023635) (lf 972880885953560632) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 13690830855) (lf 14563942553) (lf 14563942553)) (node (lf 31339638464533) (lf 131956831289446) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 7010456380421731205134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544902529086)) (node (node (lf 122606352326799) (lf 8926462052) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 1022420478901846028) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 972862191973908502) (lf 62129454243941) (lf 62129454243941)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 1335429) (lf 1335429)) (node (lf 1297054836638023696) (lf 837756397747126302) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1564735) (lf 124809066430478) (lf 1564735) (lf 1564735)) (node (lf 1080992019110232232) (lf 972881983183503382) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 918829989548884014) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1044959919126413348) (lf 15638143177) (lf 15638143177)) (node (lf 1974385) (lf 1153049058693939232) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 117661435084876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 5903597691702104670220) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980549813) (lf 140751985426494) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 16107217008) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819308723) (lf 9371981929517390020684) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956382669815962) (lf 972880883134988302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707))) (node (node (node (lf 1155205) (lf 3195205) (lf 1155205) (lf 1155205)) (node (lf 29140078370853) (lf 9298122870339612098590) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196232862) (lf 1044959918052671508) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1941731) (lf 6493974574551758274586) (lf 1941731) (lf 1941731))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1044959919931719728) (lf 1679437) (lf 1679437)) (node (lf 141303419314353) (lf 6789194543922755797030) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 810731505810817156) (lf 12080701492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030833297) (lf 16912449620) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 972867688861040652) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1693419988264583272)) (node (node (lf 12684894357) (lf 112156897542151) (lf 12684894357) (lf 12684894357)) (node (lf 1107989974287171734) (lf 1144031961552814166) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1144036915530088606) (lf 999881590580625428) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244303))) (node (node (node (lf 335879) (lf 3260753) (lf 335879) (lf 335879)) (node (lf 10846892702916925472774) (lf 119858310889516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 109964384813188) (lf 1022405086678351898) (lf 109964384813188) (lf 109964384813188)) (node (lf 8389533805) (lf 1153035864151556122) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 130304812916909) (lf 9371909858729212428340) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415751) (lf 936853182742134846) (lf 14027415751) (lf 14027415751)) (node (lf 1007667) (lf 1153025970023153712) (lf 1007667) (lf 1007667))) (node (node (lf 3825410071) (lf 12482723845) (lf 3825410071) (lf 3825410071)) (node (lf 1532083) (lf 139652607492186) (lf 1532083) (lf 1532083)) (node (lf 135804250415303) (lf 140752387670028) (lf 135804250415303) (lf 135804250415303)) (lf 1711436586065690684)) (node (node (lf 34636831121423) (lf 1144031962022789206) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178115550791936065562) (lf 1135033558257041510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 1153025968144105492) (lf 1892455) (lf 1892455)) (lf 3178785))) (node (node (node (lf 1384581) (lf 3539291) (lf 1384581) (lf 1384581)) (node (lf 3825541157) (lf 7896044228741662457902) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1022424878290599968) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1153022670414479392) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 981871589245796382) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 131953878499386) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 124809469624400) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056371) (lf 140751985377336) (lf 2056371) (lf 2056371))) (node (node (lf 32437673615379) (lf 688135) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916265447603) (lf 16107110512) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564376728) (lf 1153006176531857422) (lf 14564376728) (lf 14564376728)) (lf 141304358756543)) (node (node (lf 122606218076311) (lf 126452897874022) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810925) (lf 124809066414092) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 7010483406417541988374) (lf 66528037642343) (lf 66528037642343)) (lf 3375405))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 122606218043535) (lf 1144040758250029158) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 1022398488803180558) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454227497) (lf 972867689532129302) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1384601) (lf 3473761) (lf 1384601) (lf 1384601)) (node (lf 11342766245) (lf 11677630510) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 140752723378208) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 999903581618815008) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155303) (lf 102262635135034) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 127558584303720) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1153030368875036732) (lf 2007157) (lf 2007157))) (node (node (lf 10404224882845061103626) (lf 14630821978) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 134702859493557) (lf 139654889193596) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547387064394) (lf 972865489971970062) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 141304359002353))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 119857371365406) (lf 1335331) (lf 1335331)) (node (lf 1432213954964602910) (lf 1022399588717477908) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 893003) (lf 972886381230080022) (lf 893003) (lf 893003))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 11745468587) (lf 963865985822670894) (lf 11745468587) (lf 11745468587)) (node (lf 6107521035) (lf 1022425978204897318) (lf 6107521035) (lf 6107521035)) (node (lf 13577312604388730732592) (lf 8560081973902582349860) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 981880385204600878) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688749) (lf 131955086458956) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 6051198665889813790732) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 1044953873959944260) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797013) (lf 16912449541) (lf 10805797013) (lf 10805797013)) (node (lf 12416508055) (lf 117655797940308) (lf 12416508055) (lf 12416508055)) (node (lf 16913219788) (lf 1153025967741452302) (lf 16913219788) (lf 16913219788)) (lf 3293449))) (node (node (node (lf 122887) (lf 3211591) (lf 122887) (lf 122887)) (node (lf 95119098552483) (lf 86869472477214) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161584323) (lf 1022413882503069718) (lf 14161584323) (lf 14161584323)) (node (lf 2056431) (lf 1153009475872096282) (lf 2056431) (lf 2056431))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 12080414772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 1022431476971077688) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8892402629997261095088) (lf 1153022670817132582) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10256777027746147745798) (lf 963869285229969460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026295952) (lf 126458199326806) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1153018271025725452) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 12684796045) (lf 119855827861588) (lf 12684796045) (lf 12684796045)) (node (lf 12416622761) (lf 1135024762164019286) (lf 12416622761) (lf 12416622761)) (node (lf 193520556703776) (lf 1153009475469443092) (lf 193520556703776) (lf 193520556703776)) (lf 3227925))) (node (node (node (lf 598033) (lf 3473749) (lf 598033) (lf 598033)) (node (lf 11745419427) (lf 11543707692) (lf 11745419427) (lf 11745419427)) (node (lf 12027664485213765386246) (lf 1022431474957811738) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315693613) (lf 1153049058291286042) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 130304812884109) (lf 8855473082258443518004) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988943) (lf 140754334236734) (lf 14966988943) (lf 14966988943)) (node (lf 2023669) (lf 1153035865627951152) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 918836583665713159) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 16912449632) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 6493929531958414721038) (lf 135804653068487) (lf 135804653068487)) (lf 16980549821)) (node (node (lf 88521357615247) (lf 1035947770123173978) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911211163) (lf 1022399588180606988) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108608413863) (lf 140751985082388) (lf 128108608413863) (lf 128108608413863)) (lf 3359011)))) (node (node (node (node (lf 286731) (lf 3260721) (lf 286731) (lf 286731)) (node (lf 8191075032088930599054) (lf 94568603549726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 1022407284896333838) (lf 139100906021037) (lf 139100906021037)) (node (lf 108807456308923179341512744) (lf 999895884366217238) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3391845) (lf 1138699) (lf 1138699)) (node (lf 11879653541) (lf 11677761582) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1022418281489170468) (lf 14564270279) (lf 14564270279)) (node (lf 16175194287) (lf 999913477223612448) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1035922479140667399) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 9371909862027747311674) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 127558584352872) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121131061) (lf 140751985410108) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 819205) (lf 12550660251) (lf 12550660251)) (node (lf 103915996881045) (lf 8486484170782192386124) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 972868788506902542) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17249059056))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 131951999451166) (lf 11476967587) (lf 11476967587)) (node (lf 105015911243935) (lf 1022408384810631188) (lf 105015911243935) (lf 105015911243935)) (node (lf 909387) (lf 1153035863883120662) (lf 909387) (lf 909387))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 1035923579860729902) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 1044959919260631078) (lf 14698520779) (lf 14698520779)) (node (lf 132507191877809) (lf 8560118002699601379364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801155093) (lf 1035923580733145134) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 14362001492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134467) (lf 1153003977374351372) (lf 14430134467) (lf 14430134467)) (node (lf 17114783975) (lf 140751985573968) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 17046683653) (lf 10403094669) (lf 10403094669)) (node (lf 12819161239) (lf 1080990361923141716) (lf 12819161239) (lf 12819161239)) (node (lf 17114587355) (lf 1153035863346249742) (lf 17114587355) (lf 17114587355)) (lf 3195149))) (node (node (node (lf 1171591) (lf 3244363) (lf 1171591) (lf 1171591)) (node (lf 6641602578041397330052) (lf 95669054717996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1022425977131155478) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 1153024869035114522) (lf 1859755) (lf 1859755))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1022424880169648188) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 122060287557670) (lf 974965) (lf 974965))) (node (node (lf 10671546515) (lf 1035926879268028468) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 139652339056726) (lf 3557187619) (lf 3557187619)) (node (lf 1540295949585793046) (lf 1153025967607234572) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2089211)) (node (node (lf 846764701211852940) (lf 8926462036) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638710399027) (lf 1135026961187274842) (lf 34638710399027) (lf 34638710399027)) (node (lf 1892579) (lf 972868788909555732) (lf 1892579) (lf 1892579)) (lf 3162391))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 963864884968865836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503794375) (lf 1022407286104293408) (lf 15503794375) (lf 15503794375)) (node (lf 16980517101) (lf 999890387479085088) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 10604290078) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 112162668904506) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907023) (lf 124809469526084) (lf 14966907023) (lf 14966907023)) (node (lf 2007219) (lf 1044957171152650288) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 29140480991253) (lf 983140) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 1153003977508569102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902529086)) (node (node (lf 105014166282391) (lf 126452763508836) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150619963546) (lf 1022408384273760268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076843046387410583718) (lf 6493947550754970746902) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 98966650126366) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 1022424877082640398) (lf 16980091061) (lf 16980091061)) (node (lf 131957033582760) (lf 7010609507207108591638) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 80396297311661228071944203) (lf 3408231) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637815465) (lf 138550143057966) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 1022431475628900388) (lf 15638012101) (lf 15638012101)) (node (lf 2089199) (lf 140751985180704) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 810743599364210734) (lf 1812127763) (lf 1812127763)) (node (lf 105015105872015) (lf 1135009369001066554) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 140753059471464) (lf 14027432081) (lf 14027432081)) (node (lf 7852564565) (lf 999913479236878398) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 15436128358) (lf 12550627467) (lf 12550627467)) (node (lf 9002839869819446395028) (lf 112158239916108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 1153018271159943182) (lf 14698569883) (lf 14698569883)) (lf 3227907))) (node (node (node (lf 172037) (lf 3309887) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 963857187447930910) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 1022424877485293588) (lf 17114325167) (lf 17114325167)) (node (lf 614443) (lf 1044957169407819798) (lf 614443) (lf 614443))) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 1663115) (lf 1022424879364341808) (lf 1663115) (lf 1663115)) (node (lf 141303419347153) (lf 122060287541284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 837768495663366196) (lf 10268876947) (lf 10268876947)) (node (lf 132503030849705) (lf 15435874388) (lf 132503030849705) (lf 132503030849705)) (node (lf 981902380672499858) (lf 1153009474932572172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023655) (lf 140753059381352) (lf 2023655) (lf 2023655))) (node (node (lf 1269901) (lf 112159112200268) (lf 1269901) (lf 1269901)) (node (lf 1107989974287270054) (lf 9371927891819419615318) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14967038111) (lf 140752387686414) (lf 14967038111) (lf 14967038111)) (lf 3326221))) (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 810742502202318980) (lf 112161729380396) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 97926090784102505085681668) (lf 138003608682518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 1153030366593335322) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 97318390243469) (lf 1080962874132299828) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 1044959920737026108) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 1153022671488221232) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 98964099989511) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 131956025983066) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 122060287344652) (lf 122610110881991) (lf 122610110881991)) (lf 1711436586065756268)) (node (node (lf 34636831121435) (lf 1080981565829988359) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 1135033558256894052) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 1153022669609173012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293463))) (node (node (node (lf 1646727) (lf 3440987) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 98967723868206) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1022420480244023328) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 1153018272367902752) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 918821194462494750) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994343) (lf 12483035194) (lf 34637904994343) (lf 34637904994343)) (node (lf 999913480043151502) (lf 124809469542470) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023603) (lf 1153024871048380472) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 13691314252) (lf 14564139161) (lf 14564139161)) (node (lf 33538661720085) (lf 15436021862) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 7231817309306648477710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358953151)) (node (node (lf 122608365609119) (lf 139647037456484) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504365) (lf 1022421578413490188) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755045) (lf 999883789738131478) (lf 66527500755045) (lf 66527500755045)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 1297089471455625232) (lf 837756398820868126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 34638576082975) (lf 124809469083662) (lf 34638576082975) (lf 34638576082975)) (node (lf 131957033337000) (lf 999903580947726358) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13624254603) (lf 3359083) (lf 13624254603) (lf 13624254603)) (node (lf 3154485291) (lf 963865983540953134) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 140752723410980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454063665) (lf 8560036937906308562980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 918829990421299246) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 119860458373196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 6493893502061884063756) (lf 132505178579089) (lf 132505178579089)) (node (lf 16913440948) (lf 140752388079678) (lf 16913440948) (lf 16913440948))) (node (node (lf 120409073901723) (lf 16107044871) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416606359) (lf 1080976068808933452) (lf 12416606359) (lf 12416606359)) (node (lf 16980336845) (lf 999902480899211278) (lf 16980336845) (lf 16980336845)) (lf 3178761))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 9371909846634584522782) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 140752723279892) (lf 4765294659) (lf 4765294659)) (node (lf 2056429) (lf 7010483408616565243930) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 3408249) (lf 11611021453) (lf 11611021453)) (node (lf 26941055082509) (lf 12080283700) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 140752723509296) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 972874287675736102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 17046683732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287650685304852) (lf 1153011673955860492) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 13872496543863466164280)) (node (node (lf 1319061) (lf 1035940073407561804) (lf 1319061) (lf 1319061)) (node (lf 1107989973884518550) (lf 1035945570093285462) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 23623114832) (lf 1153003977911222292) (lf 23623114832) (lf 23623114832)) (lf 3260687))) (node (node (node (lf 598023) (lf 3342673) (lf 598023) (lf 598023)) (node (lf 10847144904496058220550) (lf 11543511084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112163408068740) (lf 1022407285701640218) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584194637) (lf 122060287459354) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745353871) (lf 3408255) (lf 11745353871) (lf 11745353871)) (node (lf 130304007577741) (lf 1035926877187637300) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989003) (lf 1022431477373730878) (lf 14966989003) (lf 14966989003)) (node (lf 811091) (lf 1153029268558086192) (lf 811091) (lf 811091))) (node (node (lf 2214797333) (lf 12483338298) (lf 2214797333) (lf 2214797333)) (node (lf 1466531) (lf 819296) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 1153049057351761932) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 17044242358287) (lf 1144031961552699399) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124557991190806554) (lf 9372081028500401651824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273252903) (lf 972886381095862292) (lf 57731273252903) (lf 57731273252903)) (lf 3211553))) (node (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 7046766629) (lf 8486340039101441851438) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 1022431475360464928) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 972880884342947872) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 86870344892446) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 12483231802) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 1044959922079203408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859795) (lf 140752388030520) (lf 1859795) (lf 1859795))) (node (node (lf 32437673615371) (lf 1106004) (lf 32437673615371) (lf 32437673615371)) (node (lf 101716973740197) (lf 138554572243056) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 6493974567954688507918) (lf 119311374549144) (lf 119311374549144)) (lf 9445881521099734106334)) (node (node (lf 105014032031887) (lf 1135033558256893959) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423171021246464044) (lf 124809469067276) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66527500755017) (lf 7231844335302459260950) (lf 66527500755017) (lf 66527500755017)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p32662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0284cc6890bd921ce43988dd212f22042df485190a2130a84ac35d076d224e45788928f73011c46487b9019d424e3a78753061610f23d1c8bb0f4601ba42dc85b00dd424650884211431417e037905f0481423e1cd83baa11b1c4433185c9072e0e5411c83f50bb21d64845c8911186234a844c7b91192421e3ee8fb0a10b05a40465083860e09ba3e7c8c90f9d41a60b990689167234445986e4a103420452a83f914a142061fd83fd156d41b683687d28f8b232c3e2507f8f5e1e8283ec7e1043d41ee0888144a0f320744065077970e108454b507580a2014c1df50738a361b22838c719116b230c45a86e4a0df23243dc506d91761f8242cc8590f5f232c3d7506b84120eea834c1070119419e084808ca0cb1ebc46587d0a0c7113c29d49e393c62784046506180de090c82fc7ed0f41216e3d188bb10b5417619e808c8fdf22ec3f7505b81fe023282cc1cd05d9415e0bb808ca0ab2dc43358a60a0a70a841fd83daa0a30cd4827c68f063d41360ae854aa0973d1438986270ead163e1ed882f0b1d41261df83b7024205a40aa5047831e3d462068f50a03b0d941b184ac905f20bc41d887c9ee33dc44394fd3820e089244fd01d0f0121be461886e8c7318e43508fd3113d236e41d882e913722bc44d482591b620943b7c7470ede1b6c1eb50459106170a821cf75119941063518325063540fe2958586a07b1d2c0c0858aa077042c290903981160d2281bc7530ed21bbc1f550359fb2195a819c8d1110540c639486830ed93f6e43a8fdaa05f185c816c295079540ae28a84f8a053125c04647d991921f62813c7e30f4b1e94037481d91762072410c87f10414096295854aa047179c30d50218ce21b0a80fc67f0f39407637b83eaa03719fc3b648a3914618e280cc68b0efd405e3399015896a4002809c7310efd12c63a9870306c60d94258859c8f331e644674fcd8e92128c3348fcca0230ac432b500f81be13ea3cec74910ea1e747ed500d831e15f2804c6792011402e155840d20130314177479d90e61db43ce86cf119a1d5a803c8dd10e53f6e3a4858b0b1218bc7ed47738e8e1dca802c4791bb122263468f9e90eb1d1446d88df0f3a1e64466887520091e6e3cd8888a00b162c2c486270da61d5a2bec75306ba10ac1f645798af202242be4345852e0cfa1a0c34501060d02801c73902a60efa453c8730f3a229c35245758e720efa2b7c5750dea15ba800c68d0cad3ffe25b84b300653ff63a387571f8e3fe27fdc4790e6a17c427f84f5062e03fc0704ff98e8e1ca4341876e8bcb172c2f24ff78b9e1a4c23c87350be13fd62558fd09fe71e1c3c04ff1886e1e027f7c5cf0ba609ba7f6cf490ed93fae3ce889f0c713e863398fa105d60cd4137487b8f3621ea7f4c8d110e93f9e25d84b1897200ca256c4b1095a00ca7f2c76d1edf3dbc43a4fe38e0a3f86054844b025200ca7efc40f0cee0baa7eec89911c13f6e36c876c9fb317442e980329faf14b42d6859c90ab22bc42a4fd58d463f0e46788d1115120163308fc30d4620147e9c8dd114d3f4633c8f9e9f9f128c3a38fcd91be1e6443a88db0f3a23343ab86d30b0d3f2e3a3876e9f931ce40a983b89f8f201c46d4fc58e0615da44cc8c311313f0e14f832705fd3d1e7a386389f83040c1a34fbf8c7221e445788a29f7b03141784fbb8a5a1ce42d681530aed1db63a3876c9f73161c262885190e623744284fb790e6201e46e88cc8eeb22bc40343018e8e0a9421083010eea201c45788e29f6b046409e43c5878a01bc40f87a5914a1e927d9c3610e0a04941dc439b80820a1c116825287230e44377839a9f6303b410e411d823e04743824faf86ae0faa7d6c73902a93cf61aa83b89bb31cdc79e436d9bb20dac1b68ef49bb337641b48dd49f5715442ac87049f5300fc0b7808c9f4f08b41284fa580a60a9c154826e9f473e7c32b875103493e86144828705d50c4618883e704660ae27cfc7530556195a7cec177093a3e627cdc6930956195a7ccc053051602327cbc28107853e561538679095e195a7c9c5670ac21c127c8c055092202327c7ce9d0d3e3a4a7c6c2db06913e2e2e7874f0e5e1c12450c49b0d76187236ec6e10dba1b6c31c85e31142234444b47ed91961fb27c4c17304493e1e0088005000201bc233879f108b23244224f858e8a3e0c2c583d910e61b543ce875f919a1d7a7c1c745104a20b43ce879b119a21ec2c4858b0da6189c3af4f8185560bc40db83f09eff126c0464f7d8c4618a437283d7116a230c4144f7b810215ea7bcc5250a913dde34d84fe9eeb23744124f739ec616fa7b8c8dd11013dbe3cc88de9edb054c10a4f3f9e7e16727aac5c90e32199c7aa4f6b86ae0e627b4c0ad04720bc27b3c7390e093d960c083de9ec73d044404f618eba18a41eb4f5f8ea214b42d484b50b393d7638a866b07fa1d627adc7470ee21dcc36786210eb13d6646f882791a2209a7abc34d07ad3d5611f85da9ea71d1c43988750f3a1e6446688df0eae18843b64f5185560fba7a7c181054a162437183de9e9b1d1c3b888df0f3221d4251866d1e961b7c2c34f4b8e8e1a1c14f876f1e9318e446f8f4791a222827a2c7490a4e161a7a1c74903020f6a7a0c8dd11b53cfe299853500653cf62e7869504da17c279dc7330f09185e04080870691185630a808b0c2d) (ReplayFast.packedGroup 6 0x21dc89485eaa27b1c2c295907aa2771a4439791398be217ac146861ea26f074c710513591ae1d5a899c87b11ca40c2898cfe90b0d44be38990e6a25b029427c512b893a3caa894c85f0be61cf2893c8b311bd44961e08392a24721ec372507b88aa41ea890c0a101c1447e3cc88bea23b05dc2c1511b8532186288cc70b0bee1cfa88bc2ab07e1411687d9044a22b10241f851138e1243ec45f8740a2231e843fa825ca21f14ac7a28549221b21bc43b510b8ff61e82884c2b107d5441e87f858aa20b1e843fd8330a20717dc81fc665207d41ee83d8fa0a203237c7f48fa0a1ff3edc3ac50fd8cd61d6287dcfe90f32234287cc4550a4a1c5c29d50f78f2a1eea87ac1470f9e1e5a879c1811cc543c61a683dea1df3dc42e150ed8bae43ae29d90e990d22252873c6690ead439638490e38cd2431c870cfb70ead437e34b9012a1bb155c2c050db8f3616fa863c52b215f128c2c3509f9b16076c6b7508d851e095a841c2970c3141ee29d9069909e21da829c70d0e79412e251858aa0931e843fd8332a07f11542eb4ffb8cee0d027f9c2a507bd3fc634b877e9f9f21bc2a444f78c9213da769ced30bbe3caa7dec44308f53ee643d85869f43128c7a24f8d8d263fea7c0c035213d3df63a2908c8b1f1d2c2c74f658e923ee27b0c7531f013d3e20f8f4e9eaf1d147b04f3f8542436a052c04f0149237683a904891a31d148254805864e2012465c0531f4123263a88f3e8c4b18947be489f8e9e227a461c65d1f9d0c06343830091831d2c7b248bb8b96431a45cc74f215d22de3a78ff091631d2c7ab48af809241ea456c0532105229614a9068904b1d1c41248a38e96414a44ec749207d224633c8fbc911f1d3c7f9488b82063e321edc74b07b5175e2e485d6826300dc09845e18b961782121c0390485091601c8244848300e412044598076116222bc03b08ad02ce01a80b2816b00d405a40af806a02ba058c035016102de01a80b6828f01240a34145809205120a1c0490285033602380cc819f011c06740d3808e034a068c04701a1097e025825e84bb012c12e4135806e04d2130c04b04c104ce01b813288d301342344467809a119a235c04d08d51dc63a387708bc7172c2f1486391a2218a435c8d1111d1ea646e87a88f4f23743d3485d91ba21aa420c8a510811fc645287f08f6722943d9480f914a203a3dfc8a50f7d2126452885c907f229442440179176005a41dc8bb107d1fe645d87f88fa722ec3e947c791761f1a115c83b0455200e41d880290e3222c4384869911621a242bc88b10ad21fe45788a2812f22bc04b4865915e22b242fc8c3118120564618814909f230c43248439186224241cc8391085213641c889c907b20e442f48379072213241ac87f106d204643f88348ff721fc40847f590fe1fea3f9c87f0fe51e5646587948fd3232c41e47db91961f6a3c9c8c90f251f9e46487f48dcb22e437247ab916e1b923d4c8b10dc912a642784a884571fa411547a78fce08aa04bc7ab012d01be3d4806e8f431e9c037479f8f4201ba3cbc79f00dd005e3cb80168f2b1e5400b43d78e960f5a1efc74b07bd0f663a583d887bb1d2c1ee47578e8a1d5a3aec7450eb9162e3a4858a8b0f1d242c345898e9216222c6c7490b1917662e485d88bb717242ed50c18ce6430285ec5d12179426e3a7909aa133173c84c4e418a2a390285dc6712175402e33c900a9ea31d4c7a850478ea6411a828c2a720a140663a79018a0271d3c8094fad80a23eb27dac03f1f693f7e1558fde9faf1d447eb4faf8ea63eba7d3c2871f4d0c46053831091430a64450426f80a609ba23dc05508f51e0e3a787828f031d3c3c0477f8e9e1dfa3c2c74f0f093cee3a78f3a84a3010412843f38ea60fca2cec7510b3908de2e98236889b174422645f18b9e17c20aac05102a9038602780e0818f00f4063413d807e04f22f7c5cf0bdd17b62e785ec8bd7173c2f5424f8082093a12bc04104ad094e020825284ab010412a445b8086116a22fc04308bd1176021845c88c3010c23043eb8ea60faa1f6c75307d90fbe3a983ee87e31d4c1f84f5d8e8a3d723b4c74d0ed12c4e3a28b128047010401150a98ce642a27f7c0531fdd436e1fd81811f063d0a69fc2c1057a34fa86cc1d30b851e4e3c98016814b038405180a50cad435e03781310f8a1e8286acb7f152e0c9c53450d388f617442248704a1a31c1409590caa19f193c15b82b50e0a433629785310065432e327864d01563f62835d06b076d43260138536a18f1a0c2f14b138e921d2c58950c58cce08fc16250c38ba6193c12982eca1830cf48394bc18e521cac5e04ab18d0e1a0c55850bf896e036c05550bd891e12542264e418d1a37fe25584fa804701d401182529b07360c6ff81df1c8142ee34685150d9141ce3469072a1733d0444650b7854a40ce21090b6919f40cc46750b78d0e201e3a28806878b05841e2475f8e22198c3a2875ea16b1c4433187598e8a1d62859c2ab05d9205e40b8801915e20023adc7450eb53d5e1528f56a1630b3432b50af885a426a412c52b0b11201e3ac8807104942b62ca81a48aa7154c38250ab807e01041ab8409073142a601e8041066a0a9c17650a79122230c3ff50a58c961b22851c23f192142861398caea0ff41fc037509f80de41fc05b509d80f201f419f509b8d16)) (q (ReplayFast.packedGroup 6 0x498e25a85b10b39498614782529fab3f543ab52279ffe489a92fc29104a149760838f88a4b707640ad9245022e1ef43e98144a053010c81452598ea61d3492bd081159e29a41fb8b00a4ab02640634ad98e2e1c643858ad8a4a7299c1fd8afea4a31c9c2a4524f8f5222f2926c6db07ad492e3a6874f0f1549261d283a12131491e08b8142a48b025406752438fa6050a920c27504c148fe39b85f0a47b1a1c1528806a47708a412f523981fa0c2c84980a4a46f020c04083caa46b43342b84fbd89163ef2919c85f11c148861148240a3db033c04a8c40a38b0b5c128519b8b4a1e2a8b4cc3d06ee327256bc30b01fa0cfa537c6630cd629ba04bc0970b42168c2ca922122d22dfc56b919b119a3d0490391eca337439c593516986ae10241f882b116fe47148cd916923d948869108b80a4631d4c1ae8f66a41f0d74907522f8a4a14fa916c69304d617c2915c13124531f143e852278d26195a912c6871f9536060ef8d80a447168c5ab52218b5e025a90fc35d077147fe8ff9194a43b0ac48e14097812e2d5a90dc7090eb5486638990fca42f0d7421683eca42b19948e352138f661f22908c081068d483e21482b107e548362248536898f128c263520b8e461dc2904d0cf07d5481e1ae8429237d48163958770a40709b41df485990b202ca900c12102a947fe2e1885d110147f636c862f0b0d46fe15891bf221147ee155840d07d547e647288d70ee61dc431086cf0ead47c6399842d0f0147be32583f29e870a947a151db88462bf204bd1f123b621ec4728097170216140e891ef0b79476e8ed8b38a3df40c48f751f78cee1da28fac35d0e09476e7d091daa3e32dfc04b8b810b0a07442de91f1167147ce39191b8a3e3451c87d872911be47be5ba84791bb247b68c28a92a3bf21f443d88db11ca477a8f5c2390bb147a6349873508f217aa8f3c72323c1479611f87190bb1478e0c091caa3c310943b851df88461dcc8eec7710c621b6c1ef5185884a35328aac3f911613536343877293371c4c3ad489f8e3a1da20d1c1a3113e1da204bcd4d15fa060404b85890a4e2ce204bc09716fa2d8c6a68afd1336267c3bc87330e9221dc803886f10be22042da8b490a561c9c2a490250b8616fc231848102b6086c59c91850e1a2dd48aa873ca3b7169459351858e1a213c29f885f0b961c9445a91710e821cf41a99184a3b30f041dc4097812e35345bf8afd116e2a4c59c82a5083e0604293858910fa236c8ea8f430daa0d341fa8acb0e3a2db43b4867520f62c9a45bc7330d3222da8ebc35f04dd475620f82a51181474e20f82a510fa236c46040978eaa1e4404b51d1854e0bba8e7c2a7063d17061538656812f35343998afd012e032e34b8780812f060459c85270b12401c440887d11b621dc437884f10f21c4c4cd899f0eaa161420e84371e7e2a4c53282a51e8623041fc86db06a60d442da8b490b4e2d8c25e8679018a12ac2a4853f0a7640940ac844f087e04c426d87c30f9214043c987b30b82129c065809701da02da8e6c18107b935368e6835d0e6610b483a874f236626745bf8b3916c61d943b0852707da0fac8678b7d02f615e45a4870d0b121c9c43b9007109e21bc44085a5036e14ec2a585bf0b862c9c25f81db1a9947361ae842d0eaa16142d38b6316721c4c29390fb1106473446988cd109e401c2c48f4502f612841f683f3039a190c2df853b0a02113c26d51cd8eb61d5c1fa866b07d60aac53251b3885a0d7439991b30f0129c6331866b14e1472e2938588a3931a642188784a38f11542ed51c58cd2198c5ca51c388123eba8d3c409234d47061ab90cf1f5d46fe0dc83f2a37b128c81e4f6f9ede162a8ddcfff0cad46e63ab8fc70ee146de86783f0a2bf1a4c8af51b58c66161a8d9c64b07e606e41f551b1813200ca8d7c66b0ead2b5e38a871315ad2ab63438aaca35b3d4c7ed51ab8e6a17b28d4c1b307e1469e1ab83eca34b21d43b8510da18e44342a551a383020f7c31b903ca343074c0eb8e1ca33f188c3ab519d90621f1c098519b8e121c4c5d951998f522332813d0270439465e04580870b054656292854aa06b1c248734fe38caa0bba44fc63b0c86227a0d1c6e70dde1e0432583ea8343068c0d083e720691dde3bd87771fc63e7a8c9c1750b06021411251918c561db28c7cfb70b15463623a8032a3170204290518986ae0e5288bc40d222d461e71881d91b610b8e1718656a30b04c414291838f8a1e7a8c0c71321ce3edc7d0517f8d36195a8bec5250a7545ee39587711ec6170a8bcc2ab07d545de1ab8704a2eb1c4c3ad9173919e170a8b8c84f10be22d429f836b0e8145be244828510b7216c287516d90f623943b8516b8e461c248a9516991be459e3cc8756a2cb198c3888756a1b31e6c2a590d90b11458e1558faea2c3092c17551478a4e451a8afc47909e94576389872b22b7453c2e15159888e116a8abc72f0d221dfa8aac5f30bd5454e7a985870c4e18bc3ab8fc70ed9454638d88b4a28f1c4c87d8f530b0e237c8a3514f910622043cc8f41229b1d5c310876ca2971c3439e88bf117a3fa48a4cf410b0e451e317876c90cf115433287170a4a14ec4338861112621742eb8549228b17cc23185eaa28721ec2c451419f8e1d6289fc86911ad436e86d88d6a253074c2a5510f8e121c9c8878f4508c6) (ReplayFast.packedGroup 6 0xaec3aa82ef05d606dc05f80b903924dbc9ca8c270c2a4d04149869d06ce0e5430d807708fa12747ec810f02560e8c0a7831b01c24d9c6258c31196a30d465180f304ea435a625c15f187530c69cd8c2f186209d49a34c27a706312c6508c27273a332c61e82912735309e0ab815b02be30ec61385830af24c8424c855b26d54e769b7939d186630dc6178c3126a2121c02580f306ce4e7e3d1883108094e769cd808b010e0a442c18cc8a737174c129836727364674089811118814e6e0288fd9021e46729ccc7cb272f204420253958c9e4e4437f87010dd6014c1cd8fd9072a0e9c0954c4ba6de335c65a8cc318c630d4667828301e64d440af8113090e0d9c09887c90f4a012c0248ca3074e312a9c1c7010ba61bac1e0839504a6008c04580871fb2160c0878cd302c60f049c1840510621f1c0988c3aa72703e404c80e0a723010401e82f0a71f057c9c0919da33a10129c6ccd70e02174c3758367072610148e2883318021ecc9c5c0ed2713024c05753878ba649829c2c1710b054e0e6648cd306e630ea575c1f506452ba65758ae8a7034e0461a837118594e061b9837519214dfe13f827919154df601d803919254dee244848719d5417e114905e826b04d43cf537981da03d45fd529180964a429bad36f187233ac5fd8ca902be121c0769374a6ef057c9bac04b04f24dce3d1879f0f6249f63e2927c826b1f1409a537189ae117a9b7c037007630da9b6c0fd06160d1a9b5c6450c9a13d286bc03721ad4da61c49350a6cf012c0238c10865b1a7c1964ca1994232f413a8cae99430a0c13c8ca0a673123c99c536582ee123c2c153638d7e446a9b0c08901160f2a9afc5cf17662eb42fa8bb0a6bb17d45bb535b8b9e2cec59a85f7166d2bae2fa8aeaa6b32afc563845515794d5e83780cca6ab1f743e78142a6a7173c14c861b01120f2a9a8c5d3069d4d3e7ba8812a69b331c66284bf17e54d2e2ea8c7ca693056c0a24c4f809a0124627534781e641229a2c0d509f54d0e3be878ea683174c99fc29304a543b6332845521d94cf62958588a677174422e50c380f2020c082810b21854ce62e785d10aae11ea196c2f906594cde3d780aea66b1334249845aa6670cec14c86c4a663327461e837519954cbe64785d519894a560829294a217442c195532d87360c6a1a7c29104a50a8e19a86c484b70a24137422b8546096c11d834f04550f6643e88db07b14cae3c39018a65306640ca8032a64f1a5c2dd8f3aa64b19fc3918fca824f049c0d250238922408a6d5c0491b5635ba811c28d20454c8e221845c9b5701346d58db3264305ac2af848f0afd15ae25a84fa8acb15942b58704a63f1f1409843ad9f5a0eb27dac1651f694c76116824e8bdf0a2414b85eea4a314ac928531b86ba1cdc1dc531986c60ad41f553178cf20bc2964c70b25914c56081810b09b53d8e3918f630b854c460cf84b126214c4e98783f0a623067c98783f289631c0c258530f8caa0ad415b88c8a61b10b479d530b853205cc1e55309895614548af5307805a094a982c66f0816227a981c8bd0e814c0639592ff8a56454a366d1410ed91b2e366863b0d954bf67db858ca5f71c9c97cc75725ef447c39e52f58b561e12970d2e10d4112c62ce84bb096115b6296856ca5e711e439a856ca5e31cac3b6507d8f4641f2977c6030e793e6e2e78f9aa3eb1d4c8fa52ed9e8240c2975c7870ed14ba6147833e8adf16dc0a9856ea5cf03bc19580af0f5e202a972d2c70e794b8e1ad811d07314b8642f88aaa5bf0d741f544c38986140436147ab90fe1eaa96ec89310f1215e42b8894a5b70a4c12b52d9892e118296bc87b11ae1d7296ac74f0e6608c2969c67f0cbe141435052d185420f5a967c5f3064a1a8a966c7370e09449647188e11126217c2ec873f04724492965c6f707254af695e88e290d721ac45452c98c06175a963c86b117d47ae44991eaa58b05d4961c10904494b061ad813907294afe17982ef04960ab401952bd90ca1a8a95dc13f1e794ae67a0876ca56f1c541fc87589ec73d8c3b651c18ea6470295ac7130ead4ace29080ff09fd4ac617e825ca55f0dd41204123824a048c38252ad89561a6c94747c1906e1f02955c69506354aa631d864909b5132e26c84cb0cad4a9e00a8458a54b0d8c15a83f0a54704c41e188210f954a863e787e7028609740e8929f85ea038294ec389027913f624e861a89ef13dc27e4e29809a0124714529b8d221e12196c7a10ff60cb294cc0870b014a5e08585209da73b4c79b529589a61482908c08724214a4e0a1801304b94a4613c8f809bff1a5c6ff528f8cf21702946c69f1e714a2e04a87b8a51307241784fd58cba3f52943c4830f454a1604583469f8b1ce40a98fc520054a0e39b869504da17b2940c6410caa0baa1dec27d007201240ae87a4876b0ef437b83b4a4ab03e492a527f824e1c12118c3550e0901b6118825280cf01ac033806d04821fcc3e587b524fb04c400680ae826701ac033800f002604ca93dc3a9073e1c121d6c3ad0e0949e63d880ae826702bc9098132a4ef044c09952758fe61f2a935c09124d549ce3d787baa45304c49148144a4e3110c22d526f86c200ca936d2430f7949ae06787bb0f5e02c2934c7010de60eea3b7c74b24d221fc41588e30edd49a636b86e124cf3f2c932cf5907ad))) (q (q (ReplayFast.packedGroup 6 0x12fc04888590a1d4cbe27084e90cad115e23f843f08ce115c3f48846a5231a5c3c2525b8e121d628e4c5b52391437e2da90dea33b111c22f430f89d613c432b4305860a0c3c32b50d783fa4802830c11306ea04c27bfc27707853dee0b5855b02a91e863d08821078532be02584830bbe1e843fa825e9947158c0928154991709f41e14c2f810a3dea122c27304520912614c10b1efd309e04a80cc97df02847ec4bd981ce496a059c64f01652ebe028805324d12e669c08c8f19860ddc619481181ce306a202c47d252a2542201c113233902ce178938705dd00562e882bb0b4a117c00a80b3080631f420281b3039231745f58093102202bc63f80e5181a139c6414405802a106420180b30cee1bac2d28769080a174422f8c7d0c9e0aec0db82ef17d6204463f86c1252e12646404811897e03c405b4405880610640e780b9002a19dc32793910dfe1c04640840502563f6403b84c180e6160a202c57900a205447ec44038cee1bac20c85a50c9e4e443b486f30c8a1bfc38085cf0ba60aec3aa874d035a070c0df82f105de0a3c6189387020e0d9c1ca8f8902e607445d7826f0bf61fcc1d190d100ee160c20288310fa6100c61489f71881100e2e8845f1a0e100c9ad897708aa2652201cc37189a044c0ac81428167005433b86eb0832193c9c887690de6191437f870105761d543a687b51022100c5ec82f105de0a3c9c38367016606b40df810709822e647c440b386ce02ca5ecc1b703863172201c7b10f8e005433b84190eaa2f640e180b9039231dc6158113080631d44a5c37302c204c2201c17b0c9e4e44201935112960baa201cc2b022631dc3da88110f621f1c15d8367080604c41e8815918f60e8c6214bd997de05ec3da8811002a19dc37584190c9e4e443b486f30c8a1bfc38082bb0e9a0bc41778beb09820a3c9c381bf02e6041c1b38bd897df05ec3da88110cee1bac20c864f27221da437986450dfe1c0415d874d015a0bc4177828f270e0d9c2608389039e05cc0838bd9844a2e665d78b9897ab03940674baf866a10d43c790750f0a07c40fa90d09733041c0b982250f6a204437986ff0e02173c2e986eb0eaa1d3413785fb0fe60e8c86880770b0610124fbc1590222050a202c40519a5255e4f88ff913ed1fce3798701077e41d40a790ca8bf71bcc38081f303da0efa260c6770c9e106417782f1270e0d9c3758701002a0aec3aa8395037e02ce2028c76802b19dc37584190b4a174422f85a30c9e4e443b485cf0ba60aec3aa8c2718621fcc178828f270e00540d98389027202cc66b8c63199e2fd4661803b090e03b49c58163050a1ec43d1804b008a328c865830904dd02ce33b84190c9e1fcc1788c27270e1d5437587690b4a168c147801503660d9c2e8845f057602cc6328bf901da024c20280af0f6620ca059c7550576106461385cf0cee1bac3b48c310c9e1fcc178828f270e16942d1801503660e2426083670ba2117c4ab86c1080a20c4419881d0f6602cc5f48c6701da12fc05b40b38166058c14283c281672fcc9a680ed012602ca260d38d18d900561b385cf1862085c2e8845f0e021bac15d81cf072a05ec26080150f1e17ec5cc8bf912af255c2e78bae9733174422f85cf173230dc4ab8baf96de2db45cdc5fd16d52e665cc8b9a973f0e8c6264b9b82be03b4057800d233917ee3798645180233c40768b99016e02bc25f809119fe3084085834709ce0c2c3c240158b9e30c42e982bb0d820cd44a8826f002a30046788cff01da12fc5cd4015a6de4dd407a85fb002a32949bb8c36802b03d42fd84bf002917ee5f28bef02be17ea00ac0f5002a2f945cdc0b717334e5c3da40158b9e057c00a8bef0bf7012c13c939e802b02dc3d887c7107604c400380151f02116430585fb173513062e78c310ba2117c2e982bb19ae30d46678bf5090e057c07684c10d820cd4668826f097e4a4465144c18ba2117c66783250b9e255c2608b99172612fc6688cd309324a5a5ccc5d108be333c4ab85fd172a12fc6698cd1114f05dc29cc4990b0513064ab85cf26be2f545e58b9717b214e433e84a30b1a12fc26088a692af173c4ab935f08aa2e7c570c5f51735255e30185f7173211545d747f38b9e19dc37584190ed2309c61885a50ba2117c32793910e020aec3aa81b70172072416b83990fe6255c4a58ae1270230bc66b8ccf15be17546484adf8b9e2b7a617d3810dd61c041cc938f021e24f47ec4ae18b9e330c6658c8f265e0ddc56fcadf15c617f457049578ba2117c61b86eb0e020e644a58c3327024d624a5c6ff0e020a541e5807302d204ac7ec47f38dd61c0420c8c2705ae19dc0e48399036e173c3b48c310b4a193c2e982bb0eaa0cec36088cb0fe6055c0b1815f079630ca3f9c5d108be2544850936f0fe630b461e8c37185e418461c47f38ba2117c4a890a121ae1bac380839926ce1fcc025894b06ee322a4a8d37b19e2121467f494b8b9e012c4ab894b12a217dc65750a1a6fe428464e53678ba2117c07a8c9719d60ddc9ac47f3a6de1e843d287f30f924d9c1bb8131002609029b3c6eb0e020e6462f8113271e323c1e58177193148861bb9220a1af4dbc66b8c91186a333c6518cd126fe4dec0af90618baa012c11480f520c130c635e8614984f19dc37584190b4a174422f864f2722191437f87010b9e) (ReplayFast.packedGroup 6 0x1c9439f4a7d94fa47a453f51ef86ba10b48f7930ca92310b4a21548f8f624e2a396c5cb0e5943a687485daa91b10d49014857825a14fa263c857098d522e29d88690dc952262968704a90f1c34a3c54858c6e0f6aa41c70d28a1520634d84b50cad51fe22a92c8a8fb09b41db547b8e6e09b41dd5437a50650dc6ec54798e4e1cf2a3bc0870c3d21ae43586a08c6718cc45a472d8e5a22d2a3ac25907820edaa12c359284951ce2938681054a1d2c32f94571f7e1b5c37083de8c6b1a4439785ec87bf1d2c43b887d116a236c31a83de9f7f128c7df542585525092a38c6410caa0bc2a20d441034951be020803d05d151b634c84371e7551ae06080bb01c151a6393854aa8cf00bc0d25465a4fe0692217c42f24394dfe0b4937ea8c7021c040833ea8c3040c0634fbf9f7e515aa2fc295067d367e70c81d91b3d51761bb8eaca2c7101c8b1545ba61e12c41f854598c062f72a2ac71708aa5154a2bc52709461632a2ad2dd0bb5514e34086a2a7a710a49e954518e4e1d02a27c05508ee00caa26c28b04dd44b6325864f0caa44b2955c26d2555480e39b9202a897149c2c6544982160d22a23c44b0a6d511604280e087df063c1f75443a5be192c79d5441805614daa1fc7490a4e22caa1ec32301fa0d22a1dc18f257950e60c7920ea57b0d7421583f2a01f1a6c8075131a5e214ac89888dea3d7180c385865b257a4c9419288e323d60baaa1bc2990922187aa1ac6730d914b2e37392caa2c30aa48b0543382d20552a18c26d0e6e4a0c1db85f307821cfa967c69506364b3c2f6542f85623eba989c19f262550b608c8154a8571a3c19a86730d8a0bac2f982392853198c38885d89fcf1c0c1ad8fe70b39509e13582369fa312bc7e8518f8946463c8b25425849608daa11c73702a611e48af8577245a14c47ff5421831e507e1ab9116a83b19cc15582eaa8370a6430f52bd8cfe196c99286032579506614f90c4a0831a54941826d0be641029ffd141119a18c49ff541785564b7aa0ac2a70ce6195aa09cf5d28233f1c8c248898ce612d4444531786ba0fc2930c679262e498417751078946441a415c7470d0e0a94210887f105621e41ef86e30b19503e0c8859ca06f19dc1559036a81b0ff414f83271eba4314401c80311b145068a08fcaa8174adc8219154a5a30d341fb92d0a44f173c91351b78ea646da904c753241106863a981a09f1b173c7c64caf84f232ba1c0c16f07014a8e0b092a2a19f1d4c86750d380aa434a7b2c4a31ec93d3e3a58f4ea8131c4c8be526d83be49b29dcc279277111ae075846aa59b3fbc96653d18e464f429fdc29909f941ee38b907a900b1a04402506780a2419a830c16120c14d7e0759244a667121c9af522184e64882115c5c904554abe3399332a4d70394935511984fa4aba3d3c725223117362e687a6a6af040c9fd51c98e624722861c63d21854b2632d92c8816718f4059529d82de4a72916c7372459471614791c494e3197453848bb8e5222ea457c159115d22b614488ac911f1a2c447488b852a222a404c0e906624d5c40448b98e6622e26d5c0471b554c8e2459322a64f10e49935407892a4cea94dc72f25353e9e0208fa6a80b1a6c06f8322a7cb10b496f501d86b64f92256c4ad203a064c1f85403866a4742a00c8db11b21d6a110c223044202329ffcf7507ad227e20a889ea7fb18843149266a0af0a5482b53fb851e0b5c1a453f9851e093a9fbc49b0d7e4fd614b861ea7e7022c042869b27e31a341a353ef8c8213ea9f6c69b09f14fae33986c6a7d303f489053e78c96195427f41338266019a613c1d5184d30a614b8c28815302a40538656a7cb0d6401953e38d1a12ac3388656a0cf059c83351778ea645da9f0d1171f3e4f7e0cb81931fb14f7633884ab1c824f6e18293d981fa02929b3c7410db214ea7e1cfc30d4949b69b3811724d90c8683787cf019e00340a143198642192c18c53d78856469a9eac8e70ee54f4e1ae9108a7a31c2436653cf8d1217aa9e6c5b30f051f660c487d90f854f2e2b48154a7931ebc9d153c7810e020c112527f825249fa9e2c09127894ee617e93b8a78b039405853c386c204aa9e0c2d30cad4efe114825ca77b00ec24287a4a777123c0465375806a03d441bc15b26e911ae0f180ce80df11ac41b806ea773177c13053b7891e05d486e53b5812603c483f93a4a7671acc30f4c8b86ea322a179c1750b050ba6174864305e54ec624e8582a59b00b4137836125994ebe0e482eea75b05dc2bfc49d0afd4d569aa821ca63f4c7c423538da71a04c29d5c6e707520e529d4c4430916116a9d3c4950af54e9607884bf01614e8e04980b0a7431cc42da9290a73f1204233539d853202329cdc175272f03ec112539582ea08925eac09117a94e3e0918154a71b1f149c1c7df04394e061d583b30e090e761d2839d0e094dfe14c83caa6f712642c05287809a4a1a9a6c01b004202321c5c019003e02321bfc38b06fe1c120fec1fd269949f63d7927ca6ef02040428582a6eb01240e99026888b111422d438d8532186a1c0c13d07020e3438252778d2617b204fc15f24ed027604e809f0cad4d362ad934ca6df12640b5855b0af5125e24b845ca63b0a1c98e536b8fc208729b3c1df24894d7e21f85df08d107fe0ff9120a6b70b741a0534d82d6480242cc48501d6)) (q (ReplayFast.packedGroup 6 0x189438692cf07aa10740a0842916d22a34391854082830f5431281410e1a2da4391881b083a2bdc5148ac5086a0fe41a68a8d27fa48f240dc7230e1a2bdc9ff8ac48fd3192c177414187aa4b3c312870d16d21c8c0a0841d145210d454685418d0e3f2c46f87992a71050631283d516d21c8c1b3841d0e1a15043b888e111be213c437885f0f32520ca4390e7028115060e8862507aa2da4391854111be1e6438690e716d2107457b843d1642535452f841329ce0a9c33c8b5f23d62d8a2a0c41d1f963fe434391c71685050614287270a4a1c34a348549209a050424183c32546206440d8541108a1fa421f84690bee11621ead2cf2a7a0f54a7b835d033654b45628a5f241e19ac1fe8a8d1f771a1c9e843d5a8263eec2bc953d0e464b3c31294f1168614941ea552b8e0649bc25c859c87ab1d143868af70f1628a468481910b42398c59083d52332439aa78cfbb0c4a15e43c58f1ca82754f496794f106ba066ca9691a7241e297c5629413151953c67dd953d0c4a15e457b878b08463c727ddd2cf2a363eea7fec1990976167245dc5f711753eee9678fbb2a7a18943868af70f163ff45144fbb9f7616b4a95819102a653c27fec4230b422c845af866908aa3ff478a8b6125b247a2a9ec62516d154ee14292a2a9ff19cc17751d98a4a21bc42f946923b2520a2f2c6830bc940ce1fd82a10cd640ca9ffc42307f20d349fe93ff256d4b3e3128b5129fe2da28e3ca8d200a2d82312cb670c4a471c95dc733085a4f328e3d1c70c4a10b41ae87330e1a2d445a1852721f61c9c43688bf0a961d048ecc13f23b1471e3129145885a4e827f2c57126ca15da7c6c34d054a0f725e8c60317a1189638692cf0c4a107421b8af716ce2a347c688b115893e365b3870d1f1a2d0c2d08b2121ce234c427940908aa2d7a7c6c439131a10742d58b5f0cc6451452f841322ca234c42f84b51ebe16840cc8b211f1a3f943d38b60a28b53544668f75114605ec7af4625a59e4aec8e38624a2031c9c292886f10be15248a294868c4b1c3457b8b6722022d0c5628a290a4a1c9c1fc834d29e62a3420f862528154aee96791c70e661c345b38b430a4a1c9c95d88d32a73439c2d08b20a9ab0fec90c52cfa59e10e457b8b6716a228a40c08b5f2a6e4592458c3f911614b3ea6a93a10e661c3457b8b6716a22b145a1852721f60fe41a6872710da22fc3ad85490e7a234c23185f3259e53045b055379f6e472aa6ad3a129a954d63998782a9ab1ccc5b38b51168653545af88d322c954ce7ba91ccaa63107ca05552f85120d0a538ca710ead3d0e20f8f42aa5b066c88b552b8e7214b40a985ad0ae154a62d5946ca4df0d7c937542b854e50aaa93d2d908c2124c36355258cca3f92a91c655097212ec9c88032aa43410c451551f8f221dfaa16c1b90b391e0e3c1942d0f09547629685ab0b39546e0cd8f5eaa33010401f8398aa2f1c7411854f18422123c17953cd8b5e4a4297ac73125e944062d99101279950b63458790a38f53c42d591018f221a2c79d4fe5878211543868843109e471c11c8391025a1512415c16528591eae8808770835706ac109476f9fca3e821e9c747054a1a1c415876f07a61eaa7b6c4351ed954560c091df0b11544e21a83350d1e037c8e744c38cca1154251868b0cde3e8443c889310aa130c81f5511a5b2118424986c2898717cc261550f90f63e828dac8b51fd246d2a86c68d0a2a1b1aa85c4112019542639b9098aa0f066c90755059d2e38d40e98e62aa070a1c1375501886a3cf27cac7510d1e3e52a00c40927a522c6a0088b0a0231a3c80853d7831e4f5aa7fc723228d50563479414a9fb12542c154fb85120cfaa7cd3dd217553de0cd91a6a9eb16cca6d54f38b5e51b2a78c7310b561e0a942c085250953be74b8db303b238d2a76c5af1fe14f3639984392799404e2d59012a9d71ccc3c054e98e6610e484d40c181820cfa05ec51501793c063be8f00a577217c43792baa9cf104ca6f52bba9060f0495d854aa9ab217c437872729a9539641791caa98b0d5c20494c4a9c71454a70c4ab09b5537e19a94dd854e4022a6ad025290604fca6a54db88723ceaa6cc49308c116e621c85b91e75535e2079416a9ab0f0479e54d3841a1df410754d18d2e4c32915c11102b248aa21dc43b299f16ec94854bd881652f2877d0ef2395533620893d2a9971044a64c2ab27c9531e192823905d151de9d8849d28ed53162189108a9870d5409d83c90729530634885eaa49f1c9c92794868b8319dc00a85c0a97f125423054b78e621a64a5b54bb8e1a51fc30194bb11261b64462873ca96f16e4a5b54bd886250ba219c433295552ee386845521d651fa7b8cf711f4152e634c94b788761e12a5ac2e903920e4283dc52720f544769b0911ca9671494a3454b182a214c409554af8e6e0eda05ec4ab0d1a19c427a8e41264602f426d40c38e72433a05ec0bd01860382a56c169205952ae0c791a6a9533edc8b254a78c9a1c127f3c3591fcd529634985eaa59f1c4c3a285250e5909a613492cea22b0d5c88a54a38d3613ea95ec19f257952860b0853ea93f014c02a85f0a93b17f4a43549b89461312a4cc19b283d525e11683baa92b08b413745e38cfa17f439285e28adb1cc42b65493885a458a284c50901da1a9431784c4a45748ac0a14a7f8bfa) (q (ReplayFast.packedGroup 6 0x1b8c36d83530a7e414ca9d874096d71bbc373947c94db1ad432b498f8dde263a4c9c037007615124c7d52d0b4229b2300d537256917fe0a0958706ce2dac4c9898f0c0244bc59185ff0b422d4a2ffc725222643ec44188bf0bfe414a300c725131e264c1b3870711a6235c42f879b20a61d042ffc6010bfe565e2e185bf02c603d43d04fd1a08a170c5a988830f3244bc95a8b231fa24152acac5af16a54a9e37390192b2a2d4a41dd1810a4e266c8d788d107fe21dc418884f0f8e20ec29f853b026212149535595a9ee1df4ac9c6ef0dda10240cd83f10caa1672ac8d11f225d0c6e18d8673066a098c36286c90936186aac7c67120213e565308b6d16a63e54591558d8ab615e2ac5c7250cba17f497c5589a8c63f4aac3c71d16e156165ac860316a5560e59c8b350c062cea5edc5fd0bea2f6aac0d1d92aff14147b9557d9f424b7490a557b8e261c8c8ad55798d2e13d2a63c48f08f51a9e32e86032852531c35350e18cd21b6436790e1215d47e67e691f90ee221ec36c90ae919f233c2e2546581525192a9ac10706913f6e43a8fdb234a1dcc43d86cf0c4244d29cec12101420692959c49b273948d66db81d91c71400e25a8f769f8b06449314f6d887254d2452c493256518ce0c88f5e88db1dcc87d88de8427054c39c85b70d36037c21a8f6d042618cc7e2826704c6400c91a856f0ae2029c2368703063e22941dc500382ea0234247849909ed3f1621a85b71f8a400ca028473056649ba319c0df0d3604240838632aaef11b427b557589ea13e406f85bcaae71b1c365866f0f15417e139905ea5271f4c3fc9292a7e303f49f893d8a0db41b44fb4caf845232baab8c55d09ed131e81f8455098d55be293853aa2471d24863852b224555b68f48b4ea04314543469020a2ff0ac48bf556ba852422c8b25569a0fe4e2aab3c4a310fd55961fc8ad0a0231d4c80855178e9a545aa40c751290111ae04a846aa42b1c5c90a45e58e521792a71c67129c517063a685c0a07f1c5c81f542786be509a8f2c66723c940de20790368eef1d4c3bb51258e1644928b8c70f22e1558e32f850510aa2194a4d82c10d4d5586373932aa9831cbca60555f8a2a13d2aaec41d111d0c1e18394fa8a1303cc284555b9fd222722a6c04d00921532aabd55722c955662fb9103258f4b1c82955578bee555a7bbc0df1eed4b8633e85fd25c1555e88f9052aaab031417452e1a5c2414a41ccacb14ee0c9c52847cd90721f34098555396e6180c5c05229822248a2aa8c2a507ad539e39a94e6aa9f1e648b24aeb83ee2baa151c6730d1e0a8aaa6c0d50219552e34684f8aa93141432f86a4aa8f19fc3505545a29e16fa8ddc68d2375550e2e486650e961a1c152887eaa8316dc979553f8e960a84330887ea5df1c2c97754698e9a51a2a9ec70b0cca176244fc677113d54e634d91ce86370a9c34783350635548632a831ca9e31b7c2c654e788f215daa6ac2a70639529616582d90cad11c630887350d1211c42f5548b8b921154a45547385560cfaa34c69b0b81515e7e39164a887149445a54138ce61b12899c70d08aa44ca9ffc2a9267d4ff63449100a69f513c2f852cf8cba1d5a8ccc5c923324592933c4730899493e2c185728e7f1cfc992523d82d64ec2134c2af04d1052e0a593b0a2cf459c45f456d8b5615b2899c60325ca4b221f7c41107dd440e3869102904b44cc41251eb8bfa17821e9c1530e721bb437783d2a3b31c8c80d51c78cfe4bc28dac7490eda23848da88dea18b1c34292924ea14f173c834c6151a2d413685390c49f931cdca524b5f869a0a8411f83dd269e0dea5a8c787117121162108687054a499a2f1c52d24610f4e7f28fc882832d441e985e30e46050457b841127a6542c5468a2923c2237c7f48fa110892d46826814094bf212440f43d387a6168c0a04897916a21dc2c347ab8a7e41a42c3473f8c061b76391870d11c2217c39e4633a01e0f5632a831e87a72d441e98141083a178c39185a50f562c821e9cb510bc61c8c0a083d30cfe16943b78b2087a72d441e98ac5069a05042d28b210a4e178c39187470e1a2d7c2e488b510ee3e821e9cb510282169459083d30c662d0a1e9c3550e1a178c3918b5107aa28a429387471f92400c1e0825907a62d7c2e488b3112e22fc45d873f16c217cc8f443d382822d8c38685e30e462d442d28b2107aa28a425185270dc22d7c33286dd151a10841e946dd964219941aa900304b2054c5a884a32a26480c52f8b6105421a0c2fb86dc94ff3dd444645e396d24c9c0a085e3168641342d28b210c6744f45af43df83021d2c8ea83df105218cc2c646258e3a105c3b445e38bc610dc54686250282413420e8a290e1a06047e78a7f16c53f3e3c390de8bc728a439981410bc63f3c57b835d0822485c2d1944302f62d4429385b51686476443b85889f9f2a344478b6314521c347e7904d8b462d427e7c41f030229fea3988458b4a2c822f1c7330282223c5b1869927422d0c2f193cd16a1178e39385250282533457b874b0e9a06042f18ac5069a211441488770b1a18dc25091cd0b820fdc52f48458a4a1c34880872d16c1178e0a0870d0b4a0d54590945710ee217c43c889b28622d842f1947514fd206e1fd9521243118962168af681971ccc065414182822d9a2a0cfcf11c10f5629395148283) (ReplayFast.packedGroup 6 0x29f42ff86630e46288c21191b89253198c85b8a868bff2bc438e8b3d1252288a2d6c41d084a4874543442f885e16b42ff8a7d12530f4c39180bd0e0e198c8b291b9119a10742128f4120622a1c1c3c6ef22120e1c59b45ff885e16b420493d312520f4c39180bd0e3a0d9c383898f0ee22384472884f10de217c3cd899320a61d042f986090bee182cacb804913fe52cc2ff498f8e3a109454b492987a61c8c05e83670e0e1bbc331924d228e46e48a788d3083a1094427885f29ee46fc4c990530e8224a44c749db8e46476491992ee8bff47a44ed45ad885e02f42d688df0f3245942ff8a7d8e3a2cf22ffc42f0b5a23943cd88df0f32238405e924d07a602f442f872320a6182c30487070e82213c38e8367132626acacb45ad87a61c8c38e86e720621db43b891850c4219ec2118af1160216b446992b48b5b2bec42f910120a617cc9418a7c885f02f438e842f11be1e645198663256a288a217c3d30e4640c43b687710c421a1c20e83d30e3a1c1c3778a2d1466288c50885ff25690f4e588940115fe0f4c7a780bd245a16b485a88cd1eea3d0479c842314610f4e5888f4f017a48b42d690b5119a3dd47a08707085e2bfc82a93011e7210745a585b707a541563768fc516b12c462d68b111e9e02f491690b5119a3d048874b119e9e02f491685ad216a23347a086630e0e1bb4818918d162241549808aaf154e052e2db814aa31b42dc54a50558d0e1dcc20e9055031e2bfa588cfc527ae2c422d6cf4f245a02f433192a716764ad44668f410b5a2a5457f8bc58d0e46322d6d2a715fe3d3c05e866316764ad446a889307ea2f142d6871d07f61e2ca158a66a54f2cec1fa93d71e9e02f4331922d256a23347a093d3221d493633192b4a45b2f145c2518d88421dca88fc2a108460f6a79fd4e708f2457c91681511ffd3ce63b987710c6249325e2cbc516b23ce42d680bd1e9e198c38386ed0dd61ba43738b3b279a16bc25a841d1f8a167495a817b11a6233440d884f1eea299ca0a8a9517163fcc59486e308aa14ea79ccbc50dda2bfc5ac85af096a066c2ce4bc5a64e28c47a7870716763ce479f8bc5083a46bc4669007239605ec82ad1a715fd3ce62938f4f1e7202f279fcb3b14ce2bfc2d680bd0dd61ba415593e320f62ca279cc181295216225e2cf4f1e7e2cec57f94c50b5a3d3c0e88707178a46bc466900723963e840bd8b2917161df48d34bc5917216b22b6c473089a52fc2b64bb38b6a2e2e28a84ab0d1a390427a946b2646538a2a1c52708aa150a2d6c5ad16752dae2fa8a488b5b1c742d68b829567185479c4a3984b249da2d6c0bd16fa196c95a8b8b16fa19fc4668f410eda1cac5a58b8b16fa19fc4668f410ee628e420e8ab30b5a0f4a559ca31083a2e2c8189185152a2dac5bb4a3994722d62526d165017928e65c586ed0dce3d3c51c8bb31fa2451c5e2872921f62dd446f869323d211e48029139156612748c29541149928e67a780bd1472459482a88d494732e2c7a780bd0e0e1bb43739301174e45944668f4120622ec434991e908f2401489c8aa5093a4614aa08a38a0ab219482a85011e9e2e2c05e9165119a401c7a284a121f6237c8a387291fa22d2c5bb915f200a16dc887ca95230a28c282acb8b1e9e19fc8a38729017a198c7e886a10be62d2c8f48b7690a3196c22a84a31f4214144284fd18e56451a7cac67f0ee52e2e5c580bd1e9e198c5c2871d0dce1a5c3c88b3b29da1e0495a8b59119a401c8e58181085a2bfa5c5cb8b14613d3e38e8b82977340fc845875897172e2c5c24b6ba86e2daa5c5c71d0dce1e442dd8ff094df044c468c15f27192136349826b09f613d406d918c817b02f45b748238b5e2342307d0071eea3d3a05ec0bd166917fe88f9430817b561c2ff80bd0e46183c32e92b511a6217c82985f325062132307c60f151e561c05e88230e0e46bc8978723228e1bac7ca4823904621324c7c2850b7e1224acb484d8c1e2a3a411c0bd0e46234c42f90530be64a0c2ff460f817a1a1c0a095870e4617fc2ee83670e0e55ec3b6914f11c2237c2df885f0f32414c3a092b5050a12240b1865d0c1e0f0c426882291a312d42ce483b88524f4c1c3c38716d50c4624882930c3d02f60a08b73017a565418847cd8cba4ad2188cb730bfe02f441d8af916a6455c38e929b0f2251b420e86e70d22527cac386ed0dd61ba425a859d02f6206c3e694c10bda11d413588d10d6e1b0432b8311037251bc99448d1896a13ec0ff807926511f3625a86bb0d621af427d84f503fe11d403c80f90372065495f8a60817b561c05e9044829747a4aa0814b29cd02f65b985ff11a2455cac386910e3a1f3489792b529b651b43c88b23017a41523e6d58706ce1c1c3e648d1ab0e0d9c383904511a21f3646690070f992346ac385ff16e6460429386910e0e1b9c95a88d10c4e21dc887884f0a76113c2da865d177229bc5c580c529c520ee5b9883b2b2a3f4241dd587131e2334383888110c20f341b385270a7e170c2df815f10753f465b985ff0e3a455c9538790931f401cac385ff16e61a4438e86eb131e3f44ac383670e0e2d4c3e6c52721f623448e58fa10b0e220c46984a50b7e213c29d853f090a044c0af87cd08b1263eac386e70bfe2dcc34887072a764404469898eaa772d142d59592931f44bc8d7898ea8fb))))) (q (q (q (ReplayFast.packedGroup 6 0x2f41e9860b14fa180c34e866300c201bc22bd2fb160a052e3c890de80df1c1c05e83d314fa2acc301866300c21bb4037916511aa234c46688931136219442f9007259251e40a586a10a0a2a6c42d8b8908ae1782037c06f017a0f4c3538a7c80df29f405e91650e0e1c7405e83d314fa180c34e80610dce234c42f9479107601bc34b951e829718bc33e868115462a8454f814b207a284a353c6030cf2104c062916511aa224c43292c928521a9c22782390a0251c426d4ab38d3a018438e86e715531e44a764a3f8c162bc2451c3fb1146281682190b493bf455c559456d896a15b2431c3e7261d20ee7ea8a588c1729f4305806107a602f438e87070cc61e44ac192fb21be2cba305c71d167a018434583d3017a0d9c383897912fa2ccc3058b2f0b6a4c32305d16511ae1e6c469885f0cc61c9c97d86090c16565c3a0406f8b6a2a7a030c06100de2cfa3bac3fb14d5178639286850bc11d0e339940280df018403791488a27149c32d88c5117e231c44988651fd2218c3cd85d70bb2161c2c4853f0b7e170c229862f0226143410c86a3026209ec8c142ff8432086c3d0406f817a459405e86630eea442403083d306ce1c1c46a88d311ae224c42f879b2852175c01c845300de28245e987431752565a037c3d325e61b6496c8b9d017a198c884870711aa224c2eb8453285200e4469885f290e2334803884f0eea0bfc030871d0dce2c44317867b0d0228143c481410e86277c5d485a10a2601bc5db883b0b19144e7a28bcc80df11e48f485f1051a187c289849d1e5e3cac286806e9077018451f8bc31552060441d8b0e96230f4c97986d925b24424469885f290e213c46a886511261dd405e83670e0e28144ef8b110e852816a50874293bf018438e86e7009a28144ef847923d21a4c89c878922552c4633186a30d4203dca14827b1622175a979d1090e0e4bdc1e94b11a77a207c58852d9817a496c1e94b9d817a442438388d310be201403083d313722e74392873ca4b71c94aab518da07e224c46290530db243b25dcc22f05712936a3d843c93ff073426d42ff85fe1dd61e9918d017a198c95a910911aa224c38388d3109e217c3a194290bae113c39e86d90a7e08e41e0812d07220fd43ba81cd29c520164ff903e8eeb02f4331910900c20f4c3838bb913722e7492d872525ed0bfe96c8061169e01845c0815307a6442403087070dce2934469885f0e860f0479e82ff086a2a6217fca4d11a6054c03086e71e7a10ac58182a52212054c3738f3d083a1bbc1dd8259100a1a0405e83d3231a297c33180610e0e210c42f85d90e7a08e436d8b2d14d6293446a88cd0eea3dd417f83d7064a0fd4aaa4a4d949a463296cc0610e3a2e1c05e83d32212521c95cd54f117d48f633886eb0dd214549f194e30d8e08cc04e82cf057144268c685f300c248f459f91092ad94a9e2559314a47b02f41e985f700c22dea916c7271ef1478e07e830929f5463603091498e3a2e1a884c06107a602f4373916511a6217ca4393fd2aa526e60308b2d10b74c9c51083d310b6259e0a08b1a90b72c6c383910f07a602f492688d3109e264c46b879b119a401c348910906ce1b9c88085c30b7e086c10c914922961824301860b10b626e48f18966a2974934469884f1326235c3cd885f11aa224c33190530bae50a43a186d908a609f429f9597000e4a8a8a4c6ed2292415458e51498b562c72887c71d1655442638e910916553f563018681064e3f52884c061165a02f458d910f085a459446690072212472a887c42d29ee2c7a884c17b234d42e65a6905516f1226644c8ff8a16f1a4c37686e708ea113496c85eaa0ab47a4979923d29cd3d3e22a912f227e5022588cba90785297ea3f89ffa11644ba2ffc71d16b510be34684f480c30f4c2ff80bd00c20e1ea2b91d880c317fc05e916507a61c8c2ff88cd1e82235c3cd88d310be23544498a5f070e12f421780bd06ce1c1c3768b110a8e01847e289fe80c301843a04b1187a61c8c3b6868714be10bc543897b12fe084c597406b859203bc162406197522c44035805b00c2565a5d4c60b04fa50a2588c3c3103e2124588873c974b2e942e280f301da0b1a5d2c0f701e20b1a588c6090b7e170c07a850e94bf0f4c2ff80bd0cc60e1c25e872306ce1c1c58891d902824ad4abd88d3229e16fc42f80f50e821cf40b186090c160f0c52f850e962302f4a2b85fe9253401c8a445ff8e3a0f4c1c38b3d0bfe2d3429280bd13b62dfc4948b5b0e461dac3c590210be6452a494c71d0bfe10bc3b5878b0af216c479a45ff8e3a0e1c21783d30ed602f43c589db16fe054c37786ed0dce145425585b70d1a408427a8fe520460eea1c3c0bd0e3a0e1c5958b3d0bfe41ec5ad4899a172440a1c3c3870bff10bc3768fc4870f0f4c05e8663085e1c8c38383870bfe2c6c4bd897f15e22cc48c790e523720f445978213125117fe1c383d3017a198c39187070dde263c8a38b1f16aa2bd489791b911a61074210885f28622a2a1c3c3d30e4602f41e68387131e451c58f8b55225e2264466868725710e1e1e9842f0e462c6c598842b1f9a17fc1c3876d0d0e2a1a4ffcba925fe2e924c7d457206122ee23984f48bff40c42ff88e091332bd441d8a8a8bff217c44c83d3017a1bbc37388bb28ea1e9a217c3d3085e050438380bd07a6) (ReplayFast.packedGroup 6 0xafc5fa519984fa0a04646516d847244f45b9956b170d454614080f3066542de85b83b6a147193c31e82eb15a2428c535505d8ba60104147905d04a1452e2e785d10abe11ea8a4d3df07e507ee5d786f30e020cd419d82db1fde07ec1db50a387fa428a89ecb730b9e44e65bd85f7170944ae9ef83f0a21f1bcc38085cf0ba60ee44569268a213081421e50d9a69631ba85cc1bb034e432a85bcfdd077507ee379864f0e0218f4176909b066a0cec1dd843d03f6053c10290caa137193c31e82ed066a0cec7f7505f86ea3262666c34d07f20de265fcc9f197e0afc6014c3f993e33341ba8c3ea0b71bcc37f87010df21bac0f781e921a1403e5c0878f201d40ae54c832714d5403e2e78b7316f617d485341fb8de61c042e785d304de0edc0fd843c9fe31bcc380830b06120eda7eec1ef04490b562e982d51faf0a3c1284fd598fa2fe463280ed02be55a264acc9519f217546744bef82422fba7e5c49b0ead3e8e030951923813d9e0768f3f82be0872795c10728bd39f624c905a8bcb40c47ee85e49c2b05045b24d9b95160c9c52e4bd38c764fba4e4c14113912ace0c7842b06ba054c1f681c515652f36391870d12524c0a5e1d26f1ecd29f625a8a7c976f1a5c25584fe975740c457d4ba98d1a015402784ab20552e8e348872f293d2e76346864109be1b0a5c7c48f093213d25c4d00f147a3dda588c7252ab12c3e39c835f0e092c360c88fd6960b066c7af8b48860b0c14052497b92f625fc0464ab38b6e0842554c05527752a8e38b948a8e5b14ac3964aa1a90a3e1238ec6870e392a7e97688cc83f70edc0fd83ba953707546d24a7d8d2e13fa51fc4ab294528f6246847a946f1c6ca214a138e563f2a460c6d50eb1219e3a894a70b392176293915090b712dc06d84fe900f03f41a347578b9e186a38ec8070e3a1b54932471d9f961b3c40346cd8cba1d622ffc29304a117b670d81d91b4115b68038f410b16162431786d91f95144e39586cc88af026c0194451a2da162a21dc75129110f4e34e878e822b13bc18c40c180c2010401f8396817b063c88a406f8eca3b62030c3670e0e02f41e9843b00de1c9c29280c10e9201843319165233223544698893109e21bc42f856d0a7614fc3a0873d08a204540b085f70a4a152498f846880c30f4c05e871d00c2115c3018b7e88af018406083d300de10ec22b80bd0e3a1c1c1b385250e4e1cf445e885d0a9a269c5198b7f0a260502030c0c107a601bc21d85250e4e115c38e8707028228cc030873d117e22f44638fe910ba4362030c06f01820f4c03085ff017a10ec89e910f0dce1c7422b868b0a2a19c437586e90be617dc3638b7927ba53042f692830efa4c8c28a867100c21a2c36392a7247a458ca7d45ff80c21a2c06083d30876115c38e87070dd61b9c84d85850e4e169c3389021217612ac28a85f324721cf427c88bd08c6217492840c181820f4c037843b0e4e018405e86e70b421a5c2ff886710b517fe1e9806f0876149405e871d0e0e17fc88790ed0bee2de22ffc7270cc63d3c3ab88d310be1cf42fb8b248183284c2ee80bd07a601bc21d85ff1e9e230433180610e4e1c1c8b384ab0d221c1c37586e70e7a4bbc2f98b57298217b494186710a2a4c8c132923d09b61b1c7fa80c094271c745aa8b5b017a198c38383d308761c9c2fb92f893731f1c00b805b02612306030885b171d228e255955e9093180c2fb8b749077366c70a81d91cf91a9e13d832b101a1fbc3d1860b80120902304c5a115e9143e025905e88770f4c03781410a1e10ec30480610dce4f345a04609a74201822b6c4530c12175a21dc0bd07a601bc305925b00c210dc21c850f0e3a1bb437386a70efa1e442b68b411316261c5aa843b23d115b605e83d300de496c030871d0e0e1bb4373856d096a50b441d89b9164920ee92688d310be213c22a952526cd1a9ea7690df1681182e03084370872143c037806107a602f438e87070dda2d6c35385af217217dc8c6456d8c163fc2287c06f00c20f4c05e871d06ce1c1c2b6883b22ca143c469483b886e10e483d86a7969a2cac86f85b50c172e2c3c8456d8ada01bc1e980bd06ce1c1c305850f8a4e213c29d84530a7e41ec8b2904521f623340af8883200e16fc8e580f5022604c43e488490a1e180c8a5460b80c21c749d08b4c8adb01bc03080bd0e3a21dc46991cb249a05ec22b93a1147a06048d38b0c88af4c9c030406f80c24c9c0378a2288771aec79f406f94fa02f40379165119a3dd4803860b00c22bc40c0903d0b1218dc371852b11822cbc20e93a080df28fc03780610e3a1b9c21d8457166229f403080bd0dda1bac37486e7279a16bc25a841d0b3a50540bd88a314b110ee03780610e3a1b9c21d845795522eaa21dca3f166229f405e80610dda1b9c9e685af096a10742ce8fc502f62e2c4518a590dda12d403085af0b3a06547fe8a7d017a0f4c8b288d310be3f1434b87070dd619cc7d182a912f625fc99490b70ada2cdc59785f728f101be0378a7d07a602f4301869d0cc6182c030871d0e0e115a037c06f14fa0f4c05e86030d3a198c030871d0e0e1b9c35392fb22ca234c466885f200e10ec0a58a370302162436c92ee8d4f29f41e980bd0c061c1c35392b928f11a9e38e80610d3a052c5598ba28bc306048e686e30b1101be59987070e3a)) (q (ReplayFast.packedGroup 6 0xaec0dc8fd4a0ff324c13980fd052a0cfc17a9110a0bb013c14a80690f5e174c020935104a247141b382bb17f249f49c4815918ca2fbc6264f9d80d21fb40688ca51926070c5fc8c29838a333c3ebc2c324410cbe67580f101ea2fe40e18c7c81a30984675828b1fde034407b80eb196e0c2460b426188fa0982068c0d1074e31340ac828b1fde0e8466d90b7006e191432787a50faa4cd44fb93fd063e07440ed939718f903461458fef05ea0e8466d83a7189a30a43eb87d50ff61efc1978cb70612305c0f280d0865f0a2c7f782f50b9e174c13d8283192633c4128861505761a741974c298742336c1d38c4d05163fbc322864f266a27dc65b831f03b609ec1418c7d192633c407d80411f3a33b2034c7d100d20e9c1d08c4d19b627dc0ed81e118fa1fde0d68c6488cb11f4130906b280633c2130c5cf071a254212fc5cf0d3a1a7c30a8cf084bb07b41124069994a1fdc37986450ba611941d180690f0a06c46798c2919e209e412f85df19d2098412e822919260a4412880150f15098666d86f30c8a1e140d881690c9e1c0417a82fd05ee108460b8cb7052a03f413083f303f24482130c95f1552341212fccdb0b9e098412f82f7084208a465b8afb19264e1c8b18c6098531914679864d0b9e22841c6849109e901a61d18cdb0fee173c614806902be31f467693b703e23dec674802720ba4fec678505da772177c60b826101f64a7a614c3a319b61fdc01b85d320fe30a4678924d217249041148c9300824d441488251070a458c667905d182e03a4072911aa0bb01442e78bef18ca0f4482e8afaa4834ac412f8c1720bb177c2778ce8985341741d18cdb02d2014402587f70532490464982292562097460b82f505ee081c0708cb7003202641c58bf908fa30a43cf52418532174c020808d1f9611f4675879f01e203dc88dcbf9238a32da83fc27504f232dc83f8cf0a0bb05a402885cf010a4904139827504f2324c65b8cf120ba446a920c0e3010a012c2e7879f249a0e346784465994a012c3fb87d1006e1bcc38086f90b9e1bac62683bf02b204444fb81470a8e4df465b827519de4ff49f0808501c64fbc869879f182e33a417c846524814f860e893e1044a305c0ec8c7ca7fb05dc67653ef8de61c0437c85cf0dd6021407180ff21a64ff43cf53e183a2089463e80f30f3e139c67584ef27dd4df60e8937d182e03f418581ff18ca074c7c48c7ca6fb07440ec925d18f94cd614a83a11fde0e9c1848cdb189a305c0f289f6a173012c13c879ea16f012c0248ca5074e313283fc5cf186233ca12cc25920fe041c1e086f30e0242da83fc3c102ce49a2614c0f101ca33ac60b804f18511f9e3f3907f02ae058c0ae8c7d189a014408c90b903da3f4a83fc3c104b241fc93451118096444283fd3350fce00fc13b804b00a204647ec808f27c241fc888cc9326fa08a4888507f8ba647145fc803520fe4c7a9f0c2590e021bcc1e083b70fce059407193e11fba31f299ac5cf08fa33cc99a8cf112a2500e2418ce909c633ba949c0d125261ef23f3c3c110321f9a9fecceb27df120467453e181ce03b460b8bf9040a0c2c04c80e301c1493623e924d09064f7e8a58ce890331c0437582d5072a4e1a3f3cc3702c209dc649822906ea09743f3881907854ef60b083c2a77711f482c8950a71b0704667536383862fe29a5c3c104b204fc9345335852e1af430c533182be04c298fcc61057602ba987c18d1fb117e653085f50bf24122981c0e701e6304a1f0c64f0c7a0f8285cc03f21714bfe4c891e512094bde2fb85f516f94bce97981d303aa3022979cc4303be3032976c03f0ba61744050811b00654b66102812aa593033495cd06f254f1f7410e502ba0562e02932cd07091233ea928c5d1266949362438ceca31b0a54a24516d9a2e33cc2ea8c9ea1b34364642512b8c9e1c04895516784060fc289ec5cf09364d8a89cc1f31f1129fe8f28a7f25a1442624e9058a1471c5c8c6506b85323f2a82cc2970ead403e31e86eb039a1da2630c5d31fad317e63982bd18ed310624e8757010e4ec20d8c5cf16e644e45c28b730e1606c42d28b2d231a2cfa0d8cb8716e61c4433185cf16f606c41e08b8522ce1e9a5d7cb87141755945814a0382060b6c0da841b241e517a4f5cbf5199e12fc668493597d631cc15f8c6e83f709441c282ee836345b40d881fb0e021bac49a81cb072d27766208c0b03b231724b7c28d04dd256662f8c61057e2fa249ad16d036207ec327863d20b22b445c38b73227a29ac8f2872d9086234c7ae41fb8e021bac1c98b7321462e1a0d8d16d175e193c380863d0dd6443c0d8839316e62e1c4d88ad1173204647ec81fb192208fc53583e181720bc20fdcad11362191432687010c7a55941fe8b0327c229aa0e3cc6f18ea0dc463b41b18362103438086f3201e06c48b682db21360edc20e8335221e193437f85cf03f610f40608a0b12b2280c49a896f20d6054c3a2871522aa0d34a1689dd10521cb44f541b1a21e45b45d786f30e021bac1f0841b01820e5c0d88139038e432c7f891e322120eda1f0d207213a443c8b68baf227a193c38085cf08120f841f99251067e2b5c04281032196046430d924ca4a30a5c0e5924c87c32ebc379870107c24f7c1db807929f549369988ad0a10342045c3523d87e6106a8e0cc91196a) (q (ReplayFast.packedGroup 6 0x49a2011c111009233ac0348cc502c200dc2e785d10f861f243e787a508fa1204674847b0a8e051a009c00f19d601a46628161006e014403380230f9203340688c17008e1e7c3f681b519260dd4830813118ca043c009824104b22fe416181e684b3174c2e8803d08ad06d60078ceb019a019c0348cc502c2034460b80230f9204b438086eb036a0d9c1ca8131022606e463241b580d204b440c8cb7008e33140b080370ba60e6c9a08255194a33c415d832c81a3003c67580cd00461f24033805100d233140b080370ba6034465b81b5192601045f78c65022604c41b3837307364d0412a8ccf194a33c415d82e121722fe43d7808e836b008c3e480d1196e003c67580cd00ce01440348cc502c200dc1ba906102623194003801317de1e7c01e87ed17f20afc12040d180d2331409688191926418463281f91fe24fa2066c069198a038c07b80eb01e203d465b8c1717f231f412c809903da329418480e08047003c197802281370a241848fee804700dc0078ceb00ce01a466281610f4a012c652800700d23314011839b19260dd449d406788fa12049ef8cec80470d9c951400f801e31940898069198a008c1b38066804701a40078c6502263314011806780ce4a8a047c09301de02ba011c00f18ca01a4662806702c204b401b86f30dfe1c0437c85d30dd60dd41b98c93199e010440c9341004609541cd82e1196e33c415d8ca517f203bc02593890f621e8c943924d19d21394868400f801e06b463e400f801e039c04d400f80d2331403385d3001e0d9c1ba83731926333c020802304aa0e6c17082bb194a2fe406680af011e3f64090934b189903363d887b50ff617e2033c5cf04e20a141408cf1196e1afc24d8618801f01a4662816101a208740668cdb03a2173c2e982f70f62203417c800f115a32943f382f527d2305c0ec8cef189a07f4676400f80d204b438086eb072e324c6628161196e06d400781b717f1003e01b82bf015e49f4481800f00ce1e7a0dac64f0c7a0bb40da82ea85f301a409685d3103232dc232825507360aec8618ca506560bd417c9121182d1196034812d198a058401b87010ba61bac1ca83c32546207c003800d02221e940da8c4d249a2fe467880af057617fa17bc06905ee3312068c069198a1f843f1880f01a2324c2fc836708c917e60348cc5025a206465b828102c200dc2e9934104aa0e6c67882bb194a4a1c1958ce905f2139460b446580d2331409680d11926206465b82810fc20bde40e93bc84bf22fc39e40d18fc220740b08c8a819b077404dccef09ce305a034ccf300d2026c63e815f01a2033401b85cf114233c465b828301e642dc327863d0b9e06dc0dc8bf905de1f5c2fc8a6283cf06e466741c1812202ba0d4c2ed0835026e0d680d080d3034403487c50ba607045fc803d013647140da8c93199e0ddc0d48c7d02be04c408781111fb2014462641c1819a01a43d782f703ce305c04881c1015d079e17b825f019a44f467880d100d21f14027905d0142324c13f81e718fa057c93e81310576043c0888fd9189a427492691e305ea444465242f781a203b40728c7d182e079e0b981e71fa5098618581fe84bf0d9c9a88c9306ee333c0dc80d083830aec0e040d184c2097c63e80690f5e31940688bf905ee32dc0b98113019a1f14322864d0262018c0ac938919da31349b782bb0932452c27f8f2b01be3f4a17bc0ef0fae4e22130c25f18fa0d9c9a88c9306ee0714667425f98ca03445fc80cd00d21ebc9c582bb0fae32dc0e0c29502160d243608cf281a3319408990b7019a01a43e281c118fa057c098836726a2324c23280d104f609fc65b913d19e1070612f8cb703824e3408980690f8a04c41b3837726a2324a0e0c173019a041401e80690fda05646768c4d09323e648338ca50522324c0e08ccf057a488212fc0cd007a044c03487c5052a097c098815919da313424c906684bf174c8e28c9306ee4e32068c0cd18ca044c03487c518fa057c098836726a2324c1bb8ccf01a232dc44586c1201e280a068cc7d02be319401b80f30f461ef40688c17184e0be417d8ca50742336a068c0cd09ce33ba066c12d006e1bfc38085d30ba233ac13080d1194a012c19780cd196e09d43fb8c7d02be0bdc66d825f05ea0be460b804f173e30a401e80f9013200cc96c80e098532e7c3fb80d1194a033465b82750096098401b8bf90fae3f525cfc0cd196e0344652803700960cbc13a87f718fa057c675826105ee336c12f82f9182e0bd40ff80850102160c676425f99d6097c130910485ef09d402582f704be44123fbc0cd196e01a419787af26c61f5c9c487f68faf174c15d82bf24be324a066c0690fda0344652832f0f5e1f5c60b80cd17f202445cf8c7d015e0aec6308c2919252e7e3eb8c17019a2fe4048806901a23294197804b04c21ebc01b815f263e324c13987a30f7a033c0ee8cdb26fa2e7a066c7d7182e0a540688ca5065e012c13080370ba647140818c9304e6446c16d81b5067e319417a8095038231f40af81d50f461ef4066511b8ba6471464980690f8a333c1bb81b70386319463e8f9d82264cc23ebc069065e1f14027905d19263e7463e815f0fae00f404c8fd9021e0734667907f86ee04c23ebc03701a2329403487ed065e4174649827304c2012c7ce8c7d02be2fe43eb8ccf20fe) (ReplayFast.packedGroup 6 0x14c04d84d71f5230240208c07181e48ac1bb81c5182907ee17c81fb184230642ef8c10840b0be424c82050486443a12cc5770af5081600685cf0136135c61080410409090e0ba8225052a0964360824284b31914326864f068e2bac7bb424383f6308a102c9ef0baa303a0fdc1750bf60892087c0cd01ca019460684e700ca320a066c06517d62ffc0668be303ea043c5fd80f717e207ec0b9910e83f701945f580e30449043e5ff80cd09ce2f8a066c0cd17ce043c0328beb01d62fec0748bf117ca018c0d681c517d22fd4197922906ce0ddc9c38bec821f03ac5fd806517d6151c5fe817526f5033603281bf17d5019603280ed01ce2f8c9bc84e717fd01960fd80f500c6038c006864f0e02173c2e986eb007a471422f87f7039a325c0278099013633447ec8ca9021e01942ea8cff036e319c1f88259019a081412183991872337c3e5837707a2075c4108a151efe081c66393fb1a09096622f87f7009e00f404c82591fb1090e668803d0a21019607a85d303f6471422f8c970fee026c6548229009e00f404c8fd9021e073466880630c9e1c0424183eb04861fac3f887c900ca3144288c0cd20fe30e2032c06300ca038c950424384520194071824504860aec1fe83f7018e169458b448383f603d422f87f70132038c18580e1041633f222fc0e708be120c0fd85d3238a303c01e86450c9a13fc288936f08be039c60e451181ce306428884991839144607381fb05f2308460e80e7001a07ec03280e309ae304499985df10961fd491d44d780a6415c887448383f6039c22f848d252a1b04611445f836e117c027803d01323f6408781fb05f2174c8e284e709ca120a102c2050616038212cc6ff0e020962241c7010dd61bcc37f886703f6026c02c80e3001a00ec32785cf195a326c6358c5519ee343c1148483087e17542ef9333148a2f2442382050f2a0fcc0c28b1485f3126c17c448383a2075c070830b19c9117e04c804f007a3f6437f8701027e09621f0c43f08cd07ee07980f50dfe1c04981881d1972013c04c803d1fb207ec09f81b704b3072409541fb988e139c12c87010dd61bcc37f886709a6495400a85a680d309c4141828504fe07ec659400f8b9e01a2006c00f280e003217bc1d924d5027e076809f24264e8a10fc4810f49062e24187a4801b003c17b85cf0ba600340c582711a0e087c141827926a2094465d8cab070a00548e2826f0e860d263c88d0a83f7193c31e85d3191a07ec9a8426181fa098210fcd0704fe32620c5c00d001e4944932818b0086174467d8d0701ea135c10f937126d24cec22f8bfd0366021404584bd18d24dd49d18c530f6e033441e81cb07c2144434e869f069232ea10fcadf19ea135c0c5800f24a233ec07a8d07189630ec01b9287043d135e0079323001a0f0426b888b17fa062c00792511a0a33ec07a9265008617e435f84bd2676280c63493752746314c3d887ad0f4641bc6258219103e4da40668c1d1932072c1f0820719a60b0c5074a03801e494493284d717fa00341e0888b0bf21afc25e818b19f603d42e9808b0366312c3cf87af016e0aec1288c99058606e466946bf8d7e003a3f0d3c90f3d087e3f0821f0315222e01b8039006a222c5f245f990220e9c62744d78bf2003a006c00f001a174422f84d717f900360c5880d001e49449328d07140630ec664800d264633d2006c285031603b401a800f009a4a1c3d880350f3e1f142e985d12676117c04584bd01623e0400682bb0262094482f4adfa646003a501c18b01da00d4406800f0ba2117c99184bd036631a404980b10f62280c9438cf494070a1466448a1850609ec1408c9d26d2332a445cbed26d22fca066c0510199207e0ea935e903b03cc0768bf0902301340258ca6901f3854599480d82c63322404c2711fde42823fbc0f510211f9e10584f48fc71b043c847d785024a8a24bc7650f21062e24b800f0fae06b40e181bf267602240c5447b8b9e2b7c23d92f70c062b9a0c5c0fb009e010c32785d30ba2062c11290bf00651f5e00786450c9a49443e1d32309f1125e24b800e8d7f174422f45f98ba24dc224bd407190107b614c8fa88317013c37f8701044a062c0f6812a88f7173c5748ade88cb191431e85cf0c2a41643644457882609420c5c22503164c3a197c10903c6077c5fb8be7065b059c7ee42f98b9e1afc84142f78ba2125a170c3fb0eb10966028812104b1063693980ae82cb123c8a5400f801e33b2009c05100aa15ca007c00f19de156c00940678b6a1e2a007c00f186e05944158013989a003c61b81b3037e319463e806700250596677800f186e00fc326864f031a01440b2811921ae081c7ec81c901550636626818d05c231920c6ccef001e30dc01f86f30e02046c0c6820320ea3f62170c00f186e06fc0e8801318f9079e02791b0836b1f3c953401382b6003c61b81cb0392333c5fc80ed00264e2c3d7938281a30bec4044067801e30dc0e981d918ca019c60b40cd82323f62034c6bb0c29019e02792ec804705c429c401385760b0c1608c9318c232da007c00f00d23314096828104fa32dc40c8c92801f003c0348cc502c2004c626811100ce2fe40668131065e008a066c069198a174c1b3837506e6324c66782e104a9019e0098c4d0222003c6758069198a0584078802302620d9c1ba8c930736)))) (q (q (ReplayFast.packedGroup 6 0x1ec01f804100fe160c6e58eb306e63ab202bc9a90486168c02d8057130e26447d08877109e21e444985270e1a03e439187470b921154332957d2206175c2a188b50be60dbc26b44eb9566274a26bd283129d015e4fa895513d255f411f80571225133e7ae875907f624da265c4a32261122e1aa80c08907012487a445f8562483c1ae900504da1cdca0288dc88771b6480d43d98b9241c21c7c65d0eb90cbe81e86370bc10cae33491068627077c701430f9c7e36046fe42e783723d7a0a0c3d90b1104560b18dd481f326c407c92070036006499394f3034903e645b89a3240e05041218787215251b408a80f913521c34173830e822b10dca3692831bb209b435e8114861f40d48d7890885cf272438688d311ae217c3cd85c3042e0b9c1aa80c10782520c3a085a70e4a16ac4ea42e7807e00f420d81ce82832674121814100fa01fc30f82e7110a01ec03f85831322180c730803d1ab2024c01f8de50226010475c80431e4e01ec03e85c30b7e057c9d287b10f8e04c4830836707963bea173c24310be0b9c180c7250bfa414a173c99700fa01fc30f928284b34a0c4f7424380fe01ec03e807912f5090638492fa84231c5c876419da3ca0fdc82640f9807a010ca714099ab22521a02fc73900c20d5421d405d88aa3d5202dc41700b1015e20c805680b301841aa951880af0a9c33b9390808b014c02887030dea0efa005c053009e19543248322800f012c0238e291c1a35b4005800700ae34b402e80450ce23e9c02d8e091c6e016470782bf1222243412c85d51c5a133c712405981fa54ba022ce29008a017c716804b1c1a017400580591f4e382402b8d2d097e242c4de82bf0baa383c35a8e3680bf012c706805d001601647d38e0900ae34b4714848d0d721acc9388e0f1c6e389415f85d5121901660238d6d1c52017c02e80571a5a012c7068e291f4e016c7048e3704b227cc4e185d500b249c4712405d80ae34b4005804b1c1a38a433c867300b638dc02e848d00b238b412c89c280bb002c33c80471ada38a49388e2500ba017e2728e2c80bb38a40258e0d001619cc02d8e370cf2015c6968259097e270a02bc00b008e35b40258e0d1c52139471680570cf20b943398e0900b638dc12c819d13e5016e14684910bce186202bc0471ada002c321863b18ae31542659254800f001c02f8d2c800f016c15d8057008e35b40258e0d0612383c003805d057e382498e8367070a0e3c70992a31b79017e0e6805680b7015c00580471ada084469680f901320b9c18080c680b312342458e2d097e389202bc04b1c1a011c6b683091c1e0bd4002805d1c32090c02b92e71a59015e1208e03009638340238d6d0612383c12182f50016015c02c805b00be0c0492a82e5037638246de83770d4d0c060258e0d04da51b4005804d0cf224542f2890e8483012c70680471ada0c2470782410487012c70682bb057a3e9c7044241808e35b40258e0d062e387c1848e0f05ea001402c805b00ba0cac3fd87e525ce087469681d7036e37da108c0471ada012c70683091c1e0bd4002805d25cd06762ea8045a7523892005c0471ada002c06b80471ada38a462b8c55061e011c6b6800b01fa03fc716808300963834714864b046609bc2f384831c6d002e0238d6d00963834714804518ae315418984e509e213ac1878e2d014a08cc197845f0bce11e471b84d704b21444005893111d2275c426808d0e560c044b6842b263606740b982108017012c7068e2918ae011c6b68c5506260c3c11984d708be11d42f3832f09e20294272805d0d8e002c70f83a103fe07cc8f18e131bee380c15d82cf048234b43f7948e8017012c7068e290bd2011c6b680a3008a315c62a841d001636f48f182bb04860b3c1668e091a5a002470c400b807e3ea493783b88013015c0058009000e001402c8377137249e2288ce29008e35b462b831318aa13c405293271365096612c869f1c1d135e714804b1c1a117c2f38e37008e35b427884e51c5a0a24241ce0f0d8e1a7c4cf445f9c52012c706831318ae011c6b68c55061e08cc27880a509ca38b4026826f05120a349938e0f0d8e38dc34f89fb0bca2822197c08b08de09ba189c0471ada012c7068e2918ae3154189830e85b30c241a342598d3a012c70680471ada0c24144880684870b2c16c830e848338a40048c5718aa0aec121830f059a0b2c120424385760b7416c82419c3238241b88240840b446493a906083f71a7c244910483cf2a64087c42314f5038e0e9815b26a903368f48afa80c7019406680630386310a031c0cd039203340db81fb019a00f4032806301c6003422786ff0e02174c095810f03ce30ac606811101d603a463f8c730932471417c84d718de436463881cd18ee0ddc0989275048907ee06681c300ca32020f3c1c30199043e01e85d30ba2079a066c0cd01de043c65d810f019a03940fd809b183907ee88781fb021e0334072806501c632047c482050bf6308a102cf89052a1bcc322864f0d8246341a3801515d652e43c6410f821e07ee06680f101de32e40728c1b0136019463f80e30de61c040fd9139077d07ee06680f101de443c65c410f819a03bc07280e30932043c0fd8c1309ca05d437986ff044a07d412c41fb819a0394071810f03f6139499c8c1e83f705d424c8205221e0a5411281d103f6) (ReplayFast.packedGroup 6 0x10e38990ff2895010601a80ed106d006600c848b008626c43a789a300320164020895f00c201fc1be873300f21b6c392872700ae265c4c0841d0686173c89d86911f263cea03cc01900b20fd403c89910e22198c3ac88d310be0f044d1807913221c443a04057803201641fa804112be015c48d82a500f2264450283d68083186400c403f83b2346a01ec65509b5007619394188033010c00c89b08037103417440198036267403c80191272015c48d865d083a502c216895e80331a5c3998781003600643c8401b9272010c4d8807d00f60f2c03c8991003617cc03e807f0c3600744af88b90d7a1ac401f803d008242ca00ec72f06e1006e00d84cf12bd006e399868b00f6006c00e89970bd64c9c216930d06ba4f2c1dc401d80ae007403e85dd04de090a267c73313220dc633180571236502c1a1c05712361a2c20e841f0f0a16ec47742438e6610b484a4079803226a201fc9050e5a4bfa00cc01900b224e403c801900f6010403e8367007e090c75a837507963bda121c36700f201ec03e8242807f0d9c03c801900f600fc03e8ddb04870f2c1b884ea81f33b6c6a382c31d5101e600c80f900ae01e401e804100fa1e1c02c834705d201f403f861f00ae246c4c88939120a268c4ce86030485006620b841112be168c07c93270b4a104400d8019034a1d9407c873307ea1a5c86f8781099e107403d807f0b020d0c4aa890113b227a41a681810a5605021a1c987068643cc47a4343854a128c2c79551068620b43698fb88b1f1b8c1a6858f030223aa1a1d551105e42bc36f84a3068640f447d44cf80ae24b449989171232248c493891f0b921c2c20ac34d06850dbe1ae83be86871c9c891424380ae01e4020807d05760c9c11f83431d4d03e602189b0818319bc34586c48087268c39180f911c6219402b807900fa010c1a382430d661a1c020899d1322196c30186a3064e2414060946f1fbe24e44af83f5095d03e602186b323c248944ce88ef0842257c55991c71301016e0308f6a8087010c4d4841501f201ec01f803d008201f402d83f5057a0b0402c8d2712720f2c1b98d3880b7264407c86b300f601f44d1872300b624e41e5823f095e257c208836e882b03e420a83f500b2133c15d805700f600fc020807d213a26441e5823f1d420dcc6e44371807e01041b883731b9913ae01f80411d620ddc6eb44cf882a0fd402c8938882b010c20a89a8895f0d344224415882a03e415d80570082427449c8991047e3a8c3b28ea8882b016c12140f9808603e44d4866f082a1e5448244158d66108407c80431352016403d807900fa01fc49c899113460d342e4870b0e46489446f897b287e133a07cc04301f226a2121c043135103e620c89048183015c03c807d082a0d1ca3740438d661afc30c86bf0bbe03e4353940d0086030412189e111fe3f4427540c18bbe1c742f09184808703e42ef86a7281a197433f832701821c7435f92cf11aa219435285010bc200f402184af09b6190c95e918511fd1a9e2ef865d0cfe03e419380c10e3a1afc96788d510ca1a9428085e1007a010c3538949095e136c3219185257a23aa353c9430bbe1c742f086bf1fa2251c559918511d503e62ef869d01821afc07c89048487250ca0689ca81f3015c03c803d008201f433c82ab068e0bb2060c7e50d6a0d7407c8243083a016406091630d4d1f962ef86b50d6603e41ae841d23f624e4482940d132103e62ef871d01f2273c3dbc5e1264903e607c8e148e3b1c2438989ce8d6b015c48d85df0cba1c7435a84210f6d1ad63f28969225e23347ba86b50e3b177c32e805907ea257c210871c8fcb177c32e896508421c74a0583f500b224fa07cc5df01f21f9435fc6bf0bbe197402b892112d2108438e940b07ea01644a140f991be1e643e689b701f2272a3f2c5df0cba19fc02b91c70fca247c49089230a0a44bc46a88650d4217cc02b903123d224ba3f2c5df238e26048c28ab311dd1f2e39187408f6f502c49c4795a7220aac4af471d854a1c722efc5df04851b3668191708bbf26742ef86be8d6b257c35a89388d7f1c4c02b89a31236257c39190330842241491288df104e455449c841300b1177e1ae85df00b2030420386a787ea0f0438980571346246c48287230d0e19ac90c914111a6109442f88ef29062acc4c045df934624e42ef912f1eba241435382ab27220fd44cd45df8e46015c48d88cd1e8247844778ab3007a010c4c8898129c63f444b9898708aa177c006888912091ad621091548d67015c48d46a78ce219cc484461980c242aa2f4c7130cd243fc7d045e5a03617867e392ce8bbf115412c45d79eea3d042118f388a87238c43295468a2319fc35144d78a025382267c5a3130d09667ae908b1ea903e638890e680af090c12c84d701f2015c4d18723007a010c267898f228e235446688931e82476428885f3250627e44f294e3137e11547a7800d1eaa275402f894e8a2303e402b89a30e46133c469885f09e31c2439e425981f2133c4668f412062268c26782590be6234c42f89cb13de521c80289d2899f015c26b866b13461c243ac83f527a6016426744d7920a42a44ce82a701f2015c4d18709007a010433f865d09ae0bb49c8832507ea1b3446a88650d46180c4c844d78486015c4d186791322297c4b940579352015c2d2897286df)) (q (ReplayFast.packedGroup 6 0x196c34e859f152e1e4412083871531090686f82411511167e3018a872146225c542859f1515225e301865b0d3a225c4ed89fb15322a5c12089df0b6a2a224fdc603150e276c54c90df13f6521c544489795261e444fd8301112d27ee29388bf1fd242bc2d28a84912f2a443c78897152627d45429133151d27d62d28790912f173c3938a890b6a1bea39ec0f50e821cf4396916e8c5718bc315889693e74e84a67815493df450c1f14943aa1e0f8a44ac3e30ee21dcc43d91fc8ecf0d541c941fb850607ea33dc275252519d60fb8fd2829f1a4c91f847501be10d419182b3055e265c019814f291915b6210922487c715b41f188e524163fe45d38bb10ee61a1c8028aa48adb239490243e391ca482c7fc88d70cea1dc43b9872b0d0e19ec47287710ee61a1c39583e30ada482c44a87670b4a280c94190050be62eec81f8b8c8ecf482c7fc89f3155e27f45df81810426292233dc9f917b919d6236862125690f8e46b83f5133615b40bd88e524163fe44168f390ee21dcc390872b0cea0f8c4fa8afa87c7482c2c2920f142a19c41f18ab10ece1d9452f43e3942a2ea433887530d0e27ec7cd876707c6250c55346758d0e3e547fc8b75141219ec540456d8a4e239446b85850ada21844f7867507ea266c5028a15240e29f420681b9039a2a0c3b5834121aa1e347254a83a9c6113c3b886cf0a7529f633a89ef0822281252fc40f0ea61a342558515204242ec14b833f010a03f498a89d71c8213e499d93e307c63e4a50ac4110b4d282690587710ee61cac20889fa940b23949058ff915f61dc43b9872b13eb28143438a828ceb27bc472920b0cea27d2501c687140519d69058f950ee21dcc390872b0c421a1c3008675150628168028b0a8cf7401458446758cf61a1c4fd93d30ea6527c50186751f362df428a8aa706ba2acc06185df0ec21b22501ca9d20f62aaa4fdc68713f32f1c8028ab493eb27bc4728d4d13e73fe457d93d3155d27be472882d23ba23943b949e989464bf487349e58a7e1d0409683c1072927861439494831b2f54048818c93b3146c9a24613813a031a132c2650c26542242dc49b0a411bee39b8693293e3fdc23c91e904d60a3442d90550df6251c25b915f09fe126c07f93b30149216e0a9885b128e15da4ebc4ab262a03f47de84f893ab0c9ca2949d38e92559a4e7c75b0daa3d5a4e5d52127d9176e01c803b0e32176a40bc37b102e0b224e4c663216a422c01c803b0e22176a4e1caef07f22af20c3c11703c2061a4dfd22106ee1fc43e487fa8033006473e49bd8032416a4dcc0192255088600c8220936f006455449b180322f0a431c01910c526a600c91ba934700649a7499f80324c424cec01928b5265e00c926e93230064a9540c38032030a4c7c019289d261e00c8fe693030064a11497b80324c4a4b9c01920cd12b600c84ac92db006480e49698032415a4b2c01926511fce00c87f292bf006495f44b1803212c24aac019244d253e00c91b6929300649044947803243323bbc0190eed068600c81a092870064867493f8032434249cc019219524de00c8fe0926700647ff493180323f62464c019119124be00c8f98925b00647c84033803200ca046c0190119249e00c8673257d248e6a582bf1d69084e00c821292431a64348826e923f427c0f281dd1c09130e38b84c28a13197c284421f809a087a42ec74910b91a9e0b986a681c7045c071491b86ae3e8a287c0390a1d21ce329887292331d4c8bf410f884a043a0cec2a10339245e38a8ccc85c319ac170491581f644e2489c5d3161d131e33284c6906f0fdc41b49118cca51523fdc1590ff5243e089894a87c311fc1f040ab896e02aa03fc06100fd117e214845e80130b0c004427384e64efa486c5b1200503063c380c09217039c61349098a5e499a482c5af14f924061b094b091ff0184a6148fb80c2462247ac06122ed23be03092c091d7018496a439380c20e4a1ccc06107310e5603083948e3f018438f40078092001a474c061267d1ba637486eb0dda1b9c1c048b180c24492261c78709850f7e20f83de91171c9497048898e5644a2439c643225921363a48fbe90971a349ee48478e1a4d9a41ec0611ef920de38c8b5e90431c54458481d8c82548a403c06125c51fee0888130843f03d410f47f78fee28ca3fac7f51d351fde50c83fb141d1fd678f81dd1b6d1fbe3cc8827069a4adc31483d68fd710dc34c91ce8fcb0efc1db812528651f8600c864f2291102e20593d28f7f06048ef903c8f2b01cc02a805100ee1b9c376924e8f031b9c37685728e5b058c3a0471d9f424b7481f46bf8f9a3f1c8e346b5a04242ec14b85150d1a12ac27a94f909221d5a2efc75309561454338868d0b9e4c2423c90110bbe13e2114c22904091ace27984ed0cad0e5e03083968d4f48dc112461f80c23ed230cc0fb1f11177e27993d8811f0b04047458f80324aca2a2c2bf141d14f601a87e088cf074c0a240118f7e20fc067801108cd13ae1488389260e4a72267c485007603d40b1879e891705c4a7e40cb819616f21bec3b523ae0ee21b8c0ed27450d6e39392ee8687141443990c6848701841ad839881570acc06e80aa80ff102c7b5407d8a8a1b4c29e407b905a236c43d88d90b1a189c3ae40798cee0ba4177822f04a501661dc88ad0775015e00c80512109) (q (ReplayFast.packedGroup 6 0x2b865708b9698cf056c66640eb81d603dc6cb4c37986e3a6256ccad9014905062938140987330e46334d7186e635c26c0c15f02b636fa6bfc3131cc917b62f68e829aef4ea422284f89aeb38440ed8edc9ae7039c0768d248b37166ca204d71a45638426b6c7dd0fbe41bc3d7924506e234926b5ca11143228cc4108a169ad312ac9f64d678dd61c0437f893e93bb4bcc4ee4c3981e630e234fce3b1c221a7c71741898fb606226b2c52b07bd31566a18aeb03a63154653869f1c75358e6b18e471c0a07847444d639ac639540ed8df89ac7075c89b430589da0c126b0c1d51b4d35666c18bf397e607540e98d6a9a9b31ac6a68d7d03b237e26aacc2f272934c66be8d31199a37e26a6c1d503a635ba5e1cbc31a9a07540e98d669a9b35fc0ef8dfa994f329c7254d439f1e39da69fc69d0f2134ee87d88829a7321b48944c37986e36d201ec643007934d62ca85a6955307246084391872a2aa41c849318e021bfc4984d3385522322696c96d072934a63938725168d349e0068d2197324d622bdc07700e615ea68fc1f11fa5248611689209a3b383c0e98e48999f16bc2d342dd85ba42c265cccb9199e3a8413f8ed49a370a5c5cf4d038c7a193c17842df859e0b7c32b4b938c7a193c17748b38c823f8a3f4c63b0fd1097e38788b304bd0b8e30185fd17250b4616882e299fb0904547491d923a299a1c5d34d0716069267bc3fd14ad33ce49984f899e310b490f42e585ca4f02674c03717b7057c8134bd797b651645eb4ce5965614145b34cc5805233a2646c037007600d4694406d84a601b46624c7d98fa32325cdcce517362dba53ac60314e932e66678cb899df0c2c88793d898fb03cc63e4c8d98fa03dc0778d3497e300aca334935a1b224d45304b6b801a0ba45f88cb5197a2c246464a479b36291c1938a570686296a523ca8906862a12522cb6b148e17f45224ced891e4372675c4ab09f12fde2dd9392861f2fdc1874b6b8c062daa15cc2b919d300b40d240cf812a033a498c12b12613396301935c99bf51b49939392848f0b9416982471266195a656c04919592fce6bb81d91be508d611a8032861f0c3c5f98d7103ca37b20dac1b52691336e05f808c999f0a0c13d828118123aba666c09103b23ec496487df064e4cda65ccc091971331e0548032998b174c3824c098736302265cc27d050a3a9a65bcac90bea2b1a656c04b008e359201fc1d3007d32ae6cb8e4b03be3842654ce771b2e07647084ca79cee074c7084ca5a1122f5248fc91f1b4e3a240ec8e20992f1a5ca679464826b00dc09a4c939bea076c7284bd197a22d920e0cd55038236ba645c35507312e7e0278b9e9907014c0464bf797e62fdc0ee81db1ac131fe6cb926b1a8d31f663e80ed01ea350a63ecd3301e239c2633cc671afe03946994c7198e231f407880eb1a3931f669a80e51b0931c607680f501ce3482635ce471b16077c702481f9bf238bc40f8d6e97a317f45e84c6781da039c68f4c659462180c515491d864e2a5206bc0d70219241e48e8327120d315e34a949e98ab397474981d31c5d309e0af8c2698a30d541cb461d8c3a2e8c0464c4d80520942623c2c1016d30a60298c28987303a40778d1c828f04440a34c3783b238da614c96d006608b41cc4c2782b23802067d2b9019d308e0ad8dba8317175415f8a60815f01340c540058f5e001405744cf8f8a133a12ec16701f60972610c16b0b01307e9258d14983705d49d34c17890a4ed260ac74f0ea216f2609c77d0f15304631e864d09b51f069af87c107c1303e16b946098133024607828304ea3b12607cc091d7a09e476a4c0984ee0a141408ec095bb3b1c13a8ed6957312342f54a7995722b742108a7881870d740614bcd8a4e2f32603c52713dd2fee39a857297f33dbc44b4bf79be238fc0ec8d7497e72fcc0f181d703c2358a5f9c30f03aa074c6b443138cf60c4c0e98d6c8cf739141898d8885f70bec33d4bef9ab612fc79440f981f2248e69f892291771a5c2da88ba94fb0a9453e4be98c5646d2396c72d204d23061fd82a10cd623041eb47bf89461efa5f3c0610b9e1cdc1184be582e604242c74019809e00625f1d46d0f1d11ae2d38537288e072422384da88d311ac3e08468979300dc9b9400180920c8406780010f2d2f1e0909432862707541894bc39ae638f40ec8dee977f00b401382b897773dcc8e34bb1aafe471a5d3c52504212e2634d9574921b12d4486926308922e225cfc0fd01192e36028805307692d7e44085c2962f0604a7291cc962b014c146808c961f054c1be4b0b9ee63e52572c7170e362b92584c2c30baa2982575ce4b1cba1a7c7334ae9857e3522573c03b007200d469d4ae39bee07646bd4adf81164a6256cc31509c2195a55ac5ff07252abe31386d30b0d2ab6346856a9557108c0c08fda95530d641284aa7891a434a4cfc5b1133d2a962fa91e4953b11d42264a838e1a1d02540cf710b7d29f63408fea94bf11548759214915319843a4829f0d020c9c35288a91fd253c47a34a498112462a50ac66925ae431a2f0c5e1238d0f661a683d8829f09b40a74a0995b22b8c38d8bac940b1a0c33f8aac94070a5414882e893fb19bc34587870d8527ee088894a93bf03c49d148978e461db23f7c3f1254a1c041b289a88b3f0fe43f743878a5a16a482a42418c06) (ReplayFast.packedGroup 6 0xb0c7524cb985820af469e4c89991203cc0738d92991339cc0748d8695ab1c4c388871515a92816502877298ff1c8caa24bb989261234226409d8cae02745dc4a1f8e1247ca18ec6430639287652c8a6108aa295a1ecc74b07b1286e50e8a1f08aa286a63eca5907f62bc2460c8270f322302635c4551ab1319e28f851d011931563558c5498b70aa40194c598ea2405a067c0e7019d315635b8c39820a184a60fcac307fa2972562cb6715ee0fe45624ae38d562b8a5f9c6732001294e32086490d910916006844f193e32c461f916d048928fe362907316290dd63468515147e42ea15fc375057e294a5f4d57119711196322863d08ca1b0a5e8c42325a23d649054bc38a4e2fa25cbcbcd15e10dbe1ae836f07712bae3459434925f05dc816436f82ee48dc9b0892f06dd2b8e35b8656824333145f88121198d2abe24e84990d8d13fe34684fe953f0034243847f19f1292e39c9500948b2ce45b68455164d290ea7185a6947f4f6c27c496791b64f524a8c04f00aa13da3d5c5270f550ce649984fa866f0cdc19c808c8ef70cec19e808c8d4b4b4452e455f88462c02266c75d155e1d6a264d03116490e3e54f899a86131d1c394912720610b6e26486c885b319c4a86420f925222020d5c423128500fe0d5803f002a083a0e0c00d089e25446428cff180231b49ba8c58807f06ac01f864d0c7a003422789ff038206e410ad51d0b4d07062e7869d0f1a340435290a6807f1a7401f81ab0382005424b41c187ea00fc0d58d3f0d3a126494b82f90a02173c19290df0b4a06c433f838f1a2d06ae34e803f0356106424b41ab807e06ac2af869d27421e3410a855909e613b42ab80fd05b20704184855b041e0b7437e83be841f00fc34e849683831a7490892850682346c52282dc835708542d485570356259c0dc82150b52083c34e855f27421e342ad803f099a06ac2ab854706820aec16d81cb0b4e12f40e0421583721a7410a803f1ebe169c24b8c1f2559085601f869d0429157e01f820f03561a743bd85570b6a16a42af830b12cf35a42d3477b841e06ac01f869d12ce1e343bd8a3f24720c2c9ad4a3f8d3a06ac10789670f1a1dec6ff856b0b4d259e01f869d21be157c34d830b0ad628fc2d346a597a21414171420f807e1a7410780df042b4a1410a45ef895627fa107c1b903560714107455f8682103421e44cd82ea3f4a24bc61726ee40e42c141c19a9a31c424b855f0f5a0704266438f871e2f5a0e0c1c1016e12046958d2f00223492272c52d285913460eb8f1e85ef197480f41ab8d3a00fc24c92970b4a06ac962869d007e0bdc9d0878d149614041fa84d109ce247c19286a51465134634e803f09324a5c0d592c505ee4e84525810b0a02134427282d90d3a1e341fa89670372360a16cc7351fee17bc16c44d1a7421a743c684ab007e0fd448f84d112cf259c192838f1465134623c869309fd06ae34e803f09320bdc52585b70356037c10ad2110b0506ae0d5821485ef292c34e803f09324a5c25e84d10a72021c30b817524224db416d92ad18b6322460282f71849134634e803f09324a5c255878d0e9e1dec52183410606134432b438f8cba3f0c1c74a4b893205ac2c14a4597363462521c74f21be1dec16e46a58cba1d7446a88d710ca1e6c35285bf0cfe290a4b3c67f0cfa292a457c9ff0b4d207e8b9875c88d31204234469f8d3e207c0f081e31add207e6be81e51bf11a7e6d38e2103be3952328c63f0ca2136a33dc96716c9157e6c0906f0f9e207c0a288af022e370201fc69d28ee00fa266ce5727463542189c31315c619ea24bcdc71a6e391c6de8e04836b3e9c209839a828306040a0403f972e06d401f81d109324e142c1816b23d20bcc2a38b9b092d00fe0da8b970d3a12649bb8521099a12f42c1816b02ae0bcc9c292950a8e06e45228c391b56319c62a8aeb1afe2f0c5f9869f007e155c14184870abd315661c8c7f1a6236ea522d1e90a8e139c6c18a45092f3bcc71d8e9d1bd603cc6b641b58d3a125c6db81cd172e06e40e28c7d03692e5e34e8496802322bc00887d495d7360c2738c6a8d3f37e40ea8b9709ce35ba0dacd430a8e3154575869f02b6045c0da4dbd915e41949d14467822e119a6dcc4ab2af126467fe89909abf48d474d4c679c763a747798d5f18ce36e262acc551b6f156c6db49bd932e0ee23f2c7030fc907ce0f989bc9b3f367c7404d1f82ce347a08ac15f02290c4e0bd831293b31a344ec4d79836e3d7a4eac66113a9119e0ad846683f307e49ce414782b2051a611c73319e122ee25988ba9243057c61148a38d1a228a3f0c7010fc1242614389208eef12cc48443e587ca1dda18dc68f063514f6076853c83f71c34ac540f781ee07ea4d1c735134526062db8980895b1954256455f806a1e8c3d880b1278a024c7c38d7883cf079c087841f1605083e2db84f70abe083a65cc4f70aa6193432284fa9813302465c4d6d915e1f3c3ee8f3e9a6334c46b6821c9b77362c9358d369b6f3cc49468ef090d7195411b893287ab1a6c1ea93ec8bb321ac2ec4ae1808e1e82171c2e315c108a67228e7b1b8a39ac1148e6e9b6b36d407a80f31dc936d673a80f71d1d365607980e71b2936be0cd85bc878b00dc1e2423580aa49dc23a82349b0b0e4412b4d83972e3a6a666c0ff22412e5e73281d31c71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330a267c00d1a1e2ffc5848c9a890b1bcc37c81f503e2359a13fc00d1922175466b41659f6a443a05dc00d089e193431e84db10321c041cb864f1372224405d81b724ae05946318c77186a330c6488cd719a209fc24284ce817702ec647c1b7126104d613e813498df26e492b4c039a06003466c8d1718062c2464f4a1d943a0032629c39504aa348261dcb6b24ae062a408c00d00762042619c2bd05822fb222bc5d30ba2169c4b281ce80db1bcc37f86f90ba61bac22b806c9023409c3f8c15f02c630ca267c4cf20c11e7e327863d05da00342278cbe8c17193c31e82eb191e470452844859832026c4084041890a31a40208fb518a504c6242800d0076019461d8c691932044c09887c90f8a1fc4305827d1991182e305879e98bf31bc86c8c5f14c137e614a86c12891241e6838b0919310e1637986ff0df21bac148838500d9062e0068bf51922062c66b443188620b6432685d30ba2169c69a8df912c910c60db8b6b0c9e18f417787010f1a334c64789b907d610c448389a09cd72ea42d34e6780ca003401d89dd204d256603285f908fe3e045fe453d801a00ec2fc847f0f3e1ebc5fe80b70a7a2562730c06518e603bc5f54e5d8de61be42738d669caf34d40db8c1099670034227864d0c7a32ca023c047001a00ec3cb906f000247b267dc5d324bd06a6327863d26a206a223fc47f0019143e64f850f1961323e38083990c9e18f4175925692c7258c49e83f913593116622919904f6323a406c80d19013066026804718311216006848519f5394e37986f900a6026c1d38d669897312c6404cb38eca22ba55ac7010ba600543b28ab4988b466465949cb80960124622469b8d36272a724c07700e2148204ec2e50139391e16b92e89c832e5c5814e3f8cde4baa412ca9915122a2c4128a909c7b26544d285f713310436ab9810d125a552a71dcf3d0ece0ed439b9502997f45b465f8a609843191431e8c209893212468b4c438c8a18f471d86c48eaf01dc03a8756851b0a341dd415d989231d40ae8c429893056c0b18c489c7741ac3644b9795ea2e5c57f4e378e7208c42b18f3c9b7f05ac9bd8dbe9c5f294caa54dab89da1a3427393db0d9135f602580471b1d29b63548a6c982b305471742db8ce20b6c32b43c3850a09dc13e8e9e86630a041989079078530862ad8c20876310f41d894d495bb36ac56e4d3f9a7e07740eb8d7c8e6b1cd42de4e2fa02a16f2610caaf184137566ea83b89c5b137c5714e298052007c01382ad135133d630d86ca88ff11fc67a4e258d921b2c344861a9c4700fc2bc4d858e720eea5fdc2e927fe0bba17dc47917f503a607482fa937b1ce44de4d73a2ce0faa5e9d0a7187e11ea5becd731b0a34da3e0cee71dc2365c76f87c11c9525be32190a4923b1a345e986c884ff0a1413f8eaa8bcf179c4b745718e0615ca1bec73906f9157648e8b7c82570d9409545538dce1bb42b844838aba154a0b0c1110905045608a8e7902c2058c6e14e1f9c3e3bac13a8ed09c3f09e41418ebe9c2b3ba41418f328df7173c37d4e13802a384a222c4ff088a13da709c2ab0cee1fa445986569c1f08fc33382c89c1b01d403983cb17192d7e4948b5e9c13198c5a949678842259caa8482190422a2a702c7470d0e0a7c7f64e038e461c242f24dff90be1cf26fed17111c137ee6cd8b569187230c870901a8bb3196c2ec4df9809e015427f44b18b6212c26fbc52b0a4e2cba6fac327150d1a162e5868513a537ce38492ce92f719a452b44b1833e12c44bd4df1829e2bea6f7ccfd152537b61938a8899fb33f454a43098b960c226e2c4f70922192262bc6111b892c1e3898709160d053e39b8c57029d37ae7e3921a9baf1c8c912425f869a097a6ead44d077d373630191e49b931a2439b861127d612349e74dc588de3f226e0c2b128e536fe2bf86c2998f1a3c19a94348adb15b47ac8cc6951b2bdc5b484211519192632086490d8536f65ce954a984f48e43378ffa924324846138dc29b6f00dc8c1890e9b5709dc1408ec29b0b35cc0728d8a845f08bc4744c11801a113c608459b94924b0a094c1290b350dfe6c2837f04ad21265cd8b6d10922df2538cad514e10ae63808c610731029e05382b89b5331740f18c0c9b4f2d3457983f9158131f663e8b3c9b4b324c7218e8503c23802696c8fb17e234b26c9ca0305d20e241e545c18e9a22cc3f480150b8202926c3c2a7265935be6b78e629b0308bc7eb4d7f89a23a6a249c49322b1111624984449af7024c04a8d248d73138435c86af27b535be7768f0f1dfa356c6b78de681a302540f180d08faf044c3eb4d6f921e484c0474d6d82123e226acc35507291f5e1b987d6953735640eb8a9a9ab3394c0ee8d7a9aa31fa49f54d458c86192c3634d43981e0b5c01493f89a7f391c6c581e31d111f6608987d91f39033e0ea80ce9a671d4425a8d3317e5184e08182df0c2503ce07a80f31dc534c607680f51aa5324e8d08c929a4703d40738dac9a37285c51983f91431261e6d28e1f03b23a1a458c98707290c8630188b08007388c0ec8da880030c8400087970f7a000c9214d199cd22ba61bb922a85870b0c7598ae91db134061b98a6e99ff03d407146fd8de21bf41dc4cf981da039c6914cc788423fca63fc71318fd150e2a18f94846301841184cb986be0eea161ccb91a8a) (ReplayFast.packedGroup 6 0x36da04dc09b021a009c006844f277604c40d8878b026a2aa4667415d801a113c38083931a06495c13f89eb164504d6006844f0e02173c40c8395173224ec5668acf15922b1c92d90d90bee55ac03287f1199604d461e409b804e04344dc8131001a113c32681b10f1605740e481b31552026c10a857882bb174c0ae91c51cae073a0aec1310362304c3c886f30c9e1c042e785d3073224bca5683bf119605720d8c6450c7a173c3618c48821b009c322863d021a00543b286171a164ec43618496821b009c08681cb05aa07340dc81310e020e5c37981b1197e1e44609909b076d06c638083970c8a18f45ff410d8372073401381cb1ca604342098c35026233240d4c2950c8a193c31e86c3287a2e52098c5cf221230c4685410d9ca60a5437986450e021be431e9353295a359c1df8c130d864db206dc0151bf21da2023ccd3120e2ff2020c10b093225a2013c027008e00540e481cb036616940df804101b6008c271847f021a20342738e61001a00ec2e98939183204e408c825518122774813806c821b00549b48b6b031630cc50e40db802a036a06ec63d0c8a1b1c3808b6b16120e4c6228c331f6a023c0e040db8ba6043464d919704a103469b48c9a8083009c0e589b9008e18f43758769037e07242d281b3002a00342e785d30c2a17fc0078e3f01a22ad46229359038e01340208bfc81a306c42e985ff0b9e17449fd935301a204e401980db01ba10f46718bfd021e32ec2a28c98821b18f432286c70b9e212468340d18b9e1854322864d02de0a640864047804e06fc023408f8b9e298497b8a7514e5013624e9384808f009c006844f0c8a1934327863d0ba6011c0e481b305de01340118579270a2aa4045849d155e169c128951d0f121e7a026c02703923984023864f0c7a0bbc0d989b90ba604c40d484e308fe023c40680d10f221a7402682550272139c49c404d8c9e18f4177800d0076113c5b58c45031630cc5309049009a3252047c027008e07244dc81b302623984327863d05de4da45b588a1031630cc3cf87910d3a0ccc40587af18d2023c5fe41a98c8a18f436383488263193c31e81c905de1c042e985ff026241ac1c9815da4ae334a098c00d089e2aa4327863d03920bbc2e985ff05862872036c64f0c7a0bac006844f18bd011e0e58027808e0054013800d0e02174c03685a5232e09441cc911d1a4101b60238027001a1bcc32286ff0e021be431e86eb0eca07340dc85a50af2563401f893f148a139c5578464808f009c37986ff0e021be4375804700da26e40d681c3090a04c4610939b127d04c6327863d03860bbc38085cf0c2a019c1cc8c3a808f009c03681a91842011c0338b930172323a033c7010ba62fd412a4047804e06a4610863d0c8a011c3638aaf026201b44dc864f0e020e641758c3b2672313c0318a9f036e139c4ee806702ba31144088c77185631746db8c7480cf05dc033858083531e44098c04701a3191431e85cf0d8a327a036c02700da011c01380d1026207340dc8cc28263009c322863d02ee1e44557858281a307343cf806da32e01b2023cc41004f003432787010c7a174c0d48d0b1372009c0d681c305de121402385a518a61c043538cfb0731011e327863d05de1c042e98047072a095461d85d30c9e18f41778701072a09540078c90808f191431e879118c635b436340278352003438085d3026200542d28c53026206a44dc81dd004e138c380801519f60e641e085a30b4a0034375923726c214842738e3f0362011c0db8b6b03164d6450e83f7172d011e2fc847f1896073c06883a30742018c4ee8ca1008e399c606402783521c0409880151a16077467d83990b4a18f432286c719f61bcc32787010b9e174c91b8c9b0f1e4d0c92a80c7063e009c6ea816913e5077600a8c62826306a44dc864f0e0218f42e98131072a07740db82ef04aa2e6430541318262342c0d4864f0c7a07740db82ef19f610c20eec1310352342c17681ce81a31a74327863d05d64954827880903ba31cc62e8c7b01a230320eecc4b001a00ec032902703ba338a176c6f30c8a18f4609878b0f221b1c26982ec8263312c68581a90e02003c72b8385072a4d045cc8c810262334c64c82bd19750e1668581a90de6193c609878b18c64024176d3cd0b4d09c64dc85cf0c2a310c322863d0d923f2c1498b990e020e543758769001a182c26993588353342c6688cd909c607340e281b90eca1bcc327870118261e441f98cb50b4e12f428e851f0352330c0da83b683bb36a40eb81dd181506a67308c4b001a113c327863d070a06a417689350a7a09c41e4808c9987193c380863d05da330a66cc7650c8a18f4363879099a3342c3b2800f199332d46594cc3872e32fe3278701182648f265ac6f318264f343c54bd38e020e5c5e94c9f909241a204dc00d089e1bcc38085d30ba24da40b78295205a340c09c80331272026c07e8ad7173e0efca2f849f01b24f2c2678cd2993718f432286c70c9e0bbc2e78b6b1612287442482c11801324692b80b298c71c042e985ff07324d4a61ac2950de61bfc38086f90dd60e8c56b893e97ff1b0c5e94bf599f60e5230bc08908ca185a5cad45f068202142324b099822003422785cf13d609fc66b82e317290afe2678cd481671c041ca80b3182200342278cb5186a32445fa89eb057e)) (q (ReplayFast.packedGroup 6 0xb42123c005048d11ee0028c9688d700143594465800a246222bc0052b1d114e00294a48863001493d405f800a017a202c00527b50fce00289b087cb00149f843ad800a51921cec00513510e160028ff4870300148084349800a178a19cc0052a2d02a600280a8866700149ec431f800a4ab217cc00529010bb6002941485ab00149f142c3800a212a15fc00511e90af6002927e857300149974295800a0e7213fc005070109f6002856482470014091427b800a0eb2138c00523e9097e002880684ab00149474245800a23aa11ac0052461085600283e4814b0014052411d800a04720f9c0051f6507760028faa838f00147cf41c1800a195a0d8c0050e0906a615290f0831b3f1c7ca418b8d9e4b3a0b2c6430c961b0a0aec697067104e601580310972232209ac4251529009e33982ab004d04ce392867d23d504c68c38e94823f172c2fe825e821b0ebca6a843c81cb37b452d40dd81ba2a6c72281e31b11037654d8e8681b700149c040d188462bc205dc41d1a7d02ce5c689bc81371a1c4b3408f9b7a13da036c703132101a6072818c80cf054c52540658dea1f92031c2cb1b0101368498cee808f047c2354015802a46d2020c037182d00ee28b89d6804f1d4c3f740158c5a18aa006c6f70469002638b8a5e800b001403b84c1000a1d5c2e78e3d1a0d001631e85cf0dd6009c002800d0392072c00480150ed231846188015057d003e5f18340801b00140df8009002a0014013800d0b4a07240e581b3001e008c682400f8ba6034406e8251232e3412006c005004e01346824009808e001400487010dd61bfc01386f30366219c006844f14861e42004c1c9000b009c31e85cf0dd60014004800f002a31840e181c50ed230c415f400f80120014020800f038a06b44dc80651032018c01d4065a4ba394c0f985fb0fe5003e0208009000a009c37986ff0e021bac17c8c11035a0592004c005004e002400780150386026c0338b6b099e062a007c0090c9e1c0431e804105de003c0338b6b073231bc0c5400f8012193c31e804105de001438085d30bfe0e64032800f261631bc0594065801209c2020c1c3000900260e28005804e00140048041002a318415c8139002a0ae404740638fc630440ae4041804e001403480091a261f8c6088456807720646014009804e00243b28d128013009c00282d50e0201041cb8063001219142e785d308361f84456803b261a1e2a01dc00d0076321c68b8cb1048a01943f884870fda42e2020c063000a009c03480090de61c040dc8c351ca6010420b94ad077d010637986450f0a1e2c0d480411a15018e00282d500d2003415d8063026201b406d8bd32136321c68b8c3f00ca1fc4243850e80db005432680270dfe50b4006844f0c7a22ba031c0150576001416a8069004e1bcc32686ff0e021be42e786eb00da50b40dc84131ca624bca5693612142312c0318fe51396169c86984bd153e3e044ac8bea80db104c9a94069800a009c37986ff0e0218f437581cd036e219c034806d01761b0426987690b4d02ee00285d3238a07340868b990e020e6400680bb0b4a4d6205dc027000a073400481b7021a1c0437586ff0de6219c2d380bb1a0904360138005039a174c8e287010732023e81681771a0901b62e991c500121c041cc806d173211ec687406d8ba647143808399205d01a638086eb0dfe009c37981b710ce00142e991c5039a193c00a88910b4d00268848d04800b003401d864f0c7a026c086813505de3984033806d16d6062c6198a610012121c034808f0baa1a745f68c2d0666057c4058005268d0026619800d193a30f4600916904f600240af8bc908a604ca09ac10d004e1bcc37f864f0e021bac09a8067002a06dc804816590ce169a09ac09b02ca1c0408683950c8a18f45cc81b7026a1b1c2699359001904d65cc864f0c7a0bac3808395001a113c202847b197a335c64e8135057a240a0b2c10d004e1bcc37f864f0e021bac0db886702ca07040334165821a1c041cc8027223a3412086c64d004e1bfca16809b008e1d943c882d90b4d026e0238027001a193c380863d0ba6003c04d89b902ca0bbc60885ff073206c438085d30c9e18f417785ff073204320b2c09b004e1bcc37f864f0e02174c37581b710ce05942ff81c1802a40242d3416581360034380839902ca16940d8c1dd1a41059604d87010732193c31e82eb004e26e4086d25719a9026e023800f004e193437f942d1965011e6898027804e011c06d809b0046342a06dc6c10fc600542d2903a8137026c01388190c7a2f4c322910f1a16156c6df409b804e011c04d810d0c7a1bac06d410d804e0434023409b808e009c0e581cd0372043420b809a821b01043f18d0a813752b472e4047808e07140e181bf004e06b4242925d1032340c0838d1f044a24c40559462808f009c04d801518c21c04086804707260594013809b002a3184380810d008e0e4c09cc5a51a4d011e04d8015004e174c2e88295008e07240d9816f205a04e4019893901fa02ac19f4047821a18f4375809b0ed2009c00a8c610b9e30c42d289b9001a0ae4816892f295a055c0238c61001a06dc92a8cd313ba06c41068a1b18d20f4467141b193ba018c006844f277600ec2e785d3115a42844e5879718d24a2c60e413599ae32146658c9d187a31b403287f104fa) (q (ReplayFast.packedGroup 6 0x3b9c6a38d970932006204ac171105604647da8fad0aaa08c2048c7cf210d006626988092529004677680111cee02546cb80191dce3bc41008e4b01ea02440718e108033004473b80911c2202546cb81e303a200640b881771ba63b5c08889f70fa21f3c3e287dd12963d9c76d81cd1a8d024604a80911b2d025604a8e4b0366025472581d11ba6061c3ee906f036e2f546a34095802239dc04a8e110193056c073926c812b02540088e770192058c0d740c9831207246a380111cee0744652409583a2004473b80e7012a05ec064820d01a63b7417e8ec301d61ee43ee40eb802203ac73b41899ba6004473b815f019d061e0088e7701ce074479f40d383a2004473b890b01a638440ad906f0fba039c10e40d381a6004473b890b20de1f7407380eb83a20e9c76b81630439034e76180111cee242c83787dd01ce074410e81d1002239dc48587bd0fa6034c70887f904e63aa40af81631ba63b5c1c48fb481a7056c923401183a2012c7088ef103d607d40fb8e4b1b2e3b7404a80110f7a1eec3e987db13ee374c0c381bd1db500460e88ef103ea07ac72581f71dba00447618d9705fa0254069401180a6078c1108eed1de207dc0fa80110932123c1ea40398f7616140c4401180a63bc40fb8edd03ea365c0f58e4b03c63bb4008826f0bba03ac24c8495091e07ba008ceed00a600442a3804b1c223bc40f58e4b022e07d46cb804903c607440188227045a3aa401c826b298e3b841108095093212547738edf26be10fc87b41ef9dc23b9c76f843f08d100460088eec81d7078c11040119de207ac0fb8edd03ea365c0f181d102ea07bc0088109011a320c761831905fa16dc492401183a23bc40f581f503de078c00880550441004677881f51dce03ac0258e1103d6365c0e88ee10f821204008848b1ba507be24c8495091e1f020f1d1971dd902461038ef08097012c0d68e4a8097059c12e81e303de0cb404292c31dce365c0808d470122012c3d889df274a12f42308ede809706fc6e981e30f8e07f402541e384ba365c0d681e283e30ba43f48d8683c73b7472581e3049e07c41ae81c507d9093e7258edd07a2012a0f8ca1903e23bc2057c285015d07f648781af87463b5a025c1c51db500d610b804b194e07f40258e11042e329c6548ef10366374c6ba81b91db616540d781d1006a139c773824f102201241cf83bd1de61b2c13c907d0f4a1f243fd836706ee3aa41488257198a0d3a12bc367012e14147c082bb04ad0ef60d78eed05a305dc9d8427984f20e8476141af9dae074410b804b194e32a401a8e111de2139c773824f014220440278049073e06cc2ca81b91ba634b476d89fb0f920ef43d28ea915ba0a14116933f1de500d601b80351ba606bc6a3424f890213bc77041fd836e351a025ceed03a20e7c660816b0dd220347788edd1dae07f47bd855b1946392c016811907660ebc11881d51ba63b0c56e8d970096204401b8cc109e6139c27784ed1dce3b84240821f1b6e1f2476d90611d520b4456f824e902303d42738ee6901b1ba41d18edc8dd3075c72581fd1de10e7e660816302b6057c7768ed71c22374c08c882b07520e7c37485550361202e0db8e4a90134e4c27082ed24a9201e33985ce8fe735046c88ecd10b23b2a357c5191b890e161168f60861b0c341c2445d9df20dcc6f1430d881a1fcc80593190062031418692a927e61172186d00b061a10341558891051e042c357834690070d940c991168fe7031420682ab24c11fc656a90e68fdf558471f47ed8cde1e1c31247e5967e18dc5ae46a9932a262c4bf871d12ed0b7e35482de8207040c723418787a2061a3f1d2970936123624694c0858b19ac87e88030589103e345930c842b103c33b82ab00c20d5c8e1941f113e08541258f608fc30d7488b479fa84a08b49448c288f2f19dc9d745518aa215e23c4c1cb072d19ee5948b1d0e4e19ec2d18b1f0c16231c1ad8b228ed32c7458d880f16521da43ba8b268ed31c344b889750a4a1cac34e85a3163e182c3b48929118e1cf484b477593b62c8a190c72306424c923b4c52716bd1d5e215899e8e0b0a841a683f7162d047e392811e8c73172430186388c1721ec3cd8871267a170c2df8cff20490d661ac860a8d5b1ab40e047018ef619cc155840d283a0bbc1498cda8a831cac978852b0a811bfe43788888df30ab462d46f78e124be2379caf515e6439457746eb95ea0fec52e46cf8cd625ea35cc77516051ace9158de88c9312743248b8e8caf2ed458c804315d9193e6bf8e648c9b1a3427d4645a242367a31ec2ab081a445c0db94fe8c6f2cb44888b728c5b0fe4561462b94822e446358bca8c2f19cc0e3461385da1384828460b84960e4a2ffc421151517ee20488fa80870604389834d07f21d6402188cd0c6e54ca2fcd17111a503362f985fd0199178e6668d5e82f30eec0bc8b148ba706047c24005800a36aa2e8c0051c6d173e0028e288b0300147164565800a29b216dc00505b515160028c1489070014241453d800a309a28fc0050c2514760028d3286ff00141bf4517800a1ae21bac00506e90b7e00282de8a1f001461c44cf800a2b8a260c00518b112e60028bf284630014118409d800a027224bc00518a904860028120890b00149c7447f800a2b6216ec00505b90c16002830485cb001417242d1800a) (ReplayFast.packedGroup 6 0x1c402a84292a1616f411a88730a4644540bd82fd13a227bc4e342fd9316301c4da422184f21e1c3a6805500420094027876505fa01842d285a3069e14dcaa584a104420d5414a8395025a25fc039807100ea01dc38687ab13c626ec58889e6869f018420e807300ee160c3a6834f025a0e0c1cf83c1052a0884291897f0e1a14fc43088691e82231c90589570f4e281a1cfc05500a24b2c2b881948707014c0108051253a0e0c6c2434f8b46169403980770b0601541aa83990ade01cc038805500a6007c027807500ee089421e838b0d36303c0e7432d8e7215c218cc5a30b790bf613c8765044210742d285a300ee09e403a80730796008409e85830f0e0bf4387836d12fe26d43a387231786262a17ec95312b625044a28899129909e62d2878f0b462e8c42486a884e71b748ec426989462fe212bc01f004a0114009424f9fee16f2110c05500a60876344923e841b013c028830f1a9a304c1894201a1b61d720fec34120560042063c105018d07be290885b091907ae2fb87a7078220f20ccc4ab03310796030896d036106f6027805512a22edc72441998cf207020cac7890725043e56285a1021e06545bf8ce503322ebc0de852d1f8a346c2af8b0a837b043c0ca8b7f03322ebc6728bbb1b4d06660ca8199096a043c59585af167a052c2bc81bd0b3a124c5b884551e4906f60ca8199029615e42d78a490322480468d859b026251b46664199896a043c0ca8b7f19ca2b3c92b83f5037a16bc34b8b3d0ad61c6c0cc8f5f2742457c6bc826116f20ba433e823916e217d42ec4199821e06f42d7819516fe33942bc8f2c832b043c0f292570ea22b3c1a681ef0402346c0f5817b033212d42d0851b05da038454b841f1fe620a44278b3d0e36065422793a922fa13fc2d48da683d7080408789ad159e495c33981e50ea212d42e7851d05da16bc54b8baf087a41dc0fe4195821e079492b82011a362b3c1a689ad0ea205ec0ca84b509820bb437c8a970a66113420f8ff303d61ddc23a88db175e369c55888e7142507ae08781e5032a05ec10081ef159e0d344d6925705ea3fcc666882910de24140f584631b4e48b45c142018b62043c0c889ad24ae07de33987510b9e14720f7c1bd24ae043c2d089ad159e19cc3a884b50b5e13042e7957905da2ab428e82a9275206444b2877701c206cc2bc923708b906f692b810f03ca16843a88baf096a07bc6728b7f0ce606f426085cf05da0d341549077135a2a5c0fb843d03fa05ec2b6872b0e52369c1c38b7883fb346c343810f03ca0d343a58f5f1b4e1cac5098b3d0ada238438d852510de22d44448c791aaa33820fbc4b5032216c446441ef83de043c5d781e50e96495c3a884b51f8a346c2af81f7037a0bb41a6843d152e3c5c66e86870b52369c3958a1311c228dc59e41f7821e2ebc0f78fc51a36157c92b878d1e3210f415382f90cb22dfc3c68baf1a36157c78c8543087a17cc9418bd683df14cc29a81ef0f1a164479841ef821e495c26089ad0df107ae25a875109820bb40f586f883cb2c04087c74524ae1d444b181bd07f2043c50581e515fa19cc2d089c3096a16bc26085cf05da147457882a915fe06444b2903511a607ac6d385790a4a1c9c36641eb917611cc666890483cb07940de83f9021e282c2d78af1225e234c42f869d0f222bfc8ab830115f5043e08781e58b42270a087c4b5037a0fe438a896324ae1d4433481eb15fa0bb453d81e50b5216c46d38d1b0e56043c8dc41eb837a0fe438a85e121ce369c46683871e822eaa0f1c673066a535411682ea837b495c5678ab7035e2b0c3a881bd096a0bb453b81e32aca1084343877311be1e642d087f11385079692b87510ce6173c28e8ad50b4206444e18d1b2822439a0f1c93d035e2b0c92b81bd0ea212d41768a770ce6173c3468ab7159e16bc2d0851d15aa2afc4e18acd02f63cec81a841d11a62334427885f1eea51f47f941bd959e2b2c55f81af158616844e1865d256a234c4278ac7100a43e42f98cb723d22b020d7cacf156e2b5455f8527035e5594555930122a6346c56087290b6e03a456441af959e2b540d78acb259e23348038ab703c6270c8de81bc83c706bc5678ad515964b3c466874f156e495c18f8a770c1e06f69938d1a835f2afc2938acf15aa2adc92b93271a3606048e589e910ee2af442780c520c6538a0c4c87911c610ec2c3418785020a1435140138e72004c1f941639d12358472a415b95ea2f4452e41438b961a0c81884a30cda3d2208cc55d0021045e185853c81d71d34337839c81d3401437d40d38e7241041368dd90d2a09a415984771346265c0a8920281230794074404b84fa15d201ad0d50021006630f81ce8023006473b804b006a0244655801127363bb2048c019035a39da01aceed003239dc0df8dd3038a3b6c01a8ed7009635c201ac0191cee05d40088583010a3e2200cc01901a6384200cc0191c9606cc6e980911a8e03b401a80e7a0da3cfa048c80b00333bb4008839f006a00640bb80d31c22045c2bc858329fa4d942a384991dbe3b840a28ee7087e1f5441f939e803302440e48dd3039a3b5c00c80351a023b6a048ccc100223bb407380951c22045c6a3839f006a02440a140e7806a374c008839f0032034c708936b0226490a069ceed2b1a3bc200cceed0022330407a80ed01ce)))) (q (q (ReplayFast.packedGroup 6 0x667878efd198e1bbc37382bb00b20eec71a802d044e278409e8f611bce33141b98e63245608140e98e688007168c44f8019223a0e3479a800316a2535c1d0824e8007227c00c86a7223a106414c833d03da0e3402b81491e6a3c3c3a68677066a0f948fb86ed0b461694a88808f039e331447482fb0b7a379c2b7800326b20ddc75d408f859e023a0a4c41923ee1bb433b85a52a22227c3a68079036e4f0c0a4928105d62a7420f4149845e05241724019867a0b7c00c433d913e1064041833d017e01e216fc41923ee1bbc37385a3113e19dc5a88f61081e0e6c14983bb0c3605ac1278f34803319dc3a682df038210648fb86ed0b46169444f8149073a00640e4808f836e023a0a4d43505d613741cd8293247e186a047c33b073a350c30d9427011e05249e1436d944228ac51384c71445006637786e705e2006484742df883247dc37786e70b4619dc3a6865505560a9c1b693f705be0e7400c83bb204621ca00cc167024200621b6c2ad054e038420c91f7045e0aac32a87070dde1b9c2d185a5113e17cc33b943505d2140405681c909fe437c2bc856f06da2cbc59a8b1b166214ac3328f6486db0db45a08b1f174e2d4a1b6c527082a2c7455e8a8516522bbc393836d07bd105629384c31eca2be45a28ac716de188c20a456f944228ac51384c3144513fe21e83b7077228fc811814d0b7a13fa2aac3c7049a1d9a298c26508e223fc27a839d00a614c429780bf0341141e20c86770e9a13d4298879f00e913d639c8230808b134c27a856f008a140e2d18b5c808b01142d18b58808b1c8c0e8857b0d0e1db447088e510be1e6c2d18b31130a26242aa870d20a616941428b1f008a170c28385030e5915eea8985a3151515c62d28b2c8adf134c2b7950b09ea544c2d28571165a41ec5b945718ae2250c7d0887b11ca15d483d8a8e8aeb1a1c210889715fd15c65778a85165225d44b88687178a1c8c3868f6311c237fc022456faa1613d45788b3f2a262a1c2ae854385ea10842a1455d8b4a2c6a2aacb3115062d622a1c4a312862cd45788a871676550c471920a8a7b2bc4290c421150d14763b48b2c89eb1e1ca7444d396722db491185a520f62c9a079c0e31a620b3c07941f9836606dc6f18d571ece01a43ee8db10f9e07e44fb8e308963047409e44ad82ce4b0a23fc0ff08fd12563c388b689275454371842323450b161fd82a1058912360a9948c8917509403a4469a8f248cc818445b8856411a21fc3410021081e052820709e910ee325864301fe02920f2c411242d002e00581e483ef002c0fb40d38016034a10ac00b042903ae00580ea8867002c3ab441f80161be2207c00b0e01009e00580268273002c09c43f3801622c20aec00b02b90fbe0058be487d7002c67943d5801612c21dec00b1a590e7e0058c668243002c090433780160cda1cec00b0ef501b6005806c8717002c43542478016091a1c1c00b133d0d3e00589268673002c2c741ed801607b2196c00b10c5084e005821285fb002c1ce42dd8016267214fc00b132d09e6005881c8187002c061425780162602107c00b095908360058964837b002c48d41a18016257a064c00b2051023e0058954811b002c4a740778016252203ac00b128d01ce00581a080e3002c49b405b801624ca02ac00b119100ce005803280a7002c04640519172103c3be91c300160ad415b9163086653dc8d38409036634b492f805a8007000c745404f85ba106a012c68b0381007e10785be801700944cc801f001614043418729101e01167b9876c804b01540298693247d00860648e34803f26d4012825700ea01cc03880550042007c0278051037a24143be85bb034a089402240758f0e01d47b685bb00eb01cc03882250f0e0154027807500ee23cc10689050715011618788f2804b26d40058055009e437c48280250a2a15ec03b8ba300ea186c02289e71382273483d89f0804b0154027890521be2e8c005807300e201d403b85210b4a15ec407861d004a002c280804513ce273469d85be808b01540298ed2804b15ec02a80531da62802005c045136a002c04789a1131a009403b899504f226b4388829f131616844bb845b0a0a3c8c22a897e853f014c98085e513061ca47fb899884f326542d2897f12ee52ec4d24045801601144a885b50af23cd42dd88f2808b095c0398071009e01440e882251abe01146a642578e6610b412b4221853e1a12047c00b009e0154aa584b5011e17cc5d486a880172544005875504421e347358055009e164caa5425786ba41d2110c951044201cc03885b3044a013c3be805111e61654187422192a21de43be800b264e01cc03882250eaa013c0288221061e34d402a804f19d5088602a804f11fa23e427c9181095623da022c021003e42b2005c9a5135a25440398055009e01dc13c87870b06088417e82571c1a2e3402283670b4a0f0419c85a30e4216f40e8954b0942002c196834f0ee21da447088df10be3fa454189c5218e271a1a7c05113a227b438687ab24563872196c32d136a2f344bf432d93da25ac210892a84af01cc03b85830e9a1e5412b42fd80e2015420882fd065a0fac1f691bf031e21ca196c05500a20cb217ec5a300aa013c2de83ef0caa552a110c95104f21e1c039805300a201d411082fd0796542c1ae8d8506310bf62d18061083a) (ReplayFast.packedGroup 6 0x2b9c20f8059026e3e240148cf9015205e403c8d49016636720bccde51b9e372c6578dde815338cc7138e0b195e381a03cc0791b1a02cc69e4079937e2ba40ec8d8e805315e46e18e6d1c0239fc4df8e68801b504c3a686770d86145c20c91f70dde1b9c151889f057610f43f086171ec206b40db839b077644745ce8d571abe0522000c003008a134c20c86770e9a1e1c000833b2ae6003423f8079087a00a4709407984c65352014c33b1006091ca0e400d8f0e0cecab98419278e020c33b874d0c2602940068029036e0c3a014c7870e9a169420c85a30c26505c003400d94060ba414383b48003134c02280030f0e1d340068001036e1f8403c8029066a184cab940298f0e06dc0e481c30b4602e401484190cee1d349c9830f02f216f439c80a90d8e040c6e18e011a3239fa0bcc0291d2900060008091836e1f82000c5a500521e1c33b807902f20004363833503ce168c003ca191442284451a8543144d000603c85a50f0e1d34360880901220aa416994d90e9a184c0f38809042e0724490800104de078a000c737279e138c0038d951c2a00020f1d4d90e9a184c0f388092a1207242d180b908320aec0f18dd5053e1ddc2de8ecf1c623c3475b89bf1bc5078e65681c91242168c39c85bd1912387c000cf251c623ccc6d884870001024620c867705d6078c1af9161045a0ed41df83cb0e72055c2d185bd0121078e20c867705d602fc12988ff0a32014a048cecf1c623ba40488db080f316943c384190cee1d3421e82a7066a0bacab9880903c6535412983a100f105e62d180b900521e1c33b874d1e3638742de85470e7202a4363833507ca06dc6d18bd91ca102a627185810ae60aa403a400d89a6011400180290f0e10643a185a3001a0f0401780a90e421cdc39c83a50b7a505c74a8f1b0b7a079c7188d571e1a03b40718e41104a28d41e7856c8153134c02280030f0e003401784190ec2168c2d280290cee1d3405481cf02f60eb4a6b835d1ec209c420e92490472148c0bc8b3116b22d745a98b5511322c7a0bcc9ef0c6e2cfa0bbcdad00d2354a0a4c0691b6102ce0ec8068815305bc2758d93023a09fc1ce82f10d82467420f8449093d00be92e8d6d2ae500363c384190e861d8433b874d005e10f41da80310e6e4f3c13583b903e601e433b841900620e6c17882ad001900c67d289e105e100be3c384190e861d842d185a5005219dc3a6835d0fc2185c7098f610d820f9401787390b7a00c49d484448063355c28e8f2d097e3c92017c35d04e20eec116807080531d3433b80290b062abc19a919707ca15e49bb89b70a7200bc88e806106aa077427b402f8cee00a42c18aaf066a465c2bc84710e721e1c20c837d087a0d741dd838500b100a62bc87390f0e106433b8177005e00c4014835f029202cc1dd8335045a3d8421e402f82e205dc8c991970af21e1c20c86770e9a004c05c8075005e47a4054880300b6185a054c739015215dc26f82ed087a0df2054c4dd08e60bb421e80b2805f15e405c80c50e72465c33b874d0d8e0cd428f802f087a0df40598477279d00be401805a80271ce43a681cf0b461d8405483ad00ea08d2001c04509a6106433b874d00061e1c35d86bd002615e48c993b102d605c439c8177029200bc7098179039d0526154835f292e0baa017c0b90af24ddc8cb8149005e08144c784fc840b03ac153887282931ce414f80b300660eec401902309fa376421e401389a6000c35e8045083219dc3a6801311fe45840a481ed09ea05440fcc52f00ea02e41a741ed86aa018441593ab0909052635e867706aa18f420c91610aaa23fc2d180610d761e1c15d874d00f205241cc81ed0e8610f410283ad035a1cdc39c838d0b7a02142e081f8840b1d0c21e86bd29fe0d542aa81cf1f121864042861b0e6e14c41df85bd20464f9a0f6c63d017e02e40db81c305ca014c3088205044e0a5403a81ec844f41442768226840b10f46ea873903d905260e48d9280f335640e48743003310f471d401389a6011400187870d761af4009814900f200640bcc6bd0f0e106433b874d0b461d840db83ad0e8653fc1748737087a0a4c7d283b480f310640bc8205278e070c03c42058b4607b62de822682f31f8420c873902f2022c24880790ae602e4381807507760ee4133843c82f3169420c867717f6072405c80bf08c21ce40e181790eee0a7a0a4c6bd0d761e1c20c86a726c248dc0f685a30292073c2d28205044f36d474a8e3101c6397a102c0b903da16f448085bd08c20e343bb824f04d600ca0fcc1f903ce261a0fcc1f91d29052614c8419036e01e2009d37f0b46134c00186bd0d761e1c0228419002609740b38225017e22cc27d808f8b7a15a4aa54013808a1d3433b80031f6a006409084d30d7a1e1c2f98419022a073c2d28761015a02e40098f0d1df20524047836d05ea079c21e8f1a8293390c73987d71b85023e1b6821b1dd2117419840138b7a158c00995270eed006626986bd06ba18f2001c04509a6106433b82bb0eaa1d3444f91f70b4a54442d186ef067a000c044808b08fa4d8424e849b0c2208943648cc71dfa3c3c1f280190c3e045404783cd29ae3d841d78103029220c42004149991a31c46be87a304ee1fca047c41923ee187c3a68677113e4d842d182bb0242398c7878efd0eaa379c1b99399121d)) (q (ReplayFast.packedGroup 6 0xc4579952915ea4604578404d8b6a51b2018caff0a8e12f4a7986f2801719bc08b847f0d91000e518842315fd0006000869d0cee000c005878f0c4900b638b90e90a75002e399804d0006106433b800b06aa15540168699121200c402dc1c9073100b620c804d00021a743a680030cee002c2aa8fa50462168c0e0844b017e141ca23802d11de097c137805b07424d5ca9c846b28d9002e00194250172013420c86770c4a1694000869d0e9a1a5c05f800b00b651a434b81c100c20d54118932701e6019423f9343154e4f9a02dc69700c222cc259805b024a23bc02c878502e610e47e940f38d2e01841aa8231264e01949a1957909f65114869400b8d2e16d403a800b117612cc3bb8473114902fe15684b7038102e60019425101e169400080b9017e141433d8075048902fe00180bf05a607240db81c3015a509420c804d00021a7430a80030cee168c1b382bb0eaa1d345cd812301e61a5c0e041239bc23a447848e5b02be100a079c6250b4a01843a682b900b6137c0918c3729a60db205fc00303921064645404d8832000c000869d0e5e1a4402686350be21244a0d93f5062252d2026c0030cee10643a680010d3a16942d1804d253609b409b91610e5e203c1188523017e085c0e182ef05d20ab411c80750cf614142e288871106224c7f490af166248545a940bf8002013494d80030e9a1cbc11885510b4a10642aa88ff0cee1a742d1806104da04dc8b08691101e085415d80bf010a07bc237813d05de22cc17482ad00ea19ec2828151039e0e24079882b040e07440bb41518e5e11ea09ec0030b4a1d343978231233a148c1aa86770832000434e85a3009a4a6c136813722c21a4440782150c4a02b405c81b703922fdc03a83991ab219ec04e83a70cbe14147b284a1061e534c2628b31147618ac8808852817f1cbc029913b017e158422480590a6d04de3978061250a484414480531f82041c02c823122761584906412580c200cc47780590b764972026c6910e5e106400180010d3a013405986350be21244a0d93f5296902ce1d08766809b19dc001862500c2000434e841926861a4439785a3042a16943a6824b0462536c1d680b3075e0e846ac88ef01e601343f1815c81e7000c20c88ef0cee06fc0e486910e5e203c2d280010d3a1e5c0d0852f089215e433d913b0bd6141424d8e2b1cb203cc74640b38d2218d4188923e8007000ca6580b30122000a08ed1cb0b16128c58d40b38006200c000869d024a10643a68e13242204f494282ab0cee0bc41478053020e073c0c78325023a19fc186880f0f1e0e6c81b80b3083a281447188652a920b8c591865b0a210496a668002823b000c20c867706ba047411c8f60823b000c3f0817b061a168c3f240b38b46000434e878f049e004494292110153160c79a4003800602a428180a900062cfc08e80a9000615c2054c0a916761064000880f0152168c59885a516362bc4282865f09461d2434e867706862cbc59a9583024a02cc6f7412589460a9ca5b8a23237a21e444988552a7a3da426240b38d020a9431c40a9800202a405994bb0b462d4c08ec001101e03762828a80819716d407440b38b46169433d8aef163e149c3a58abd023e16d40748b248153169459485a316b2203c000885116dd01e60b68fd280b3047415e81ce808b3ee41f1400380062bfc0018acd0b46000433f84190cee0d344078b59008a128c32f85050312215443284c52a922824056832505de0a744e986df0dae0052022c5a51651000e2d1800113b6000a009c8e310ca4b4c2ae4003966a0004001801315ea0d345a987470b921cfc30190c5084617fc5a08213144d00a619294dc80272b0c001c0010e4619fc3b785a50ee9000640784d30d1a134c0228003000200a402c8151083219dc3a68079002645840fc84f48027504c3b0814d0182169425681510e72106433b874d1f6a004c05c8809036e1f8408680b300ea10c413d80eb05a60a6c05440b385520d7c175839b048e0f2c1db4013883219dca7f82a9002502a617482eb250202fc05c82a9083e014c03a8bb880f3011400084d3000600a402c814d0a320e7202cc14d02a219dc3a686c70d860cd419d83e5073a01642b485630ec2244c1f540598e9a19dc1f2957680af079c8488a3480530004001804509a619dc01486c70d86015c0b38fd280af1d3433b833506760f944fe882b0af2106418c87611e1a378c01b805702ae05a477c83731d2a348c7998f2d1b620a142448ae080af15e4415841913fa0c646f180370b4a1d3433b833506760f9415d81ed240205541ce83cb090a073c09292cd08fa3be41d98d431afa08a41e180dd1a462f6a014c001008a20ac00184d3083219dc3a685a50a3200a402b84df0c2e0c642d180c10242147c0e74057808a000426985190a361d3402c805702d20ea495787610909016620c84d3008a0004014882b0af20aec08a800d0d823a547748ef9000e3e5c83c915080534f1c4b9400d8af23cd2003c45d1e190006001804509a6106433b874d0002227c8fb85a50d86504c15185a30dce1bbc28b800d111e505c1dc911d005e00a40658d5f000d00a62a984e30f01003620c91f70dde1bb4373833d0cee1694a88874d001a1fbca09833b0d86145c15d90df0a322e74271857900a60704229851f1f9211340ab82a91f4a) (q (ReplayFast.packedGroup 6 0x289a0f0ca3501a603ce2d28a3281a719fc32e80f308da451c432841d024a1ca40698a2c830f1a7451181870b4a052a0c3c5a51452289450c88f114661c4c32e87cd11aa234c46688d7100221944278815200e1e6c91781e1141e1fdc15085a1144e4cf4822889d0b7e2e94537862f0a1633a40c3823d122d078651987130f9a234c427917d089e12ac46b879b0cf2031426d85010b7d077e0ef87332655077e3a88a311466288c0ef8a250e4e07840fb8a0f0cd61bdc2f98a2b1e9e288416182d883c31a2c79d8a23033610740bd8a330ea2286421b87331036283c6b584c1055208c4299820c83bf288c51984b50d161d447af852d25ea05ec20e819b1432206c50782ed048a35aa0e0c8d311c245320d2c861109e3d04469914c8317424c56b936d061619cc1f24135826a2e120c2c63b0639060e34682da82f319c426d40258e9e00920bbcb7316ba2cfc83d8b2c82e3235c0b7c7270c1505a615083fb03023e0c19783dd10f61b5446b82e082c3060490d815d9f062334803832e82b3225446f882707c621ec24941578e5614ac49488cd0eba1884313913082ab1cac7bc854110da18bcaad41518e12238446f885f0f3240d439e4035868200d20a3c41b24ae00da02ac59100a9051604280830212041c712413d80c20a546ac413787f200da052c68d01490416082833881cb03945a4412b8b4a19ea078c4f301e1036621a80d8824b1dac02b41238ca610ea088c16f1b2503e63a48bc281ef07745f440f181fa0c12068c5ad01a1033e39184211bd64892057c4e908fd022e11985e6806f00dc78740499a6a073a020c2bd034900de0678f0b024a386c04580411d0617b40e981db1c9e3c0c1308011009230bc05780371e2102be1418281015e3c4a01bc5571e0e12042a38e8301ea049470d81371bb6056401b81608093049470d8e8303b63c0c2f681d31c9e09840088f1101ea04dc6ed8159006e07fc27783171e0e3b242408275043e1f243fd8367036e0bd400881251c3604dc6ed8159006e012407b910b1e260aec96d80f8815f0b4477b404182ea022c0678f0b024a386c09b8ddb02b200dc02481ad0386393c6a581df03c203c47888da11e064edc33a89151e0e004477b848105021e9402087d50a8e051a045c0cf024a386c09b8ddb02220224045848f093a3c1c4fb8f131e16049470d81371bb6056401b87d10faa1f1409180af1dee1fec1b383ca824703d4078812b1d05044617980cf1e163a0c07a813c819f049470d81371bb605640888e4f028a048c0678da0828b12641798e82822306b42bc8547024a386c09b8ddb022205640a881450f9e1f7474181b71ece352a0a8c125024617b209ec1251c3604dc0738dda826f06fc78785791d06049470d81b31c9e3c440b88ced1e0e151c23387d10faa07243d7883f1a960dc425e94bf07c23c12097d20f03f904960928f108083010460d8f048257070c6a54125ab1a3c3a091c4e71e21032614b80c8822f114c13c944681e72354471818b2035036634a826d1bb21234191847701b20a7a034cd2f1a4a076469b404f8a4a17e200ec1170b4a161408b801d009e01a459f8a35175e2c0c0c091cb10f6235c85a8b8680d312ac338875307022e2c2de806923360dd2034c75305aa0adc15a8075264611cc2b494e3006607240db812a809f045c027830d0b4a01a42278ad1170e09645354069822e00740278671095614544ff900c809f045c00e85a5175e145434684ab0ce21e2c85d86c3052e013c2bc806909f9013e7878d0d009d02c60008a6a80d316dc984401d80d2007408b830d160501a60348123016901ae6e6884311562752034c01d240e2c0a00ecad1170201a41e68b3f15ca045c25e8123210229ac382801d0ffe200442188d51b9a48645f0401d81e63dd496882a1047e196c707801d00d602c43da8835084d03ce150823f0cb60d3444687fd10261d7c2ed91e500d60dec50686050c0e04bc07941238b4a045a05ac78d03f901a60008b8715a22e0459f8663069a0fe45728759119a1724469885d0e42235c3cd88d9022e04940348f7507f227241a68663018a000415d84bd0b921d244d98a99054a3e3453e8183030a1e445b480b5024608ec115956b0b9a2dec2f98a38816b1f743d680b51a96072c0e28d2b1a6e16fc2868f3e80d3045c0928a35018a000415d878d063e037c60280691849049600083cd167e049432d8ad100862e1a092cbdf0cc6195a091c4a5094e1e4a08bc13710c2048c09285d5022e1c64ab78b3e826f2cfc59690071f410496596957d167d03ce15083f7069a08fc33385270e321e8c3d8812501620b243ff881507b20de439d83c4816303cc058412585420fdc1a6823f0cce1c6441b8817030a02c2079c3f70126129c0794123967e1c74596411795b641ec56940f38a4e0a841a683dd105a21ec2c6401388224f4c5438013167e542c0008b31167629645118723084a032e2d28f4d1635004e0098b511671004e0008013166902e66fa8a588027004c34e8a59167e032c44988651676560c05c89d5297a0902065c8c514b21a7459d95830e1651e459791c90b6a0d0467e80cb064e1854777401380262cca05fc4ab08c902e652c91e5157d004e33f8b3b112e180c009403180622c0445b80b90f0e2bf205cc0b915ee141457a8a8115e102e62d18b010063) (ReplayFast.packedGroup 6 0x2cbc0008a5b0b462d043828af3012e1d0445f8fe91f4204aa04bc4110002296c33086d71a52117c0f293e5151205ec14e8681109a04aa037c00b0e4e00c43878741118e1e6c079812a80631694018406b864e29ea018c5a30002002c07c80970ec203e400580010b46025c3998579003e04ac282806f240e00c42df88831fd246f4035406f8d3a0d9c3a68341148e01bc7718373149212c46e840978d3a22dc1a08a470021002e0ce801f0b0a000404b800b00262964578834d05420fdc8e6882d10f646f42ae400b81f21a2c3c3866f00020d9c00592370e661254a75877f28be0e8436481f90181002e29380f90002007c387836716a212542d280f700161eac29f84a310c22a143078aee81ef1e1c345866f01ed002e00f80f90f0e1a2c399877f0e9a53ac00585a5083a2d442c2812106d60dcc0a08aef20f62be2090c68b0f0e19bc102883b0e9a0484ac68e4d1b32075473c4205a3260714a2e8ef4812f000400f80f9167229943828afd0822025ca4841f9a6c2138c91f838c81f303e40f9c36703bf168c00e8b5c82b7168c52e40f98b4603e4000801f02b600545788bd114b103e607c819d8b4601aa07cc58500260056391870f179a03e41b580150c5e1eaa035c1f316a62d640ce8af500d62d7439181df1682081438781f8840b276c5ab87230bee060c5aa8a8b0d121cdc343876d11c2440400941df8e46004c0ef85f30bee47a45aa41dfa58e4792035c19d15ea0aec5a98b5916a21ccc1028b57021601ac545419d83e60aec5ac8b5303be1ccc102810b033a29fcaae8dfa82172d4c5ac85f32b0a17dc5ab8b550182223c4fe909902160c1a102c49528da060c5ab91e5112623141ad81fb8b6a2d020efcb590e1e2d740ef8723030607e697291e4830717cc2fb818283e7000452e41ed871a0a3430d41e38002296a00ec01d16e5077e39183f7069a211454541dd868237ec008404b86aa053c5f38dd904da012c0324183a5062d520b1c7270e1e0d346b2407b8eb61d7436986d50c5201ec1ee4149893604240294131869a1c3c45a411b806229ea081c70d0e4603e42938bcd069624a41e0839510c2215a00ac70f0e461d1c2938897002a37f207fc5250611005636f86e1002903de96d908d0d8903ae2b58a3d1209030e02f81ec814b12ec0194089a8420c32031ca9900ab482c54a404d8cda3d2a017c023009a00bc4b7835707e225bc98287531e6a060c69a404d805e0d5c011896f07e21b2c52980610ea606cc1ca93ad03ba120c217402f804600bc1ab930500c21d4c02681b307da0fc495282950c86195415b80c300aa011a026c02f06ae46a41ab8063072500be45c8357073200bc1f882b10206073a017c02300c200bc8b18faf285e518c0b280c30afe3cd42ca818f0b7900be982875307ce00bc16a8d34805f3cd4017875300c20d5c011826101ed00be2bc83e706ae3cd46b98dae80474f5c026802f003e008c04483570ea64f4c47f81ed0bc6058a026c10925863e240ef402f803e022402885bd0b22008c1ab80610ea6066c1f680db027a06fc0b1402380a20224011878b201a0c62011c02f0d6e0224011804d11f6403441580a50262007a052c75309c203fc1c080a4809b00bc35b86c10d5602240118357009a046c415875303660fb423f8313039203aa08dc57d03660132075cee91aae3c341608148809b0144044878b005e0d5c36080230c7a1d4c2d28497039e063c5e3840b199a04c4026402f8d761aac0288357037e0e549eb802e8113014428d80eb260a0d5c0f183f1011201843a984f50692061c0f98249023507ce1cf85a6830f1d4c27a835707e23ebc05982370237065c03a40eb8ea6078c1ab83f10112133c3c5851900a6061c08d838b049203aa08dc11b04860a441ca41ef8f16247a0f1c0610185022604080890286077a0f0c75305fa0adc01941df827623ea011c3570046229c1ca418785160a1c1c9416387e23534158812282870f1c1e48052817702ec0b140d98a2a35a2067c0d9091a376415782b306c2263a065cb3b15e21c8c0658b3d0e1246b406783d12372198c59a40cf8e124c0459780cf04262a1a065c00114b21c8c0a18a870842032a0a1c00114b20a840008a590e9216940a78b1b02862cda09bc527125222f4430870d179a414c07c853f050a0d341a992a280fb1ca48a9401f803e2884511807d08aa28aa079c5050b7d01f600f8a21009a28cc518903511a6217c4278a230e2645f429d807d108e289429186d90a4e14a48298a27050a12d41c38f5f0b5228b40fd819b285a28bc50c81df0f1604dc951404d803e28845118a2b0b4641ec513401f8b4203cc5118a270a4e28a402684bd11e223b4518870d228a28d43918b5f003e24a445e873d18ca414a079c04d01e615e40c3869713ea47c20c3c5bd0f1e3cd2079ca29144e2894511804d14621c34255868d0c2e283c07988b90f0e28cc069c171235d013651484bd144623c447680d3009a28942d28a330e2628c439385a1144e411487d8883117e1cf42df404d830e01340c380d3176628ba0c3ca23146a169451985a1144e149c8b58a3081e7289451a8a270b7a055423188a281a7288c0c38a3501a6289435f80f281a7061c51a8a191446078450b871b069a168451385270612034c5168a330002283c1fb809b200a28420f0c1e100be))))) (q (q (q (ReplayFast.packedGroup 6 0x45b841418002269a09bc00114d104ae0008b2a823700044d5411980022a5a08bc0011741042e0008aba820b00045e7410380022de207fc00117b903e60008be081bb000458040cb80022e1a058c00116fd0296000841a813b0004567408d8002169a03fc001167901e6000871e80e30d9401940658b2a3c3202cc0010f19015e28c864c808f1acc71c4019800219cc02384130032192c2a280591ab21e2c02b81451f11015e000878b0d1e019421e80571e3d016612580190d1e011c3258413071220ac71d8059087a0196000878b005d01660b681bb1fa653fa00cc0010826011c125867306aa00643a982ab22f2008c1f881c70f1601c4529802f00f204f200cc0010826011c125867306aa1e2c02c80651ab220ac00c831b066a0a8c663807f093607b203fc6f1015e0ec2032c00100b2011c3c58413049619cc1b383c9071201fc21e805700ca377467383a91c420234a1a925d066607bc915408d9c4237746b6922b123e139c78f407f8e860a8c0828cc680cb0d54030843d00ae51346ea8ce700ca10c202cc001008e1e2c20986730e6e01641e4807f073a184455c86c280ff000402c878b1b9243040a140598e6e0d546ac882b149a3cf2023c4130002091402380650e661e0ca49868b0e9e092c03088ff090a3cf41c4805905ae0b9403f84ed0fd50166339806100b2073c2c883ac80b34b0c7e9822501f63544459902309f1011e0009493048a092c21b841311fe01fc02392c31fa6089407d8aeb1166304c326404780021d3c03082450d16524c21b84130e66092c47f807f00b209343398117034214cc5f88447039e169c1cf804680ff0004345874f0ce6027406285a7089614d405240478002011c2d38651046101de0008b6680df00045ad403580022e0a016c00118f9005600086b9170d004e0008146801f00045a6400b84ce32e2004c0010f1a00d2003c34102310006007800b0012001c0008fcf14c9003e003800114b21694009880f01ba001c0008a568017001c01681e28013004c00480070002002c5338a51001e105c0814013800e0052007c007001d0026058800780160024003802d0b462ccc55f8b3100262bc45978b3f0b4a2c6c3f684a3167214142da9327003e0604454946d150d0026003876b0b462cc42d280cb1635001e2d28007005a002403b80010b461d345a08b1f16b22bd4386873909ea148c5a9806f042214ec085818310c22d7454585ff1e82375a004c02d000e01dc2d18b410e72168c58f8357082e018415f808d0a462d4c0d98009047201fa03bc5a300162b0a003c0ff000e03e4016880f0822046c1ae8b510e6610b40d1812b0ec201da095c0dd169103fe00380f912861dac00584112a16533400f8425026a040c53b400781fe001c0058ab7159a1c8c09b400781fe001c0ef411f8e4a2a0a07fc00701fe2c0c20b810315fd03fe003802d01fe2d3c20b8103169503fe00380f901fe047c090c213003d047e0d5811b8b4605da07fc4a3082e149c2d1858710f623940bb8103178a2a52003c80f01f200b407f8b4b000e03745a487ed158103fe07c907b01ba3f3c5b640f981f2002c0168b1d157a105c07f841700c22ca45778b2d1c7e2c9c9d085b5264e10dc074801f150a2c9430788bd060103e60058abd005a2c7407c8b2d082203fe0818b2881f31044398842d037903de3368afb0442046a016c80f0b4a168c005802d15862afc55e907b158d00b62a385a300c2105c2d2802d01ee38fc28e80cb02ee41ec0818b6e8197168c0098b3f15e2032c3df801e81ef00b42d280f701f216942a3812b164d03e683d834316d903de59c8343163500b62d285a316622c7c0168b570b462d64a5d8b52805b00042d18a5d0b4a2c7c3368b310a4a105c0308e3f16ba2d643a3872b16a643e45518455005a21a41a58239118e06541e08a82819b1ab417740c18d2e066205cc5910279025e0c0860f119a4b3c36986d523a61622037cb1f08aa2cc202ed327003d01562db8af2802b00040ad400b8002001c53385a50b462cec5948b591f4221e4449805d16dd001e0059327000d003e0008a58801707cc2d1800b001e2bd400a8af0801f07cc0058007001e0054065400f869a07cc00785a3000e1c3c598814f16aa015407f8b4080ab001c109800e80631d1c7a091910f51003e007800b03e61c8c02a80310aea29ea02ad22500a900c60f985a30bfe108400a8a86801f002c0f985a30062003c035c5ff15e9003e01881f3002a1484007403183e6237c413800b0002168c035801515e2209c000803080d71a9457a4031a5a22962007caf10017542c003c80f01f200c42da85a3006203e40058001003e001c1b3946d001e02e46cd85270e9203a4a68806b14aa047c531406b8e0a01aa007c69d000251b41a080110e621a5c9d094d10002085c3a685a50ec61d943b083ad1a3a3ed41d581cf04fa495428784f6800f03e40058097000e1a740378e9b0b460004a36800f1b3639d2037c69d278e0004a9a91930b4651b46cd8ee8800f025c03783c10062002c00f80f921be03048c98765037e001a060d0df0d2e000434e930d28da003c73a80b921de3a542e181811c46169444380cd14aa2bbcab18e80812f00c42da80f880df03e401885b506ce01bc35391931df101be1b38e95223a39ea018c0310016007c07c870f00de) (ReplayFast.packedGroup 6 0x1fc0f288b7019619fc109814f001e060c081876d11c2217ca4e803485d717f412c42e58e261f3489f922e823f0f0408f42e3843e17ba170c22100a101d61ac807484cf1b8c1a586db13c9094e0a3825284431a7411040b18d3a02c2129c69d04cd002634e800880b3094c02c424b8496016207ec0fd00b108fe34e823e8213042402c40078d3a001a103c20700b10846108805883cb1a740f240198032016210ec21d00b10336066805883bb1a740ee41e183c20162012c02500b105e60bc805881b3036402c402f805e01620b2c16500b1023e0478058816b1a7405a41fd8d3a07f2028c05100b107de0fb805880af015c02c42df9c5e016216dc42f00b1009e0138058800b001402c42d9900e016216bccf500b10b564b7805885a7315c02c42d1a79e0162167c69d14e10b2655680588587351402c40e781ce0162160c4c100b10afe25c8058857b504c02c42b9866e0162159caaf00b10abe4ec8058855b228c02c426584ca0162151c5df00b10a7e22b8058853b2e7402c414b8d3a052a14dc2a300b10a66810805885272e2c02c428f8d6a0162146d4e300b10a2ea6f805885130bb402c428785aa01620ccc69d03310a0e8608058850341cc02c427fa176016213ed05100b109ee80c8058828f1a740a342798d76016213bc6b100b109c6347805884df1a3402c426d8d160162123c67300b108de3388058845f1a741a3422b866a0162111c51b00b1087e28a8058822b1a7430a40bd86760162044c6c700b1018e361805880731b2c02c4023a64e08ac0ad802300c6063c0e8845b28764034559821f01fa07340e581c5246e30bc08a8db31cc6356c652803880c7508405e82110446087a011c22f083a04641158a9500c61c2446f8799206a2a140448a4f21fa3d741fa802314ed08be08c94ab153229dc38a838315164c04117422b845652ac1108a9900b2046453b818f04563d445278f5d119a3d048e3822f95662a22115c22100b2107403188df0f32046432e92b5150d01c61b1807083b3071416e41278302049a0d2c70d2add0566211815881cf12ac073419f821e08ba0c3c407030d04be34b82368097018402540578d5e015a024c19b009103063a780c0824f3e0c1ed86291541013625186870ee6237c7f485870dbe1b6402640f58cd2174a073c67106e9016602c8b3881cb21d48c240cf87f208aa058c35d2a5a066c097403183821d1401888b5119a0852050c72710da220c45f91950b86520c09f81d9042e076c1e08da51b460ee40508595024d0166123801f01ca2d5c99380b10e2601645c0930116910166293932700b202c43898b8100fa43ec5ba88df019e2f1454940e58c662d240729327170103965b18525048e02c4389915d0e5606948a781c10b7e21bc07a80e70a950166123805907ea007c57e80e507aa2d5a072c0b104e22e0457e8247003e1c4c9808ab316910166138819f02f6091c02c803704da2bf4907801f081a0392136cafd048e10cc00f419f84da09bc138805915fa067c13ac5b11cc909c6993826f848e007a136c26d16ad0396559822127ae0164072426d81621c4ca9b875a848f02c41368afd048e09bc5ab424784da2bf41238b49016209c45c091db023a017c5654271848e2d241368afd016216ac2d08b270cd2017ca368acb2a622a4a136c26d1526091c5a480b10e2647245c0951b16ae149c03e845f16e909b61368b57016243ec46f91851702091c8a28b4884db2c14123c24701622e041368b5704422bf4137c1810c02198c5b6426d816216845938f4f16d9091e5b1852501621c4c3b5915d0e564c040e08b5710de152c0ed91b90cd2168412340438302010c1fc834d0c52189c1ee882f289509ae6c183a31dfd099e90787e103c9098e295910c81d71a5c075425d8e461cac5a54259a4a600d2129c7e72a9503f610f80fd12dd093e39c8b0e849b1334598424b8d1a14643248f3481df03bc623424996f62cfc92d8b72848f2c9c09586bf165909060078bb100ed071e0e380dc8213042412042438e6e17aa120c10701f6247211fc059285a00da11ec669103d061e155875309ea061c12580748477018414a83a1091508de2da84fa831b06343e640c38ea223fc061423583360232119c13714ae29748c78a60845f06bc56140399af6371c69b8d8b022636ec25e808d00722f52015c02b219108b6212920f023108ae0b8921a84531c2c2fb8468834b1c4c0d2853e842b1b448cf41ed806e385c3be8e18823b167c46f83f91e72410c7ad40e5816a07940ee8341002203940f688388037085400d8b590123066c3f0401b823a00d410a832501221a748058b29003608e45b7839b2ad6230c2f988490c6a2e1208ec035042a507c0bd8325201652645ac82291f6e0472114d165259e1c4c5d642158d3a0852113cfe90f321332110c1472365087e4b7834502c908560a380068423102401742078c86190431f92830aca4aaa102cdf114f507e61ae83ec83e7056c01b41ef938604aa0f6c715260107960cc843e8093102416e40018002012205ac0010169078e0008bae821f000408741af800206ba0efc0010abd071e0009076837b00046d341bb8002495a0d5c00117ad068e0008c12834300044fc419d80023db20a5c0010295066600090d4830700045e0417780022c4a0adc0010f15051e0008790828b)) (q (ReplayFast.packedGroup 6 0x5ec58f80e5150900460958ad500210026003842b00110046095808921fa295a004c12b000e063c7a891a7011250e40118687157a1b3c55987150a262c72003caef000e108c00f842102562ca45428709001200441e08031163a514445e8f41029e1322018caef000e10845428423024100465778421150a108c00f8067163a053c59282291645002658d8aef000e108c00f842102562af4542834d0012084c58e40098e261cac2928030800f00240038b1d00be0232004c12b15de0474566812b15de482c46f8799104e07bc4e740078e5604ac3b888e111ca213c437879b16361c4c292854d101e1afc2df917b13260544594400181de00cc0ad81bb0116041400f800901fa066c98b82dd000e00043539589037e464c6b740019a9a3ed40004007818e518400882d5000e0662082c197056e4c5a07ec08d01df00cc0ad808b001206ec2d080eb01fa4c64107808f2b1203ba047c01f123e1fd410f808e81fb056c0dd925901de562414780f982b6007c10f82870956023c1f38d4c81df056c13f408ba01a06ea044cabd19ee04aa004c1bb201a00cc0ad808b03764e4c004817b03364fa4666801101d6022413f8923046500260ad93170246002407e408ba7a606ea044d2db007100ce0dd900d0376485c07c81b70376065c0c980ef263200cc399822104da1e14012925927420d749f288dd01160234044821f07d5022e271808b08ea096c16140f9a40e06ea077c42d037503ae11083d3003600260048007816a380c00340e18e9e1a6412a40a782b6018a051c00f071e2d1a039c73300e5022614380a301c2020c042823704de087c2558405011205e405382b507d203ac2ca81930066111c30d80791f161cd40d840eb850e0ad411b821f095605e416d844303260782053c5a1014d038e21e82710456043413e409981962d3c5968099170902de0168036815f0a24276827c810f16d49d090df028e10dc1494073a9da056c0a3802480d32b543ad406587f2067a012c5af004900be0e28036804b00bc7af826d005e01940398f3b003e009418983af00d204e407582c904f218d2012c02f00da1ccc8f7946d04da01940398f3b003e203c012874f27263d7c41181f70dda02bc1d1882b090a073c0438081014a03846268194815f397c74a821b01c638c2039c26d29e9019601781d9038a02dc01781bf00ca043c1f98173122a10e496182c880cb0094786402f84da3cec012819b0b2e1d3c0d981b9027a043c032402581de15e49bb802f276205ac0ba86330a5a208c0dc801f04ee16ac13692f5096a009403980f9062a07fa017c1050b321d3c2bc873104da4bd42d5802f015e04140889193003e14b48cb9377004a066c0d9824700f20dfc645810f28da036c32241118af2166427241058af214b441140af8af216ac0ce402f84da15e497a852d0b5619542ce80af09ca00ba057c1e9232500be321826d0af216ac29686550b3a4bd4196919726ee00bc159808900a605ac0c885ab04da4bd43a7801f015e03e602f817c805f15e42d5852d0caa16740d9826d25ea0cb48cb937706060cfc16582610552322ca07820d003e42f4017817c81df09b48098578819b21dc469899b049902de1368f3a80d31ccc13d402f829a014a00dc40d05564f9400d941f036e0aac206801b1f5e508406683a306ce0aec1e6802f028e00dc1ff88330f6620c43e380f9003e507c50180b704c201a408393d3045d02de01b8111002203bc69587fb1a5d01a65be80b700d1033600d941f28425264206819703660ef2017c01b2842507c0cb9499081a00bc1de81a702b60842017c40d00360aac123941f032e52647d7806110061d4c14a8187288e06dc06681ad005d03e600d9499097a023200dc2ab081a4f9418680f90122006c0828723081a0aac1ae92df222e10740bd91a5163e19a450f410581f2006c3918091061a10341ae911702f60aac96f841d00de04140954027a872008a00dc03500360244186840d15aa2ca45ac90e7119a009c803817b20950416251845081f3032c56a818321ce2334803835d222e54b40bd904b16b9006e048822101f22d74186801b15aa088407c87e102f62cb487388cd200e412a07cc01b01f20d743f0952d02f60bdc5ac40f980362b540c287b68037006c11080ca80370c34095867f081a0c34048801b04a601bc0bd82688037088407c8105022e2d9433f84a30cbe1414898818916962154432949b25a6552405685f3064a006c3f4811503e206ac18b91aa830b103420e941683070c34596417f8232479c01a417d821e367a099c1910119042e384870f021504568e882e90736061200bc1e5116e032c33f80170026483c0bd845f0336040c03787290eda237c7f491cb00fd005e0c181e5116e032c33f80170206117c176401783ca22dc0658017022a48740ef41158bba00d42fe81151e41005e0f288b7019610747fc88e31136005c0998034802f04dc0f288b70196046c0a0841d0852037403f82ef00de017c7fc88df104e172c33f88e32a7e0a8422082eb223e0f5c0bf817d06a2005c12084a885d7079402f800f085222dc065841d1ff2238442f807f05d6521c01a42ef8302301a176c8b700fe1a54177875100de149c17642ef8e6e032c06e842300fe08c429182ed00be003c50988e1220200d2176c0dd019654540374183803e) (q (ReplayFast.packedGroup 6 0x1b941b487408033005c012842d087210dc01f880f0e6609b43a780610462006401540118e4e183c44088bd0b7e170c3a0947909120042015c523003e10740158073008201540378a5d16822cc437587271036230469c917480ab005c02a920d011a2efc143407381ba2bd452a8af3160e034a00cc23100c2005c123841300320eb43b380b304be0f04906821d1a5201c402a80dd22262bc2038c06f16aa2d4c92d8b3080ab15e400f80170302397c0d1804581ce023201fc01f006a2d6454a8aff0c1e23348b28b6e8063307c03740298a4e011200bc02904420f4c03985a100aa00fc0148031002e297456181dd1eba2354449845f16aa2a945a94055806200a411080730b42102401f93d307a6077201fc01b005301cc2d0805500622d7433f803f002e19745ac802907f24f42014c03116b2005c01488d51be500a6018805515860d545ae8b59002e19fc01f865d10ca00a437593d0805300c45ac8073002e19742098b532b0a0c8428880290bfd015602a8147116d0156018805500e2051c0ee4071807e00c402a8a8b054a00c40398b530b9219e40628a8b0d02005c59887130cba1d143e688d511a621fc42784a100e2140426d844f264645f40fd8db880e3005c3e688d510ca00c454586810cba561435040558b4201ca01fc0730c1200c64078031003e00fc0c7920f01d500fe018801f00f601cc00b8097264e2c0c9808055007d00c603d80310c5e19fc33e807101122c0c57d88cd200e161c44e852315e616d482a4071806219f433f822101d6117c5bd403183a2005c2c280730cba00c411080eb007e02fc2de84d50eee01c40bd879d0c022cfa038c073002e088407580bf09b21d4c18f82b1222a02ac167801d00e223348df8f41083a2252018c03122e60222018c01700f601cc25e865d042e086410d80990a02142c04a895d12c2022404b84ab11aa234c4668865109e401c7a080a316062bc42938f45006214ec29f84a502f6075c0e9844f007a295405887c91f3a0d9c04f8012816321043d284590652181c351409f825a06ec052809f03da073c2bc855b19be04ba01ec0c5007a030204fc1bb014a3c047864095802e088404f8095119a3d0459f80a385ee075c44a409983a2005c2c280730cba0264110803f0b7a027c04a88d510ca1a842f991e91735027e00b80eb0562088401890fb02f6075c46f9115112a007204cd0db0111025e5838016811301ec0448016812b005c8b28b3481131f34578407b80f64c9c0e883cd002e19741e9808900260d9c04b80990f9a025446a88cd11ae29ac00a80b51002401c3cd82a104262d3c1729045267a2e945374099a64e01cc00b802d167e055c01f85b7165d02260448097966601ec9938b69079a005c32e92b51fa223345a18f410b6e084c0748a8d1ff22d82044c07b0112025400b87cd11ae1e6c469884f0e2601cc33c80c5264e00fc2db8b4f22fa16fc22784d6812b005c3e688cd1e8201ec99380731fa22f1444a82f7007e0f442db80a3029e2a22044d32700e6005c59f803f0b6e2cbc9808711166901ee03984ab002e007c0c082f70062025c0b48b3f150e038452c407996060cbc00f4073811a01e403d807900e62cfc00b8b690f9a235c3cd88d310be235443288550e26001c2828b03136626bc1e9865d0e8a2e144458b7b0b8e0e1c2848b4f0af2026429282e50e4e514468482850c1a04c40af87a080f708841e980b080f3001c03c8b332b022cea03cc07900be14b43b584b52a3616a4087823e80f3001c00b912f11ae1e6c4668f41238e03cc5a14023845a077a00bc07b0ed6008c03c85a100f61dac1108023028e005c33c873301ba1d3c03793270d2e437c2bc801f075a43ca03dc0cb006a01fc044800f00f617cc139408980fe00d4065872323b2238442f9053060217cc8f4810280f701ec2a381470af23cda03dc0350c06051201fc3d31e6a022470183d300f6345425e803f039206cc0df8d5d1cca3a6c1b887b10fa6119c71c809502a62d2a01fc0891c062cec1e98de90112380c01f80370b4201ec32e8713256a06342f288d70e521e6c2df85c30a1a027c17b8b4101d22d5204fc217083a05ec08984d1039e234406283fd14cd02261e9803f006e168432e8b5d167e149c38987cd21f6180425588d3110605ec42785c30a7e085c09681cf018a13640fe8465002900fe03d83d3097a07340e281cb0372357474d8de91cca03b41b8809f0f5e1f7c79f81d7031a2d3c01f8f3480f7151c1e9800c80ef06040ae807a80bb238442e807e808740c40814023819601cc003814b00ee01bc1a1800e800f001c0954009832216c40a7890c800f001c004805c800f001c5964011850a0bfa004c011157a001c596800915de2c6c0218073163d00460088007165a008c37a814729da001c5968011028e22dc542800915de025c58f40318cba1802011c007048a2cb2008c007165a00245778025163e008c542860f119a0042011c007165a009458f800915de1d3c0b48a570512128481e887b11ae00468b28b2280132c840048007165a4aec58f4009800e00245968a57081a5322004c66b000e2cb4a6885b516522c74384816f2269001e0958009003e008c00386cf150a461446f8799256a2c6a003c0070046500422f8011119a3d042644023800e10349e980070012024400f812b0fc2) (ReplayFast.packedGroup 6 0x8400f8e351d2e53bca82805b03b644842148f1c8043003c0058021013900b600b826f010a088c08380fb02023cbc13f8d7717de001a010cf89044a3bf40b68de706e600ba007c00b00460084016803b001e03a4559807100de027406e8103069a172c394805d1ff1003e010800e807700842db800e805b003c55982130161008600b80230a8e0084003827f0532087c2558297005a00ec231807f004601bc0aa80708077005c137809709f202c406a8dc1287500b600b80230a8e008400384ab043e09bc038872b00de0f8c29588710a92118c02c85791e390086011806f00e2431c43d88e50996010c343814f0231002e00b802300e2002c108805f008e008405880df029e00b4003800f00de132c3418102805b005c137823704fe0a6410f80d9005a00ec14b88ff12590086023805f001615e478e8e971e6a080c10582091cc600846d9404780be005c2db824b008e04ec054404783a2054c2db8367008d016e02d807080bf005c005821100e2007c02dc05b02b2037202dc02300dd002e02d805f012205d479a805f003e01c402d8091027605cc2fd81df042e203c05f88e50f36002c28085c48017005c02f802300ee016c048829d003e01c409d81730bf6077c0b38175278e059403182bf07223c7439c800a8123005c9618fd30071017e011809e80b7008c04f8017004601bc038801f278e017c20e83e310f6016c10f814907de001c09d85fb237a037202fc01f004601bc02f807103be109490e811880bf06b48d380c11ca9016e02d8017044a3f4c08480fb05020b7c03b863f0ace1584118405b838a23fa02bc017039a49540e4805b11fe015c1f9829100a5008e038880f0122027402f800f00fe15e42928f350b62165400f8e63004602fc8bd86ff11c1012600b875104220124a7b8409037e02e2048c0710e8e0d9c04882bb006a004ca8d8723001e01fc2bc8d090a4a3cd42d8801f2a0e37f40bf4091826e005c123836700e2024408780dd069a026c08c82a705f103060c080dc80b7073402d40bf80e240c43b89185241603fc39581a0816b005c04a828e805b12ac0168d68813f023404f81c3002e0ab4991828c813f070c00b81f5011a09bc10f84ab0f860a32035c0b121c201ac8718a150e2a06ba035c09f15e601cc0de84af1511004603580a4801700440054079802201e2053c011014d023e008808e8167004407c40b18022071a057c011049102ae00881f2814b00445ae40158022005200ec0110039028e0088134814300440f1409f802229e204cc01103cd025e0088b88812b00440ad408b80222dea043c011087901ee0088b8480ef00442de407580222c0a039c011169d01c600880ca80d300445684065802229aa02ac011177901460088b728097004459f40419ab20d5462881b5077500fe00d808a807b004400f80171a9a038c05d40338b6e03a41274031832216c40fb402d9f7a27fa015c8cf2069009633486f6803301bc018862d00362bd2008c01704da004440780250056151c399801b00323cec2bc9327003e00b406e803500fe06040508fe9267900ae008807f002200b4015801704da16e4007402d80220192015c01f004a006c00880170e9e003c06e8181239621f446d85b527420b64a36841d00660152012d327002204dc015842d2742005c008807f006a1c34407802500de050408d800f0e4e05bc46387410782308c09f826323fe409439e886f110a16fa015c01f101e004400b802500de01fc399826d01ba060438291cb013a21dc43e8fe9109e217c46d8035005615e4007801901423cea015c017006a1c3406e802500de00ac08c91d51e860fd4133402b806a1d3c21b946d0096174408f81028023203c9938011010e007c00893a1083a005c3a7802d05b2006c21b803300f646040158af080671d3c209823b00ea0912008d327006600b400d8017003e00f459d8af112f225f459787090082033c87184130022001c1458a86807b00cc2bc802d003e006c00b826d004a1d3c39980191e7602bc8c090fb007e001c050821f007a2bcc544844f0c1e21840d24033802e15e4016801b004a09b45988b4116b24c9c3998019003e3cec050879922ca2d4a016c033005a1ccc0388017004a01445988b4116b20334437885f2966520c09f83c119e10146016801700e200cc039800700a22b5411b80bf1bee15e4993801f004a03341138069109e220c46685c3200e16240ea80770a76113c171828d1e1a2fdc6ce4077967605c459740738bd22cec8728b2e8067005c0168051006500b600b80710af24c9c00f80250e9e1ccc00c929100e60fd401986eb005a23fc0308245208a12140948c9280e7007c0398b3116822d6404a899a80e701dc0398afe80e34c9c00b802500e200cc17086eb005a4604043c087000d01c68a293a1083a16d4993801f00e2049c583875b010e03a446a800701ee2952038c017004a16d45ac80e900e101ee00b802500f6025a019c3f50065025e00b802515e902563cc80a0801710f4052800b04a23142031c63f0c8e018a044c26b0c9d019600b802500dd015604e81a9023100ae251806501e9006621c801f086e10b400b8025083a00fc40780190056015403dc06f10422b0a02ac041001e02740b18118808301940b0402b82ee037457a8ab715e6042c0b8852b0e4e05bc0348215118e)))) (q (q (ReplayFast.packedGroup 5 0x2600b8001001602ac47f80150506155402982d3015d000600587230e1200040e0885f0012001c8fc8fcd20620092004c017001e0a62000c017002205ec00480230002009c1fa800b101e006425a85b11f8a00c42d08b0d021e01b405b824b055e4564003857900ae2fbc63f4019802200240118001004e002c57a83d11c12287a008c0170012008c000802700160fd40088021000e08dc13f8299043e00a400c86eb11fe0a0c06280c929c100a63918709235900462d08010804f005c1fa8211007d009600b8001001600241fa87230e12403401280070b42009c1fd83d100520a2c0a78a62805346b42ff40278b422bec57a814f228e14f2012c00100120fd4806872300161c2487388cd1e821db4343802107a20812010c4bd0002004609982750119000600580090e461c24407801f0002001c3348f53143e10740088501005631fc0eb904b01a20fd400c810f046a07e2008c017101e002c00f8001000e19a450f841d0e12439c4668f412062108c2128723038221bc8a78f5304de00942e185f303ae076c053801120960082000c017053217cc2558023001600241fa87230e1216840e0885f20a62cc48d6818115e2006c108829f0001008e00587230e12203c10b915a80131c8c00580090c4237ac3b640098156071400580090e461c243ac88d310be003e2f984f08013002c3848759119a3d04905841d11a621bc9e886831f7602ac3918009003e003c09f8011002e002c384880f0eb223347a085d70532001c905841d27a21a0c137823d0402075c280832b014e008600b820715f6541c5aa4011802e09bc54891e904862a24231854e8013005c005880f00120c9401c850104010026005802301563eec3848759119a3d0490580210022009c00993d10d06019c0a78009168e4c045aa4023802e203c00580ab1f761c243ac88cd1e82482c0108011004e004c14c8007083a235440093d10d0618c45278a91058e1cdc16880ad1e7a4c849d48bef0401004600b8299000e1074137801b05360af420982cd024a02f4160803300d60042010c00b0e121d64469885f07821f2a007c1b91ac5002e00b800b004601bc007801f00e200d46888d150e460a3c02d80070036128c09b92070cda00b2005c00b004601bc007801f00e201dc01085570ab2156c01780070f7e128c06e836f083a00a403f402f802e09bc13f8299043e12ac073892f052e13e40c586fc805b381408c4021801e008c037801f0016008400b8283026e088c04e802d1e5e004c74b80170282046c03880350e461c3c903817f02322384212885f009a1cf2010c017001e008c03b80210ad234340224021801e) (ReplayFast.packedGroup 4 0x6c032800b0e12203c05291af11ae00440b7807280230004004801b00ca002c38491af119a401c0528ab30022001c7d0804a8023005c004801b0ea608dc13f84ab053e02d407895890166023a007c01700121d4c000800b0e4e1c94039808b2a362acc23c80a501ce43840034009802e0004137800b0012004c05080ab001e09fc15e85f300221c2400390e711a6217ca3c88cd1eea401c050807300f20b9c0524011802e002c384826f0012004c00782bd0be609fc00390e711a6217c0008031014a4384829804a801f005c00080090142004c05582cd058200740524009802e0004005870900120fd40e281b9039a486c469885f0022003c0418081002a0f04a28801905722e7c01093771e6a16dc0394021803e021c05d4019802e088c040808300c2553406b828105ae007c043863f0e6e2f9c0448d630ac6121200ac017001e088c0418011001207340e581c508260d541cb8239002a553406b82d7010e3e9ca5740158016002420980010e120c9403a82c500c9003e008800b00120fd490d88d310be072c1aa800102860054029800f06aa0e5c3848737008206d40a692770be651e441e8054802b005c00481cb06aa002c1fa921b11a6217c0008265001d004600b800b00120fd490d88d310be072c1aa800105a6003e02881eb0115)) (q (ReplayFast.packedGroup 3 0x2c043801f0132000c2d080070b2a001400784e727263c646a784bf1e2a52fc78e400f810e007c010869f038a030a002c0170b2a1d440878013006e091c0e280050079002e004801f0006002c2d080070cd20004a8d8049240e01ec56a825d014646e2004c017000612d42d882af0b423f143818b0d032210cc01881d10b0a0004009836700ae15e412c8e63006e356c0e581c50126379c3ec8e968007005c000800b16b201ec59d8fd123021c4c87d85271696001c46f807d04fe087c44a8b7704ae0a8c0014001801e0024000800b0e121d1400885a12a360124003807300d215e402590e71a12013a008c0010012) (q (ReplayFast.packedGroup 2 0x600b80090016001c001800f1ebe12d43a880050512004c030801f0b22000406d85792a09001e001800f1ebe002400f80010af2398c78e81d71d2d000600b8003001612d43a88005051200040e28006801f005c0058003096a1d440028289000206e4003c259006d0016004800b010e007c04c8f1f0012) (ReplayFast.packedGroup 0 0x950006003c0008f5f0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32662 : (runProg 6 (evenMask 217) (s32662,get4 s32662 0) p32662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h44 h47 h64 h78 h91 h96 h103 h106 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z746,Z4704,Z746,Z746⟩,⟨(R (R Z1524 u14 14) u32 32),Z6022,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2675,(R Z7197 u44 44),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z168 68),Z3758,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),Z5231,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z6330 u44 44),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),(R Z7450 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4110 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R (R Z5519 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2030,(R Z6670 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7736 u44 44),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,(R (R Z4434 u32 32) u96 96),Z615,Z615⟩,⟨Z1317,(R (R Z5649 u32 32) u96 96),Z1317,Z1317⟩,⟨(R (R Z2293 u112 112) u124 124),Z6937,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z785 78),(R (R Z4979 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R Z7264 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3803,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),(R Z5269 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6402,Z1871,Z1871⟩,⟨(R Z2880 u64 64),Z7501,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1180,Z1180⟩,⟨(R Z2082 u112 112),Z6725,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2999,(R Z7796 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z644,(R (R Z4456 u32 32) u96 96),Z644,Z644⟩,⟨(R u91 Z1372 91),(R Z5705 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z7000 u64 64),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z885,(R Z5033 u124 124),Z885,Z885⟩,⟨(R u1 Z1672 1),Z6170,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2740 117),Z7299,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3860,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1090,(R (R Z5343 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1943,(R Z6492 u64 64),Z1943,Z1943⟩,⟨Z2905,Z7576,Z2905,Z2905⟩⟩,⟨⟨Z506,Z4268,Z506,Z506⟩,⟨(R Z1230 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2160 u44 44),(R Z6817 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u78 Z692 78),Z4496,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1394,Z5809,Z1394,Z1394⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),(R Z7067 u64 64),(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3707,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z942 u27 27),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6246,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2757 53),(R Z7390 u44 44),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1119,(R Z5404 u114 114),Z1119,Z1119⟩,⟨(R u103 Z2007 103),(R Z6581 u44 44),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2927 57),(R Z7672 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4371 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2226,Z6901,Z2226,Z2226⟩,(R u110 Z3196 110)⟩,⟨⟨Z717,(R Z4626 u114 114),Z717,Z717⟩,⟨Z1476,(R Z5872 u124 124),Z1476,Z1476⟩,⟨Z2634,Z7161,Z2634,Z2634⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z750,Z4719,Z750,Z750⟩,⟨(R u78 Z1532 78),Z6034,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2680,(R Z7212 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z172 68),Z3762,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),(R Z6348 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2833 117),(R Z7460 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4142,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1161,Z5555,Z1161,Z1161⟩,⟨Z2046,(R (R Z6685 u44 44) u64 64),Z2046,Z2046⟩,⟨(R u57 Z2947 57),Z7757,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4439 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1328,(R Z5667 u106 106),Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6943 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1590 91),Z6106,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2725 53),(R Z7275 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),Z5284,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1893 u39 39),Z6426,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2892,(R Z7511 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1195,Z1195⟩,⟨(R u57 Z2093 57),Z6740,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3010 57),(R (R Z7811 u44 44) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4462 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1377 91),(R (R Z5761 u106 106) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u103 Z2438 103),(R Z7011 u44 44),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z892,(R Z5048 u124 124),Z892,Z892⟩,⟨(R u65 Z1700 65),Z6190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2744 117),(R Z7340 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1101,(R (R Z5347 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u110 Z1952 110),(R Z6514 u44 44),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2909,(R Z7596 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u91 Z522 91),Z4282,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1234 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6843 u44 44),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4562 u106 106) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u91 Z1423 91),(R Z5823 u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7083,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z956,(R (R Z5125 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1788 u39 39),(R Z6274 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2761 53),(R Z7406 u44 44),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3959,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1123,(R Z5409 u124 124),Z1123,Z1123⟩,⟨(R u103 Z2013 103),Z6602,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2931 121),(R (R Z7679 u44 44) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4382 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1289,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1289,Z1289⟩,⟨Z2233,Z6908,Z2233,Z2233⟩,Z3206⟩,⟨⟨Z734,(R Z4638 u124 124),Z734,Z734⟩,⟨Z1490,Z5966,Z1490,Z1490⟩,⟨Z2659,(R (R Z7171 u47 47) u64 64),Z2659,Z2659⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z754,(R (R Z4924 u32 32) u96 96),Z754,Z754⟩,⟨(R u78 Z1536 78),Z6050,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2698,(R Z7237 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z176 1),Z3778,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),Z6362,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),Z7477,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4175,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1166,(R Z5563 u124 124),Z1166,Z1166⟩,⟨Z2056,(R (R Z6705 u47 47) u64 64),Z2056,Z2056⟩,⟨(R u57 Z2951 57),(R (R Z7767 u47 47) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1335,(R Z5684 u124 124),Z1335,Z1335⟩,⟨(R u110 Z2322 110),(R Z6970 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3601,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,Z6122,Z1594,Z1594⟩,⟨(R u53 Z2729 53),(R (R Z7284 u44 44) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3833,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1064 117),Z5305,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z6446 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2896,(R Z7521 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R Z461 u14 14),Z4239,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1207 u32 32),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2125 121),(R Z6778 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3037 121),(R (R Z7841 u47 47) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4466 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1385 91),(R (R Z5780 u106 106) u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u103 Z2442 103),(R (R Z7028 u44 44) u47 47),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3671,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z913 u114 114),(R (R Z5075 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1720,Z6210,Z1720,Z1720⟩,⟨(R u117 Z2749 117),(R Z7365 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z306 u39 39),Z3875,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1107,(R (R Z5351 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u110 Z1964 110),Z6546,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2916 57),(R Z7625 u44 44),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4295,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u57 Z1253 57),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2216,(R Z6868 u64 64),Z2216,Z2216⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z705,(R Z4588 u106 106),Z705,Z705⟩,⟨Z1450,(R (R Z5838 u112 112) u114 114),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7113 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,(R Z5179 u114 114),Z970,Z970⟩,⟨Z1799,Z6298,Z1799,Z1799⟩,⟨(R u117 Z2782 117),Z7428,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4071 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1127,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z6622,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u121 Z2935 121),(R (R Z7686 u47 47) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4421 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1299,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1299,Z1299⟩,⟨Z2238,Z6917,Z2238,Z2238⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z738,(R Z4676 u114 114),Z738,Z738⟩,⟨Z1498,Z5982,Z1498,Z1498⟩,⟨Z2665,Z7179,Z2665,Z2665⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z765,(R (R Z4966 u32 32) u96 96),Z765,Z765⟩,⟨(R u78 Z1546 78),Z6074,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2715 u114 114),(R Z7254 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R Z6382 u44 44),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R Z7486 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,Z5583,Z1176,Z1176⟩,⟨(R u103 Z2062 103),(R Z6712 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2955 57),(R Z7786 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4452 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1339,Z5698,Z1339,Z1339⟩,⟨(R u110 Z2330 110),(R Z6987 u44 44),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R (R Z5018 u106 106) u124 124),Z864,Z864⟩,⟨(R u91 Z1598 91),Z6146,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2736 53),(R (R Z7291 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3840,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1070,Z5331,Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z6470,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2901,(R Z7559 u44 44),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4262 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1218,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1218,Z1218⟩,⟨Z2145,Z6795,Z2145,Z2145⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7852 u47 47) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4483,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u91 Z1390 91),(R Z5803 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2446,(R Z7036 u64 64),Z2446,Z2446⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3690,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z917,(R (R (R Z5117 u32 32) u96 96) u106 106),Z917,Z917⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨Z2753,(R Z7383 u44 44),Z2753,Z2753⟩⟩,⟨⟨Z321,Z3879,Z321,Z321⟩,⟨Z1115,(R (R Z5379 u106 106) u124 124),Z1115,Z1115⟩,⟨(R u110 Z1970 110),(R Z6566 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2921 57),(R Z7647 u44 44),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z6876 u44 44),Z2221,Z2221⟩,(R Z3180 u64 64)⟩,⟨⟨Z710,(R Z4610 u124 124),Z710,Z710⟩,⟨Z1470,(R (R Z5857 u114 114) u124 124),Z1470,Z1470⟩,⟨Z2582,(R Z7132 u44 44),Z2582,Z2582⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3738,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),Z5199,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1808 103),Z6313,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2789 117),(R Z7439 u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4084 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z6646,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2939 121),(R (R Z7724 u44 44) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z595,(R (R (R Z4429 u32 32) u96 96) u106 106),Z595,Z595⟩,⟨Z1310,(R (R Z5645 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6925,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3245⟩,⟨⟨Z742,Z4694,Z742,Z742⟩,⟨Z1507,Z5998,Z1507,Z1507⟩,⟨Z2669,(R Z7187 u64 64),Z2669,Z2669⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z747,Z4706,Z747,Z747⟩,⟨(R Z1525 u14 14),(R Z6026 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2677,(R Z7199 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),(R Z5232 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z6338 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z7452 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4127,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1157,(R (R Z5520 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2041,(R (R Z6677 u44 44) u47 47),Z2041,Z2041⟩,⟨(R u121 Z2944 121),(R Z7740 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R (R Z4436 u32 32) u96 96),Z618,Z618⟩,⟨Z1322,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1322,Z1322⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6938,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3587,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z786 78),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1569,(R Z6098 u64 64),Z1569,Z1569⟩,⟨(R u53 Z2722 53),(R Z7267 u44 44),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1036 53),(R Z5272 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1879 53),Z6410,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2881 u64 64),Z7502,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1181,Z1181⟩,⟨Z2083,(R Z6726 u44 44),Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z7807 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z645,(R (R (R Z4458 u32 32) u96 96) u124 124),Z645,Z645⟩,⟨(R u91 Z1373 91),(R Z5753 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7004 u44 44),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z887,(R Z5041 u112 112),Z887,Z887⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2741 117),(R Z7302 u44 44),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1093,(R (R Z5344 u32 32) u96 96),Z1093,Z1093⟩,⟨(R Z1945 u46 46),Z6494,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2906,(R Z7577 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z514 u27 27),(R Z4274 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1231,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1231,Z1231⟩,⟨(R Z2161 u46 46),Z6823,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4499,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5810,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z7077 u44 44),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z948 91),(R (R Z5122 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R (R Z7391 u44 44) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1120,(R (R Z5405 u114 114) u124 124),Z1120,Z1120⟩,⟨(R u103 Z2008 103),(R Z6582 u44 44),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2928 57),(R Z7673 u44 44),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4372 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,Z6902,Z2228,Z2228⟩,(R u110 Z3198 110)⟩,⟨⟨Z719,(R Z4628 u114 114),Z719,Z719⟩,⟨Z1478,Z5954,Z1478,Z1478⟩,⟨Z2635,(R (R Z7164 u44 44) u47 47),Z2635,Z2635⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z751,Z4730,Z751,Z751⟩,⟨Z1533,Z6038,Z1533,Z1533⟩,⟨Z2681,(R Z7222 u44 44),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z173 68),Z3763,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6350,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2834 117),(R Z7463 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4143,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,(R Z5556 u124 124),Z1163,Z1163⟩,⟨Z2047,(R (R Z6686 u44 44) u64 64),Z2047,Z2047⟩,⟨(R u57 Z2948 57),(R Z7758 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4440 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1329,(R Z5674 u114 114),Z1329,Z1329⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6945 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z833,(R (R (R Z4985 u32 32) u96 96) u114 114),Z833,Z833⟩,⟨(R u91 Z1591 91),Z6110,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u53 Z2726 53),(R Z7278 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z225,Z3828,Z225,Z225⟩,⟨(R u117 Z1058 117),(R (R Z5300 u114 114) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6430 u44 44),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2893,Z7512,Z2893,Z2893⟩⟩,⟨⟨Z436,Z4224,Z436,Z436⟩,⟨(R Z1203 u32 32),(R (R Z5596 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),(R Z6747 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R (R Z7826 u44 44) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4463 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1379 91),(R Z5764 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,(R Z7021 u64 64),Z2439,Z2439⟩,Z3366⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3649,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z895,Z5050,Z895,Z895⟩,⟨(R u65 Z1703 65),Z6194,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2745 117),(R Z7342 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1103,(R (R Z5348 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u110 Z1959 110),Z6526,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2910,(R Z7611 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z526,(R Z4291 u114 114),Z526,Z526⟩,⟨Z1235,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6847 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4566 u106 106) u114 114),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5825 u114 114) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7090 u44 44),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3716,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z958 91),(R (R Z5126 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1790 u39 39),(R Z6282 u47 47),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2762 53),(R Z7408 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4058,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1124,(R Z5412 u124 124),Z1124,Z1124⟩,⟨(R u103 Z2016 103),Z6606,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2932 121),(R Z7680 u44 44),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4392,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1291,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1291,Z1291⟩,⟨Z2235,Z6909,Z2235,Z2235⟩,Z3211⟩,⟨⟨Z735,Z4646,Z735,Z735⟩,⟨Z1495,Z5970,Z1495,Z1495⟩,⟨Z2660,(R Z7172 u64 64),Z2660,Z2660⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z756,(R Z4927 u106 106),Z756,Z756⟩,⟨(R u78 Z1543 78),Z6054,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2699,(R Z7245 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z180 1),Z3780,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),Z6370,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7478 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4178 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1167,Z5564,Z1167,Z1167⟩,⟨(R u103 Z2057 103),(R (R Z6706 u47 47) u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2952 57),(R Z7768 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1336,(R Z5693 u114 114),Z1336,Z1336⟩,⟨(R u110 Z2323 110),(R Z6977 u44 44),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z4989 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,Z6126,Z1595,Z1595⟩,⟨(R u53 Z2731 53),(R Z7285 u44 44),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z251,Z3835,Z251,Z251⟩,⟨(R u117 Z1065 117),(R Z5307 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6450,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2897,(R Z7526 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R Z462 u14 14),(R Z4242 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z6781,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7846 u44 44) u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4467 u32 32) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u91 Z1386 91),(R (R Z5783 u106 106) u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2443,(R (R Z7030 u44 44) u64 64),Z2443,Z2443⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3674,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z914 u114 114),Z5076,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1726,(R Z6214 u44 44),Z1726,Z1726⟩,⟨(R u117 Z2750 117),(R Z7367 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z307 u39 39),Z3876,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1108,Z5362,Z1108,Z1108⟩,⟨(R u110 Z1965 110),(R Z6550 u44 44),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2917 57),(R (R Z7626 u44 44) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4296,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u57 Z1254 57),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,(R Z6869 u44 44),Z2217,Z2217⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z706,(R Z4598 u114 114),Z706,Z706⟩,⟨Z1453,(R Z5849 u112 112),Z1453,Z1453⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3733,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),Z5183,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),Z6302,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2783 117),(R Z7429 u44 44),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4072 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1128,(R (R Z5512 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u103 Z2023 103),(R Z6626 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u121 Z2936 121),(R Z7687 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4422 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1300,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1300,Z1300⟩,⟨Z2239,Z6920,Z2239,Z2239⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z739,(R Z4679 u114 114),Z739,Z739⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨Z2666,Z7180,Z2666,Z2666⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4967,Z767,Z767⟩,⟨(R Z1548 u96 96),Z6078,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7256 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1018,(R Z5248 u106 106),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R Z6390 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7487 u47 47) u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4202 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u103 Z2066 103),Z6715,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2956 57),(R (R Z7788 u44 44) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4453 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1340,(R Z5699 u124 124),Z1340,Z1340⟩,⟨Z2334,(R Z6991 u64 64),Z2334,Z2334⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,Z5021,Z873,Z873⟩,⟨Z1599,(R Z6150 u44 44),Z1599,Z1599⟩,⟨(R u117 Z2737 117),(R Z7292 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1076,Z5338,Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R Z6474 u44 44),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2902,(R (R Z7560 u44 44) u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4263 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1221,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1221,Z1221⟩,⟨(R (R Z2157 u44 44) u46 46),Z6798,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3061⟩,⟨⟨(R u78 Z689 78),Z4484,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1391 91),(R (R Z5804 u114 114) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u103 Z2447 103),(R Z7048 u44 44),(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z930,(R (R Z5118 u32 32) u96 96),Z930,Z930⟩,⟨(R Z1760 u106 106),(R Z6232 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2754 53),Z7386,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u103 Z322 103),Z3880,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1116,(R Z5381 u106 106),Z1116,Z1116⟩,⟨Z1973,Z6570,Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R Z7651 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4312,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R Z6877 u44 44) u64 64),Z2222,Z2222⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z711,Z4615,Z711,Z711⟩,⟨Z1471,(R (R Z5860 u114 114) u124 124),Z1471,Z1471⟩,⟨Z2585,(R Z7136 u64 64),Z2585,Z2585⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3739,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R Z5222 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6314,Z1815,Z1815⟩,⟨Z2806,(R Z7441 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),Z4086,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,(R (R Z5516 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u103 Z2027 103),(R Z6654 u44 44),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2940 121),(R Z7725 u44 44),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,(R (R (R Z4430 u32 32) u96 96) u106 106),Z599,Z599⟩,⟨Z1313,(R (R Z5646 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6929 u47 47),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3246⟩,⟨⟨Z743,Z4695,Z743,Z743⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨Z2670,Z7190,Z2670,Z2670⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z748,Z4707,Z748,Z748⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6028 u64 64),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2678,(R Z7201 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z170 68),Z3760,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),(R (R Z5235 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6342,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),(R Z7456 u44 44),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1158,(R Z5542 u106 106),Z1158,Z1158⟩,⟨Z2044,(R (R Z6678 u44 44) u47 47),Z2044,Z2044⟩,⟨(R u121 Z2945 121),(R Z7747 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,(R (R Z4437 u32 32) u96 96),Z619,Z619⟩,⟨Z1325,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1325,Z1325⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4982 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1573,(R Z6100 u64 64),Z1573,Z1573⟩,⟨(R u53 Z2723 53),(R Z7269 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1038 53),(R (R Z5274 u106 106) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z6418,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2883 u64 64),(R Z7507 u44 44),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z5593 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6730 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3001 57),(R (R Z7809 u44 44) u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z651,(R (R (R Z4460 u32 32) u96 96) u124 124),Z651,Z651⟩,⟨(R u91 Z1374 91),(R (R Z5754 u106 106) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z7006 u47 47),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z888,(R Z5042 u114 114),Z888,Z888⟩,⟨(R u65 Z1692 65),Z6182,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2742 117),(R Z7304 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3862,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1098,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z6502,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2907,Z7586,Z2907,Z2907⟩⟩,⟨⟨Z515,(R Z4276 u106 106),Z515,Z515⟩,⟨(R Z1232 u96 96),(R (R (R Z5619 u32 32) u96 96) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6824 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4556 u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5811 u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7079 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z952 91),(R (R Z5123 u32 32) u96 96),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1773,Z6262,Z1773,Z1773⟩,⟨(R u53 Z2759 53),(R (R Z7396 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1121,(R Z5407 u114 114),Z1121,Z1121⟩,⟨(R u103 Z2010 103),(R Z6590 u47 47),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2929 57),(R Z7675 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4374,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6904,Z2230,Z2230⟩,(R u110 Z3200 110)⟩,⟨⟨Z722,Z4630,Z722,Z722⟩,⟨Z1485,Z5958,Z1485,Z1485⟩,⟨Z2639,(R Z7165 u44 44),Z2639,Z2639⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z752,Z4731,Z752,Z752⟩,⟨(R u78 Z1534 78),Z6042,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2683,(R Z7224 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z6354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7474 u44 44),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z384,(R Z4167 u114 114),Z384,Z384⟩,⟨Z1164,Z5557,Z1164,Z1164⟩,⟨Z2050,(R (R Z6688 u44 44) u64 64),Z2050,Z2050⟩,⟨(R u57 Z2949 57),(R (R Z7760 u44 44) u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1330,(R Z5677 u124 124),Z1330,Z1330⟩,⟨(R Z2320 u46 46),(R Z6954 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4986 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1592 91),Z6114,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2727 53),(R Z7280 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z228,Z3829,Z228,Z228⟩,⟨(R u117 Z1059 117),Z5303,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R Z6438 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2894,(R Z7517 u44 44),Z2894,Z2894⟩⟩,⟨⟨Z440,(R Z4230 u114 114),Z440,Z440⟩,⟨Z1205,(R (R Z5597 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2121 121),(R Z6761 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),(R (R Z7834 u44 44) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4464 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u91 Z1381 91),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2440,(R Z7022 u44 44),Z2440,Z2440⟩,Z3372⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,(R Z5051 u124 124),Z901,Z901⟩,⟨Z1706,Z6202,Z1706,Z1706⟩,⟨(R u117 Z2747 117),(R Z7348 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z302,Z3873,Z302,Z302⟩,⟨Z1104,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1104,Z1104⟩,⟨(R u110 Z1961 110),(R Z6530 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2911,(R Z7622 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u91 Z529 91),(R Z4292 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u57 Z1242 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u44 44),(R Z6851 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4572 u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1447,Z5831,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z961 91),(R Z5132 u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u103 Z1796 103),Z6286,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2763 53),(R Z7418 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4069 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1125,Z5414,Z1125,Z1125⟩,⟨(R u103 Z2018 103),(R Z6610 u44 44),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2933 121),(R (R Z7681 u44 44) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4407,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1294,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1294,Z1294⟩,⟨Z2236,(R Z6914 u47 47),Z2236,Z2236⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z736,Z4648,Z736,Z736⟩,⟨Z1496,Z5974,Z1496,Z1496⟩,⟨Z2661,Z7173,Z2661,Z2661⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z757,Z4938,Z757,Z757⟩,⟨Z1544,Z6062,Z1544,Z1544⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7247 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z6374,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R (R Z7480 u44 44) u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4187,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1169,(R Z5572 u114 114),Z1169,Z1169⟩,⟨(R u103 Z2059 103),(R (R Z6708 u47 47) u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2953 57),(R Z7775 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1337,(R Z5694 u114 114),Z1337,Z1337⟩,⟨(R u110 Z2325 110),(R Z6979 u47 47),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z851 65),(R (R Z4990 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 Z1596 91),Z6130,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2732 53),(R (R Z7286 u44 44) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3837,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1067 117),(R Z5310 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6454,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2898,(R Z7530 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z466 u14 14),Z4250,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1212,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z6787,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3039 121),(R (R (R Z7847 u44 44) u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4468 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1388 91),(R Z5785 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u103 Z2444 103),(R Z7034 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3378⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z915 u114 114),(R (R Z5102 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1729,(R Z6222 u47 47),Z1729,Z1729⟩,⟨(R u117 Z2751 117),(R Z7369 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3877,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1113,(R (R Z5376 u106 106) u114 114),Z1113,Z1113⟩,⟨(R u110 Z1967 110),(R Z6558 u47 47),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2918 57),Z7641,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,(R Z4302 u124 124),Z541,Z541⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5627 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,(R Z6873 u64 64),Z2219,Z2219⟩,Z3158⟩,⟨⟨Z707,Z4602,Z707,Z707⟩,⟨Z1459,(R (R Z5854 u114 114) u124 124),Z1459,Z1459⟩,⟨Z2576,(R Z7123 u44 44),Z2576,Z2576⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3735,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z5184 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),Z6306,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2787 117),(R Z7431 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4074,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1129,(R (R Z5513 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u103 Z2024 103),(R Z6634 u44 44),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z2937 121),(R Z7692 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4423 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1302,(R (R Z5643 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2240,Z6923,Z2240,Z2240⟩,(R Z3237 u47 47)⟩,⟨⟨Z740,(R (R Z4682 u114 114) u124 124),Z740,Z740⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨Z2667,(R Z7183 u44 44),Z2667,Z2667⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4969 u106 106),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1553,(R Z6082 u44 44),Z1553,Z1553⟩,⟨(R Z2717 u124 124),(R Z7260 u44 44),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3800,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1023,(R Z5255 u124 124),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z6394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2859,(R Z7488 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,(R (R Z5589 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2068,Z6716,Z2068,Z2068⟩,⟨(R u121 Z2979 121),(R (R Z7790 u44 44) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z637,(R (R Z4454 u32 32) u96 96),Z637,Z637⟩,⟨(R u91 Z1368 91),Z5701,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2347,(R Z6996 u44 44),Z2347,Z2347⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z875,Z5027,Z875,Z875⟩,⟨(R Z1603 u96 96),Z6162,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2738 117),Z7295,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z264,Z3858,Z264,Z264⟩,⟨Z1087,(R (R Z5340 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1924,Z6486,Z1924,Z1924⟩,⟨Z2903,Z7567,Z2903,Z2903⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4264 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1224,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1224,Z1224⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6801 u44 44),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u78 Z690 78),(R Z4491 u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u91 Z1392 91),(R Z5806 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2450 u112 112),(R Z7050 u47 47),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z938 u27 27),(R (R Z5119 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1762 u106 106) u114 114),Z6234,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2755 53),(R Z7387 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3881,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1117,Z5389,Z1117,Z1117⟩,⟨(R u103 Z2004 103),Z6577,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2925 57),(R Z7659 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4369 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5631 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2223,(R (R Z6882 u47 47) u64 64),Z2223,Z2223⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z713,Z4618,Z713,Z713⟩,⟨Z1472,(R Z5866 u124 124),Z1472,Z1472⟩,⟨Z2613,(R Z7144 u64 64),Z2613,Z2613⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3741,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),Z5226,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7443 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4092,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,(R (R Z5517 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u103 Z2028 103),(R Z6662 u47 47),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2941 121),(R (R Z7726 u44 44) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z611,(R (R (R Z4431 u32 32) u96 96) u106 106),Z611,Z611⟩,⟨Z1315,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6931 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3247⟩,⟨⟨Z744,(R Z4700 u124 124),Z744,Z744⟩,⟨Z1518,(R Z6010 u44 44),Z1518,Z1518⟩,⟨Z2671,Z7193,Z2671,Z2671⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z749,Z4708,Z749,Z749⟩,⟨Z1531,Z6030,Z1531,Z1531⟩,⟨Z2679,(R Z7210 u44 44),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z171 68),Z3761,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z6346 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R Z7458 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4140 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1160,(R (R Z5548 u106 106) u124 124),Z1160,Z1160⟩,⟨Z2045,(R Z6682 u44 44),Z2045,Z2045⟩,⟨Z2946,(R Z7753 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4438 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1327,(R (R Z5652 u32 32) u96 96),Z1327,Z1327⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6941 u44 44),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4983 u32 32) u96 96),Z811,Z811⟩,⟨(R (R Z1578 u27 27) u32 32),Z6102,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u53 Z2724 53),(R Z7273 u44 44),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1053 117),(R Z5282 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1891 53),Z6422,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2885 u64 64),Z7510,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4222,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1186,(R (R Z5594 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2089 57),Z6734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3002 57),(R Z7810 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4461 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1375 91),(R (R Z5758 u106 106) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z7008 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z891,(R (R Z5044 u114 114) u124 124),Z891,Z891⟩,⟨(R u65 Z1694 65),Z6186,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2743 117),(R Z7306 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨Z1100,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z6510,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,(R Z7587 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z517 u27 27),Z4278,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1233 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,(R Z6828 u64 64),Z2189,Z2189⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z695 78),(R Z4560 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1422 91),(R Z5814 u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7081 u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z954 91),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1787 u39 39),Z6270,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2760 53),(R Z7397 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1122,Z5408,Z1122,Z1122⟩,⟨(R u103 Z2012 103),(R Z6600 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2930 121),(R Z7677 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4375,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1288,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2232,Z6905,Z2232,Z2232⟩,(R u110 Z3203 110)⟩,⟨⟨Z733,Z4632,Z733,Z733⟩,⟨Z1487,Z5962,Z1487,Z1487⟩,⟨Z2649,(R (R Z7166 u44 44) u64 64),Z2649,Z2649⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z753,(R (R Z4908 u32 32) u96 96),Z753,Z753⟩,⟨Z1535,Z6046,Z1535,Z1535⟩,⟨Z2689,(R Z7235 u47 47),Z2689,Z2689⟩⟩,⟨⟨Z175,Z3776,Z175,Z175⟩,⟨(R u68 Z1008 68),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z6358,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2836 117),(R Z7476 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z387,Z4171,Z387,Z387⟩,⟨Z1165,Z5558,Z1165,Z1165⟩,⟨(R Z2053 u39 39),(R Z6702 u47 47),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2950 57),(R (R Z7762 u44 44) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4445 u32 32) u96 96) u114 114),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1331,Z5682,Z1331,Z1331⟩,⟨(R Z2321 u47 47),(R Z6966 u44 44),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4987 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1593,Z6118,Z1593,Z1593⟩,⟨(R u53 Z2728 53),(R Z7282 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3830,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1062 117),(R Z5304 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z6442,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2895,Z7520,Z2895,Z2895⟩⟩,⟨⟨Z456,Z4234,Z456,Z456⟩,⟨(R Z1206 u32 32),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2123 121),(R Z6763 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3036 121),(R (R Z7836 u44 44) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4465 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1384 91),(R Z5779 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u103 Z2441 103),(R Z7026 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3665,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,(R (R Z5060 u32 32) u96 96),Z911,Z911⟩,⟨Z1712,Z6206,Z1712,Z1712⟩,⟨(R u117 Z2748 117),(R Z7361 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z303 u39 39),Z3874,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1105,(R (R Z5350 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1962,Z6538,Z1962,Z1962⟩,⟨(R u57 Z2914 57),(R (R Z7624 u44 44) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4294,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1244 57),(R (R Z5624 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6855 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z699 78),(R (R Z4578 u106 106) u124 124),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1448,(R Z5835 u124 124),Z1448,Z1448⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7102 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z966,(R Z5159 u114 114),Z966,Z966⟩,⟨(R u103 Z1797 103),Z6294,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2781 117),(R Z7420 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4070 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1126,(R (R Z5509 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u103 Z2021 103),(R Z6618 u47 47),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2934 121),(R Z7685 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1296,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1296,Z1296⟩,⟨Z2237,(R Z6916 u64 64),Z2237,Z2237⟩,(R Z3233 u64 64)⟩,⟨⟨Z737,(R Z4674 u114 114),Z737,Z737⟩,⟨Z1497,Z5978,Z1497,Z1497⟩,⟨Z2663,Z7176,Z2663,Z2663⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4939 u32 32) u96 96),Z758,Z758⟩,⟨(R u78 Z1545 78),Z6070,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7248,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z199,Z3786,Z199,Z199⟩,⟨(R u68 Z1015 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z6378,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7482 u44 44) u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4190,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1172,(R Z5575 u114 114),Z1172,Z1172⟩,⟨(R u103 Z2060 103),(R Z6710 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2954 57),(R Z7784 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4450 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1338,(R (R Z5695 u114 114) u124 124),Z1338,Z1338⟩,⟨(R u110 Z2328 110),(R Z6981 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3611,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R Z5012 u106 106),Z859,Z859⟩,⟨(R u91 Z1597 91),Z6138,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2735 53),(R Z7290 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3839,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1069 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6462,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2899,(R (R Z7558 u44 44) u47 47),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z467 78),Z4258,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1215,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1215,Z1215⟩,⟨(R Z2131 u106 106),(R Z6792 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7848 u44 44) u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4474 u106 106),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u91 Z1389 91),Z5795,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u103 Z2445 103),(R (R Z7035 u47 47) u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3677,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z916 u114 114),(R (R Z5115 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1734,(R Z6224 u47 47),Z1734,Z1734⟩,⟨(R u117 Z2752 117),(R Z7382 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3878,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1114,(R Z5378 u106 106),Z1114,Z1114⟩,⟨(R u110 Z1968 110),Z6562,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2920 57),(R Z7642 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4303 u124 124),Z546,Z546⟩,⟨(R u121 Z1268 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R (R Z6875 u44 44) u47 47),Z2220,Z2220⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z708,Z4607,Z708,Z708⟩,⟨Z1469,(R Z5855 u114 114),Z1469,Z1469⟩,⟨Z2581,(R Z7127 u64 64),Z2581,Z2581⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3737,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R Z5195 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z6310,Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R Z7433 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4076,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1134,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1134,Z1134⟩,⟨(R u103 Z2025 103),(R Z6642 u47 47),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u121 Z2938 121),(R Z7696 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4424 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1305,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1305,Z1305⟩,⟨Z2241,Z6924,Z2241,Z2241⟩,Z3244⟩,⟨⟨Z741,(R Z4692 u114 114),Z741,Z741⟩,⟨Z1505,Z5994,Z1505,Z1505⟩,⟨Z2668,(R Z7185 u47 47),Z2668,Z2668⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4973 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1567,(R Z6090 u47 47),Z1567,Z1567⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7262 u47 47),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3801,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R Z5268 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R Z6398 u64 64),Z1865,Z1865⟩,⟨Z2878,Z7499,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R (R Z5590 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2072,Z6719,Z2072,Z2072⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R Z7795 u47 47) u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z641,(R (R Z4455 u32 32) u96 96),Z641,Z641⟩,⟨(R u91 Z1370 91),(R Z5702 u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u110 Z2382 110),(R Z6998 u47 47),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z882,Z5028,Z882,Z882⟩,⟨(R u1 Z1663 1),(R Z6166 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2739 117),Z7298,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3859,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1088,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1088,Z1088⟩,⟨Z1937,(R Z6490 u64 64),Z1937,Z1937⟩,⟨Z2904,(R Z7573 u44 44),Z2904,Z2904⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨(R Z1229 u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6805 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4494,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u91 Z1393 91),(R Z5808 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z7052 u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z941 u27 27),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6238,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2756 53),(R (R Z7389 u44 44) u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u103 Z327 103),Z3882,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1118,(R Z5403 u114 114),Z1118,Z1118⟩,⟨(R u103 Z2005 103),Z6578,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2926 57),(R Z7666 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4370 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2224,(R Z6883 u64 64),Z2224,Z2224⟩,(R Z3183 u46 46)⟩,⟨⟨Z716,Z4619,Z716,Z716⟩,⟨Z1473,Z5871,Z1473,Z1473⟩,⟨Z2623,(R Z7153 u44 44),Z2623,Z2623⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z986 4),Z5230,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z6326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z7448 u44 44),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4098 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1151,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1151,Z1151⟩,⟨(R u103 Z2029 103),Z6666,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2942 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z613,(R (R (R Z4432 u32 32) u96 96) u106 106),Z613,Z613⟩,⟨Z1316,(R (R Z5648 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2292 u106 106) u124 124),Z6934,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3258⟩,⟨⟨Z745,Z4703,Z745,Z745⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6018 u47 47),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2674,Z7194,Z2674,Z2674⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32662 ok32662)
