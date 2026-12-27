import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8560226080294565445652) (lf 90117)) (node (lf 11879653543) (lf 1080977167783411717) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8265069182209072152622) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 1044959917650018318) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3440973) (lf 107762474844186) (lf 1006739467)) (node (lf 62125695688749) (lf 1135033558256893959) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 1135009369000935482) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052578913616040) (lf 936838889090973732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403094675) (lf 3506545) (lf 101166210285606) (lf 10403094675)) (node (lf 12819259559) (lf 136351925076026) (lf 12819259559) (lf 12819259559)) (node (lf 12544308436063486623812) (lf 8855401038958056620110) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992464) (lf 124809335472216) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214780943) (lf 95666437472300) (lf 999913479639531588) (lf 2214780943)) (node (lf 12819341473) (lf 138554572243056) (lf 12819341473) (lf 12819341473)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 66527500640313) (lf 7010483402019495477262) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597575) (lf 3309861) (lf 7231844335302459260950) (lf 1597575)) (node (lf 12550758563) (lf 136347495596037) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 8265123225404600696878) (lf 6107521035) (lf 6107521035)) (node (lf 9003074083391570215076) (lf 15234924564) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 7674638256163890004000) (lf 9887797105876965343236)) (node (lf 1466419) (lf 12080021548) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 9298239979323086733370) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958091) (lf 1022418282294476848) (lf 1958091) (lf 1958091))) (node (node (lf 83572884127876) (lf 3416479) (lf 118759067680816) (lf 83572884127876)) (node (lf 16711622837) (lf 119860592590926) (lf 16711622837) (lf 16711622837)) (node (lf 122610110881991) (lf 9298194954321929224270) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 6493893502061884063756) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 123156108083344) (lf 918829990421299246) (lf 127556637229126) (lf 123156108083344)) (node (lf 13356277955) (lf 139650459451436) (lf 13356277955) (lf 13356277955)) (node (lf 138553499295962) (lf 9150621011627589025888) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007707) (lf 8560117990604973473806) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3195187) (lf 7969849206241004863510) (lf 122887)) (node (lf 90673421238059478307651596) (lf 1117010363385823237) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531337228) (lf 9298276001523035996206) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500755045) (lf 1022407285701640218) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927820697673220230) (lf 3490139) (lf 7674728328156437577760) (lf 927820697673220230)) (node (lf 31339638579221) (lf 11677630510) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573325) (lf 1080976068271833164) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389501005) (lf 1022435875017654328) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 12483354682) (lf 14899675192) (lf 3825410069)) (node (lf 103916399648923) (lf 2080852) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769431) (lf 1117015860944044116) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 88253503491431971867082756) (lf 139650056749061) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 1080981565829988396) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144037465621479630) (lf 9298276037806919712880) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1139548161054703836) (lf 108861181181966) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1187975) (lf 3506491) (lf 7231844337501482516506) (lf 1187975)) (node (lf 97318524477583) (lf 139652607565914) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 1144052855897817140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 1022421579755667488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715087) (lf 3408231) (lf 96768029491236) (lf 10805715087)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 1144040762880344140) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7449731119) (lf 1044959920871243838) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107127827) (lf 15436144742) (lf 7969885257028256448574) (lf 6107127827)) (node (lf 16980091061) (lf 125359358771296) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930377) (lf 8855419057754612645974) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564533) (lf 5682272792713718054926) (lf 7852564533) (lf 7852564533))) (node (node (lf 127005338427555) (lf 1026932871938015237) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 1117019159478976556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961617) (lf 1044959917515800588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 87970862596116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 14899380244) (lf 155659)) (node (lf 12416524453) (lf 1135020364117164037) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 963865983540953134) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 1022405086275698708) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3408207) (lf 990910675612794906) (lf 9597722763)) (node (lf 62125695672337) (lf 139653412872294) (lf 62125695672337) (lf 62125695672337)) (node (lf 131406606508239) (lf 8855401027962940342330) (lf 131406606508239) (lf 131406606508239)) (node (lf 909355) (lf 15235055652) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 3473779) (lf 14765309990) (lf 12013723795)) (node (lf 104465954128038) (lf 13690896460) (lf 104465954128038) (lf 104465954128038)) (node (lf 12544308434414017740820) (lf 8412697195586731589710) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074449) (lf 1044959922616074328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228079639) (lf 102263507337260) (lf 118760409858116) (lf 4228079639)) (node (lf 12685090993) (lf 17047715964) (lf 12685090993) (lf 12685090993)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543862660726840) (lf 990879888481452046) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335443) (lf 3309863) (lf 999887088273063958) (lf 1335443)) (node (lf 26941055131661) (lf 17046339589) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 9298140893534214635566) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798918) (lf 1022407285433204758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 79174300680324) (lf 3473751) (lf 999900283083882528) (lf 79174300680324)) (node (lf 11289668610479358230546) (lf 688172) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62127843434573) (lf 1144052856300470330) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056395) (lf 1022435874480783408) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3539325) (lf 14899609648) (lf 1237015)) (node (lf 16711622825) (lf 131955220676686) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 9298276019115222040654) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 999877191997177868) (lf 958515) (lf 958515))) (node (node (lf 3422855203) (lf 981880385204600878) (lf 14765654096) (lf 3422855203)) (node (lf 14161600707) (lf 1026933971449659436) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 9150621013826612281444) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056411) (lf 103363622961166) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3424565) (lf 104463671476246) (lf 1171591)) (node (lf 26941189349391) (lf 139652338728967) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793849541) (lf 1144026467618357300) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 1022425977399590938) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3408225) (lf 990900780410650656) (lf 1187857)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 8486466156383682871372) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980517101) (lf 15235219512) (lf 16980517101) (lf 16980517101))) (node (node (lf 5973155865) (lf 13825531982) (lf 107764756545596) (lf 5973155865)) (node (lf 9224227824150620029098) (lf 126458199326806) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769429) (lf 1117018059967332436) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 103363488743436) (lf 1859763) (lf 1859763))) (node (node (lf 1026919682161262724) (lf 963872580610506757) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649892996) (lf 1026940568519524396) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332287299617) (lf 1022398488668962828) (lf 53332287299617) (lf 53332287299617)) (node (lf 9335178535360133824700) (lf 118756785979406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1187973) (lf 3178821) (lf 87971265249306) (lf 1187973)) (node (lf 105015105904807) (lf 1080989262411497477) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898083468) (lf 8043699252721969889338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803301) (lf 1022435873407041568) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456909) (lf 3309929) (lf 103365099356196) (lf 11879456909)) (node (lf 134702322458773) (lf 136351522422836) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1144052857508429900) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 124809335324742) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738707979) (lf 16107233392) (lf 114361960628286) (lf 50031738707979)) (node (lf 1564859) (lf 138553498501216) (lf 1564859) (lf 1564859)) (node (lf 1117015867454570648) (lf 8855446079352376918102) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114357) (lf 7305586271203111387150) (lf 16712114357) (lf 16712114357))) (node (node (lf 1384489) (lf 1117004865827602437) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 139654620708908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764496) (lf 1022401787338113038) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 6789149498030877360148) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 7231817313704694988822) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 117656670355540) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 1116988373153251374) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644037) (lf 1022420479438716948) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3211601) (lf 14765211674) (lf 10403045515)) (node (lf 11879702697) (lf 139654083772421) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 8855419042361449857082) (lf 122609439694991) (lf 122609439694991)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 999902483180912688) (lf 7748434236364146507923)) (node (lf 104465551376534) (lf 125358016593996) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 9298140911126400680014) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 1802339) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1288063580436086798) (lf 125353251864620) (lf 7969930297422576746566) (lf 1288063580436086798)) (node (lf 855787295642878112) (lf 139649654046764) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9224362949183415074970) (lf 9150666044325327929434) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905641107641) (lf 90169483231246) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 106501) (lf 3522861) (lf 7305658333195195957270) (lf 106501)) (node (lf 26941055082509) (lf 1026938371710943318) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1144037462332145710) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 1022425977131155478) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5301739535) (lf 3227993) (lf 999902482107170848) (lf 5301739535)) (node (lf 12148170899) (lf 16107044908) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 8486430127586663841868) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 15235153968) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 1089580) (lf 7969849224932702535736) (lf 14429642899)) (node (lf 16711622809) (lf 14362001492) (lf 16711622809) (lf 16711622809)) (node (lf 972895731106496662) (lf 1117010363385823316) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 11208532131) (lf 1135002771930857477) (lf 14765719640) (lf 11208532131)) (node (lf 46734412161093) (lf 119852807913516) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202833862871) (lf 1144046262049177700) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347516) (lf 990896381156114446) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335879) (lf 3211577) (lf 114359276273686) (lf 335879)) (node (lf 34637770711055) (lf 1080983764853276677) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 8265123228703135580212) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738601) (lf 138003608715290) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957263) (lf 3514795) (lf 999917875270189088) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 138550143057966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353741) (lf 9150566957436944203852) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484301) (lf 1044959920737026108) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877015) (lf 14362402902) (lf 114361826410556) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 17047404630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103972048106303450790821912) (lf 139653412601940) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599349) (lf 114358605185036) (lf 8389599349) (lf 8389599349))) (node (node (lf 10846892702916925472774) (lf 1135009369000722437) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217785703672605851654) (lf 1080987063388209196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401054597152) (lf 1022407284762116108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511576254) (lf 127552879132686) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1253521) (lf 3342661) (lf 101165404979226) (lf 1253521)) (node (lf 131404458745999) (lf 1117018059967332357) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 927843783457488954) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899561) (lf 15235022880) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027202705) (lf 3457387) (lf 107763145932836) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 113262180548666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 1035941170838667342) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 1022435876628267088) (lf 17114718415) (lf 17114718415))) (node (node (lf 119857170497674) (lf 16644104312) (lf 118760007204926) (lf 119857170497674)) (node (lf 2089151) (lf 136354743648356) (lf 2089151) (lf 2089151)) (node (lf 1794139) (lf 9150621006130030886998) (lf 1794139) (lf 1794139)) (node (lf 1135043461982748852) (lf 5903651735997144842254) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7046766631) (lf 139651668041804) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 7527109347266800336942) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976446263456) (lf 1022420479036063758) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244301) (lf 999900282278576148) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 8559982887014198624278) (lf 1597573)) (node (lf 3959808043) (lf 126452763508820) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 8855401021365870575662) (lf 6107537483) (lf 6107537483)) (node (lf 134705543946405) (lf 1022431474555158548) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624369291) (lf 3375445) (lf 6789149504627947126816) (lf 13624369291)) (node (lf 132503030849681) (lf 139654620815480) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125297862) (lf 8855446063959214129210) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 107763951239216) (lf 10182981044251920580612)) (node (lf 11511308765289616048152) (lf 138552156323916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12618104419007622332438) (lf 9150593980134220103758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367919587504) (lf 2056414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6509830161) (lf 17046011909) (lf 118760544075846) (lf 6509830161)) (node (lf 104465954111648) (lf 1026919677798285356) (lf 104465954111648) (lf 104465954111648)) (node (lf 139103053766861) (lf 1144052858447954010) (lf 139103053766861) (lf 139103053766861)) (node (lf 136905573990584) (lf 999895883829346318) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1155205) (lf 3457327) (lf 999900282412793878) (lf 1155205)) (node (lf 33538124849165) (lf 1080981565829988357) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 1144040760867078190) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1071984270166999206) (lf 124809469149206) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 113809185431691) (lf 3359067) (lf 999903581618815008) (lf 113809185431691)) (node (lf 12550824099) (lf 98967723868206) (lf 12550824099) (lf 12550824099)) (node (lf 101553901283135817486237712) (lf 1144027568740614220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194605) (lf 1022421581366280248) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 12080021509) (lf 999917876880801848) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 15435874388) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 1117012562409111636) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 6493974566855176880140) (lf 2056437) (lf 2056437))) (node (node (lf 8338730055520019054755) (lf 98961684070407) (lf 15571075176) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 131948912214060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 9298240003512342544486) (lf 140202699612367) (lf 140202699612367)) (node (lf 139104664527069) (lf 999906878945787918) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 335897) (lf 3359035) (lf 14765178902) (lf 335897)) (node (lf 91277957943849737030778894) (lf 1135026961187028999) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 1144039661758087220) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205353373736) (lf 1022408385615937568) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288604689) (lf 3457381) (lf 14899478560) (lf 3288604689)) (node (lf 99517816152213) (lf 113261777895476) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 1144037464345411660) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 16845865020) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416458905) (lf 15301640197) (lf 14765490236) (lf 12416458905)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 1135043453861691476) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566565) (lf 127552744914956) (lf 8389566565) (lf 8389566565))) (node (node (lf 11342766243) (lf 112159112200268) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 1117018059967332396) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025212065) (lf 1022425976460066828) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293443) (lf 84672327663636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1646745) (lf 3293511) (lf 990896381961420826) (lf 1646745)) (node (lf 8781505959783715651726) (lf 139653278638180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758551566) (lf 963872580610719802) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9150666052579048063144) (lf 1022418281489170468) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812111379) (lf 3408241) (lf 14765293604) (lf 1812111379)) (node (lf 12416606359) (lf 123157785346106) (lf 12416606359) (lf 12416606359)) (node (lf 14698569875) (lf 139651801841742) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 13959454800) (lf 1974385) (lf 1974385))) (node (node (lf 981886983751221386) (lf 2080773) (lf 14899724350) (lf 981886983751221386)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (node (lf 12765696388194831515674) (lf 9298276023513268551766) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2039929) (lf 990876589946519566) (lf 2039929) (lf 2039929))) (node (node (lf 3825606697) (lf 981897977390645326) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9150503890549486485550) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 1022435872199081998) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 999903580813508628) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 114359142055956) (lf 90119)) (node (lf 12416524455) (lf 1080977169192976462) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 8486430111093989425198) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 15234875406) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3457357) (lf 108861986488346) (lf 1812045835)) (node (lf 62125695688745) (lf 139653412601861) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609573945543) (lf 139650459664442) (lf 122609573945543) (lf 122609573945543)) (node (lf 893003) (lf 1022431475628900388) (lf 893003) (lf 893003))) (node (node (lf 12013707411) (lf 3359091) (lf 999902482509824038) (lf 12013707411)) (node (lf 12819259543) (lf 138550948364346) (lf 12819259543) (lf 12819259543)) (node (lf 12544182333624451366932) (lf 9298122896727891165262) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312605488510992432) (lf 122060287008856) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228128791) (lf 98959536521221) (lf 8560226106682844512324) (lf 4228128791)) (node (lf 12819308721) (lf 17047617648) (lf 12819308721) (lf 12819308721)) (node (lf 121510733439131) (lf 9298167939321234718810) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164312) (lf 7231844330904412749838) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3162407) (lf 7305631311597431685142) (lf 1204363)) (node (lf 12550758539) (lf 136347495596039) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8412697177994545545262) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 16845537300) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 999895885037305888) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 12482723884) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092016033906830) (lf 1144046259230605370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958059) (lf 1022424879364341808) (lf 1958059) (lf 1958059))) (node (node (lf 810731505810817156) (lf 3441021) (lf 122060556075056) (lf 810731505810817156)) (node (lf 1515689) (lf 123159127523406) (lf 1515689) (lf 1515689)) (node (lf 122610110881943) (lf 1144040763014561870) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 7010402336126691033100) (lf 974965) (lf 974965))) (node (node (lf 1335331) (lf 927837185984806917) (lf 990910679236673616) (lf 1335331)) (node (lf 13624713411) (lf 112155823800364) (lf 13624713411) (lf 13624713411)) (node (lf 1135030266232520908) (lf 9150666047623862812768) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007675) (lf 101164599672846) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3309875) (lf 990896381692985366) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1135024762163740677) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 1144050656471875630) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498665) (lf 1022408385213284378) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842263877932630150) (lf 3539291) (lf 990899680899006496) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 117659421818926) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595533) (lf 1117004865827668044) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389500973) (lf 124809335210040) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 13690830853) (lf 999903583497863228) (lf 5972893717)) (node (lf 103916399583387) (lf 119861129461846) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882121) (lf 1135030259721961556) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 810740302977712260) (lf 139650057412660) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8412634141899923931268) (lf 1117010363385823276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144037465621446862) (lf 1144052859924349040) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1139548161054703804) (lf 114358739402766) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1253511) (lf 3522875) (lf 7969714100451206758426) (lf 1253511)) (node (lf 131403519221927) (lf 1080987064797626464) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 7600977394952135344186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404841) (lf 1022424878290599968) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3424615) (lf 7010591500505180471332) (lf 11879456911)) (node (lf 134702591025301) (lf 125356405981236) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906933904) (lf 1144046260438564940) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194343) (lf 15235317828) (lf 16175194343) (lf 16175194343))) (node (node (lf 6107127819) (lf 16107044869) (lf 7969930293024530235454) (lf 6107127819)) (node (lf 138551150198964) (lf 126458870415456) (lf 138551150198964) (lf 138551150198964)) (node (lf 136904298930329) (lf 9298140915524447191126) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852433461) (lf 5903633721598635327502) (lf 7852433461) (lf 7852433461))) (node (node (lf 15503515811) (lf 1026932874152804428) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 139653412601900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961569) (lf 15234859020) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 7010501419716539875348) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3359007) (lf 127553281785876) (lf 548875)) (node (lf 15637749925) (lf 139651801792517) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 981880382318870574) (lf 14564270277) (lf 14564270277)) (node (lf 107598678058756990325784612) (lf 1022407285298987028) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403029131) (lf 3440975) (lf 999917874867535898) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1135039055815114757) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945487) (lf 9298122885732774887482) (lf 122609573945487) (lf 122609573945487)) (node (lf 811083) (lf 1022413883576811558) (lf 811083) (lf 811083))) (node (node (lf 14161207443) (lf 3506547) (lf 127554489745446) (lf 14161207443)) (node (lf 104465954128022) (lf 117661435084876) (lf 104465954128022) (lf 104465954128022)) (node (lf 12544308436063486509076) (lf 8486484171881704013902) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507192074417) (lf 15235481688) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228079631) (lf 113254932512773) (lf 14765555780) (lf 4228079631)) (node (lf 12685090977) (lf 810743593928343596) (lf 12685090977) (lf 12685090977)) (node (lf 9224371956933029675210) (lf 9150621008329054142554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496542763149099064) (lf 999887087736193038) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3375405) (lf 8560009908611962896406) (lf 1597587)) (node (lf 33538124898341) (lf 17046741076) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198019) (lf 1144034163797213230) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798886) (lf 1022408384944848918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918813498284261508) (lf 3490135) (lf 8560118000500578123808) (lf 918813498284261508)) (node (lf 1482931) (lf 14362001452) (lf 1482931) (lf 1482931)) (node (lf 44535523155985) (lf 927853679062138956) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056363) (lf 124809335144496) (lf 2056363) (lf 2056363))) (node (node (lf 10256777027746147745798) (lf 3383707) (lf 127555160834096) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 136353267253326) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 1144052857642647630) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 78074720927756) (lf 974947) (lf 974947))) (node (node (lf 2886000675) (lf 1026916381478387758) (lf 14899871824) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1080977167783411756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 9298194966416557129828) (lf 123710025195727) (lf 123710025195727)) (node (lf 2056379) (lf 7231979438893234110478) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3473717) (lf 107762206408726) (lf 1237127)) (node (lf 34637904994343) (lf 1026940568519524357) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849485) (lf 8855364995867386429492) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642341) (lf 1022431474957811738) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3440993) (lf 108862389141536) (lf 1140973581)) (node (lf 33538661720085) (lf 126455514972206) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353743) (lf 9150548943038434689100) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177933) (lf 1022425979681292348) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268893333) (lf 688133) (lf 108864268189756) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 131955757547606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287332377) (lf 1135032458745249876) (lf 53332287332377) (lf 53332287332377)) (node (lf 1728691) (lf 104463000387596) (lf 1728691) (lf 1728691))) (node (node (lf 1026919682362613892) (lf 1026922976333217797) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 1080983764853276716) (lf 1630279) (lf 1630279)) (node (lf 193520556769360) (lf 1022399588180606988) (lf 193520556769360) (lf 193520556769360)) (node (lf 140203773386943) (lf 122060555796494) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1253509) (lf 3195205) (lf 8560027925209495666714) (lf 1253509)) (node (lf 96218744414351) (lf 1080989263820882020) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 124809335013408) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940557) (lf 3359083) (lf 104464611000356) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107603027) (lf 963883575726997582) (lf 6107603027) (lf 6107603027)) (node (lf 17114718439) (lf 124809469542470) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 16643981317) (lf 990910678028714046) (lf 120409073868947)) (node (lf 12819325103) (lf 17047486560) (lf 12819325103) (lf 12819325103)) (node (lf 1117012018962432152) (lf 1144037465016500310) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549861) (lf 990874390923231246) (lf 16980549861) (lf 16980549861))) (node (node (lf 2751782949) (lf 139651667558405) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 139654889177132) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 1022405085873045518) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 990888684977258516) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 7969687076654419230742) (lf 1138821)) (node (lf 1400875) (lf 119852807913477) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1135002771931168814) (lf 15638143177) (lf 15638143177)) (node (lf 134705812644005) (lf 1022421578950361108) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3244369) (lf 14899429402) (lf 11476787339)) (node (lf 132503030849705) (lf 139654083772423) (lf 132503030849705) (lf 132503030849705)) (node (lf 131406606491847) (lf 9298140900131284402234) (lf 131406606491847) (lf 131406606491847)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 3424633) (lf 103365904662576) (lf 1220629)) (node (lf 1515577) (lf 126457528238156) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1144034165944696910) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507057660081) (lf 1859804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1288063580033433614) (lf 131948911886341) (lf 8560226107782356140102) (lf 1288063580033433614)) (node (lf 104466222612656) (lf 918833285130780716) (lf 104466222612656) (lf 104466222612656)) (node (lf 9224371956382669815962) (lf 9298239996915272777818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136904835801273) (lf 7674593210272011567118) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 172037) (lf 3359023) (lf 91269531746326) (lf 172037)) (node (lf 33538393350157) (lf 1035945568885194757) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 9298185929530488422446) (lf 14698504331) (lf 14698504331)) (node (lf 131407277777063) (lf 1022431474689376278) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5301985295) (lf 3277145) (lf 103364830920736) (lf 5301985295)) (node (lf 1532083) (lf 16643981356) (lf 1532083) (lf 1532083)) (node (lf 62127843418129) (lf 8855365009061525962828) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194661) (lf 11812167728) (lf 7584194661) (lf 7584194661))) (node (node (lf 963853893275631750) (lf 360455) (lf 999903583229427768) (lf 963853893275631750)) (node (lf 1531963) (lf 14630469716) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 1135024762163740756) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 811059) (lf 8559955859918876213260) (lf 811059) (lf 811059))) (node (node (lf 11476967587) (lf 139649654046725) (lf 14899937368) (lf 11476967587)) (node (lf 55531042054213) (lf 123151745450028) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202833862863) (lf 9298276031209849946212) (lf 140202833862863) (lf 140202833862863)) (node (lf 1711436586065756220) (lf 999903580410855438) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 204817) (lf 3227961) (lf 999917874599100438) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1080983766262743130) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960662733) (lf 8855419039062914973748) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642313) (lf 15234973722) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 3375461) (lf 118757993938976) (lf 2214731789)) (node (lf 101716973740197) (lf 17047076910) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 1144034165810479180) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135039063399366860) (lf 12617277500) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10805780629) (lf 14630469637) (lf 990910677894496316) (lf 10805780629)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584074776) (lf 1117024657037197396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 118756651761676) (lf 8121131109) (lf 8121131109))) (node (node (lf 88859811084653856798556166) (lf 139650459451397) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 139653009899564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401054597152) (lf 1022408384273760268) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555359906676926) (lf 5903633724897170210836) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384593) (lf 3162439) (lf 999902481704517658) (lf 1384593)) (node (lf 7010555477762724118670) (lf 1117018059967332359) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 8265069188806141919290) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803273) (lf 16845635616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3506539) (lf 114360215797796) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 12482936890) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 1080977167783460942) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 124809335406672) (lf 17114718383) (lf 17114718383))) (node (node (lf 119859250946194) (lf 16912449541) (lf 122060556189758) (lf 119859250946194)) (node (lf 17114325167) (lf 138553766936676) (lf 17114325167) (lf 17114325167)) (node (lf 1558312547387064394) (lf 1144040763551432790) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 8121147495) (lf 7010456380421731205134) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288670245) (lf 113255335444485) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 7600977388355065577518) (lf 7047028807) (lf 7047028807)) (node (lf 1013430876934635680) (lf 1022425976594284558) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260685) (lf 101165002326036) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3359011) (lf 84672461881366) (lf 1138823)) (node (lf 11745452195) (lf 131948912214021) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 9150548926545760272430) (lf 6107553867) (lf 6107553867)) (node (lf 9003074085041039229124) (lf 1022435872601735188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7305658338692754096160) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 139654620708871) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9298185936127558189114) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941675) (lf 1044959919260631078) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 108863462883376) (lf 83418980840614172431630340)) (node (lf 1405189058262794264) (lf 17047322700) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610110882003) (lf 1144037464479629390) (lf 122610110882003) (lf 122610110882003)) (node (lf 8892402629997261095088) (lf 15571116136) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1297089471455625232) (lf 17046011911) (lf 122060556255302) (lf 1297089471455625232)) (node (lf 103366442483872) (lf 139650056749100) (lf 103366442483872) (lf 103366442483872)) (node (lf 139103322218701) (lf 8486529217773582450784) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121530463204868280) (lf 8560081961807954444302) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1220741) (lf 3506479) (lf 101165136543766) (lf 1220741)) (node (lf 59927477723149) (lf 1080981567239487574) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 9150666020136072118318) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071983720075411622) (lf 1044959918186889238) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113811198713999) (lf 3391835) (lf 8560145022098342395936) (lf 113811198713999)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 963882476215369804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389501029) (lf 1022425979412856888) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 12080685108) (lf 118759604551736) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 16107044948) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 1135026961187029076) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007267) (lf 7674566187574735667212) (lf 2007267) (lf 2007267))) (node (node (lf 1351717) (lf 1026919677798285317) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 136347495596076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579599) (lf 1144046262183395430) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104664527037) (lf 107761669537806) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 598057) (lf 3391803) (lf 14899396630) (lf 598057)) (node (lf 97318524510375) (lf 139652607197189) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1144040761269731380) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404901) (lf 1022413883174158368) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5436088337) (lf 3506533) (lf 127554087092256) (lf 5436088337)) (node (lf 103916265447589) (lf 12080283700) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966728) (lf 8855473095452583051340) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7584210991) (lf 936853182742134846) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563942553) (lf 15301910628) (lf 14899707964) (lf 14563942553)) (node (lf 68723570810925) (lf 136354072559706) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622509721) (lf 8265123247394833252438) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566549) (lf 990873291411587086) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745435815) (lf 963882479369502796) (lf 11745435815) (lf 11745435815)) (node (lf 127007486173379) (lf 1135032458745249836) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025179345) (lf 1022431474018287628) (lf 123710025179345) (lf 123710025179345)) (node (lf 3416479) (lf 6789122476433113088020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646761) (lf 3342663) (lf 999903581216161818) (lf 1646761)) (node (lf 8781505959783715618958) (lf 139653278654564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758518798) (lf 981886979388637242) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8855486620552901755048) (lf 1022420480512458788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3422724115) (lf 3441009) (lf 14899511332) (lf 3422724115)) (node (lf 12819308711) (lf 125356808634426) (lf 12819308711) (lf 12819308711)) (node (lf 981902380672499858) (lf 8043744299713359953998) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856913489) (lf 15235416144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214813719) (lf 2080901) (lf 127556100358206) (lf 2214813719)) (node (lf 17114325167) (lf 138553901154406) (lf 17114325167) (lf 17114325167)) (node (lf 12765696388194831515674) (lf 1144052858179518550) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66528440295513) (lf 999883789201260558) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7046832169) (lf 1026933971449659397) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1144026467215704110) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 120955809325070) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 104463537258516) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 999917874464882708) (lf 155655)) (node (lf 15637749927) (lf 1117005965339246597) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 8855364992568851546158) (lf 14564270279) (lf 14564270279)) (node (lf 57731139018789) (lf 16845488142) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885787659) (lf 3490125) (lf 990906277566218266) (lf 2885787659)) (node (lf 62125695688721) (lf 139653412855910) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405666967751) (lf 8043744288718243676218) (lf 131405666967751) (lf 131405666967751)) (node (lf 892971) (lf 1022435873675477028) (lf 892971) (lf 892971))) (node (node (lf 14161191059) (lf 3391859) (lf 103365233573926) (lf 14161191059)) (node (lf 12013854871) (lf 17047175226) (lf 12013854871) (lf 12013854871)) (node (lf 12544308436063486623764) (lf 1144031966921408590) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510795824) (lf 124809469689944) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228128783) (lf 98964972404780) (lf 114362363281476) (lf 4228128783)) (node (lf 12819308705) (lf 138555109113976) (lf 12819308705) (lf 12819308705)) (node (lf 121510733373595) (lf 1144037465284935770) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 7674566188674247294990) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3211559) (lf 7969714098252183502870) (lf 1335435)) (node (lf 837765199679471754) (lf 138546787287045) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 8855419035764380090414) (lf 13758980291) (lf 13758980291)) (node (lf 65427989127207) (lf 1022401787874983958) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9887797121270329483268) (lf 3408215) (lf 96767761055776) (lf 9887797121270329483268)) (node (lf 3959840803) (lf 13690830892) (lf 3959840803) (lf 3959840803)) (node (lf 1712209) (lf 9298276008120105762874) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 1022425978875985968) (lf 1859787) (lf 1859787))) (node (node (lf 98966046916740) (lf 3473789) (lf 1044956071641022512) (lf 98966046916740)) (node (lf 1515673) (lf 125358150811726) (lf 1515673) (lf 1515673)) (node (lf 119311441649815) (lf 9298239990318203011150) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 7674485122781442850828) (lf 958563) (lf 958563))) (node (node (lf 2617548835) (lf 963865983540641797) (lf 118761215164496) (lf 2617548835)) (node (lf 14161584323) (lf 139651667558444) (lf 14161584323) (lf 14161584323)) (node (lf 138553297944780) (lf 1144046261780742240) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072827) (lf 999902480899211278) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3375413) (lf 999903580947726358) (lf 319495)) (node (lf 1433647) (lf 1135024762163740679) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 1144052855495163950) (lf 121510062301387) (lf 121510062301387)) (node (lf 66528037642343) (lf 1022418280818081818) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927837190414786694) (lf 3318163) (lf 107762877497376) (lf 927837190414786694)) (node (lf 33538930286629) (lf 119858445107246) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1135019264605585484) (lf 114912858316945) (lf 114912858316945)) (node (lf 7315497005) (lf 124809469427768) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 13691297868) (lf 104466221613116) (lf 3825475609)) (node (lf 105015911276699) (lf 123159664394326) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 139653009899604) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056371) (lf 96766418878476) (lf 2056371) (lf 2056371))) (node (node (lf 1026913085091496068) (lf 139650056749063) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026930679425286276) (lf 139652338729004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144036915530088654) (lf 1144052860461219960) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1139548161054572732) (lf 990910674807488526) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1384583) (lf 3350935) (lf 990879889286758426) (lf 1384583)) (node (lf 105015240155279) (lf 1035953267547095140) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 918836584202731578) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 1022425977802244128) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940559) (lf 3457383) (lf 990893084097576996) (lf 14026940559)) (node (lf 134702859460773) (lf 126455917625396) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609772716176) (lf 9298276018015710412876) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 1022431477910601798) (lf 17114734831) (lf 17114734831))) (node (node (lf 6107389979) (lf 16107217008) (lf 990906279982137406) (lf 6107389979)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570696) (lf 1144034166481567830) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980582645) (lf 7010438366023221690382) (lf 16980582645) (lf 16980582645))) (node (node (lf 15503581351) (lf 1035940073407561804) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 139654083772460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890896033) (lf 1022398488803180558) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 5903651740395191353366) (lf 286739)) (node (lf 12416589993) (lf 139651802243150) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1008901980485746734) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076771388835266596) (lf 1022413882368851988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3457359) (lf 118757591285786) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 1135039056419192944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131405666967695) (lf 1144031965579231290) (lf 131405666967695) (lf 131405666967695)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 12013756563) (lf 3252619) (lf 990893084902883376) (lf 12013756563)) (node (lf 101167016493206) (lf 119860458373196) (lf 101167016493206) (lf 101167016493206)) (node (lf 1761367) (lf 8855419053356566134862) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 16846094424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228046863) (lf 5637505031) (lf 14899773508) (lf 4228046863)) (node (lf 12685025441) (lf 95663149137964) (lf 12685025441) (lf 12685025441)) (node (lf 9224371956933029675162) (lf 9298194960918998990938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238745) (lf 87970459942926) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3440941) (lf 87970996813846) (lf 1597603)) (node (lf 24741897609229) (lf 981902372551442437) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 8855446057362144362542) (lf 14698537163) (lf 14698537163)) (node (lf 108203214755541699262988326) (lf 1022413882503069718) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112159649513604) (lf 3178841) (lf 101165807632416) (lf 112159649513604)) (node (lf 12550840499) (lf 14630469676) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412361) (lf 8265069198701746569292) (lf 53331750412361) (lf 53331750412361)) (node (lf 1663147) (lf 1044959919931719728) (lf 1663147) (lf 1663147))) (node (node (lf 10268893331) (lf 17046757381) (lf 7010609525898806263864) (lf 10268893331)) (node (lf 16711622837) (lf 138552290541646) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 981902372551442516) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 3422871587) (lf 1080959575597105157) (lf 127557308317776) (lf 3422871587)) (node (lf 1613893) (lf 139651801792556) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 1144040764490956900) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 7674701296663068655630) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3506485) (lf 108861718052886) (lf 1368199)) (node (lf 26941189316623) (lf 1026940570734198874) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 1080962874132299828) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227529) (lf 1022435873004388378) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731791) (lf 3473761) (lf 990906277968871456) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573265) (lf 1144031966787190860) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980484325) (lf 1022431477239513148) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 1089620) (lf 990906279847919676) (lf 10805780631)) (node (lf 9224227824150619963546) (lf 136353804124246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 1080990361923141716) (lf 66526426865689) (lf 66526426865689)) (node (lf 1126034062429536434) (lf 107761535320076) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1368103) (lf 1026922978548154426) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1117012562409111596) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556769312) (lf 1022401787203895308) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204511707358) (lf 14765113358) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1384581) (lf 3227973) (lf 999895884634652698) (lf 1384581)) (node (lf 105015105904783) (lf 1080989262411497479) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139655) (lf 8855355991966666555450) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388457) (lf 124809469231136) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879587985) (lf 3391851) (lf 7674728330355460833316) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 17047126068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 981897974504915022) (lf 6107619411) (lf 6107619411)) (node (lf 16040911055) (lf 1044959921408114758) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868939) (lf 16644087928) (lf 999917877283455038) (lf 120409073868939)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (node (lf 9150593986187843141784) (lf 8486529212276024311894) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980549813) (lf 999881590177972238) (lf 16980549813) (lf 16980549813))) (node (node (lf 3288670247) (lf 139651668025420) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 8855247898978539700270) (lf 4899528773) (lf 4899528773)) (node (lf 1013431976714764448) (lf 1022408384407977998) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178765) (lf 96766955749396) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 990876590483390486) (lf 1204357)) (node (lf 3154485291) (lf 125351037140997) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 139649654358062) (lf 1663051) (lf 1663051)) (node (lf 128108474179749) (lf 1022425976996937748) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3260753) (lf 127553684439066) (lf 13624270987)) (node (lf 11879702673) (lf 1135043453861691397) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1144034164602519610) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941731) (lf 936839988602601510) (lf 1941731) (lf 1941731))) (node (node (lf 46732801155093) (lf 3449251) (lf 104465416306736) (lf 46732801155093)) (node (lf 66524279119913) (lf 131955086458956) (lf 66524279119913) (lf 66524279119913)) (node (lf 12618104419557713788950) (lf 8486511193479468286030) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132506789224625) (lf 2056412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1318945) (lf 131948911886343) (lf 114362497499206) (lf 1318945)) (node (lf 104466222612640) (lf 927840484519739436) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890977997) (lf 1144046261378089050) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905574121688) (lf 8560036925811680657422) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 303109) (lf 3408175) (lf 999895884366217238) (lf 303109)) (node (lf 59927477755949) (lf 1035945568885194759) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679437) (lf 8855473078959908634670) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 1022435872735952918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3293529) (lf 7969849211738563002400) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 16912449580) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 9150512914241415659596) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389533805) (lf 16845766704) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 1105964) (lf 104465953177656) (lf 1253401)) (node (lf 34638710399003) (lf 15033172052) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 139652338729044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 679987) (lf 82472767504396) (lf 679987) (lf 679987))) (node (node (lf 12013838499) (lf 837768495663366196) (lf 1818844) (lf 12013838499)) (node (lf 55531042086981) (lf 125351037141036) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 1144050660095754340) (lf 122610245099727) (lf 122610245099727)) (node (lf 1711436586065690684) (lf 8560145012202737745934) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 335889) (lf 3277113) (lf 118757322850326) (lf 335889)) (node (lf 91277957880799342247591950) (lf 1117012562409111557) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 1144034164199866420) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 16845586458) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 3391845) (lf 122060555943968) (lf 3288473613)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 15235252284) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 14630821978) (lf 999917877149237308) (lf 12416393365)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297449857048) (lf 1135039055815114836) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131093) (lf 14765096972) (lf 8121131093) (lf 8121131093))) (node (node (lf 10847144904496058220550) (lf 927853682350473292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768226848774) (lf 1035953265466703916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212121) (lf 1022418279878557708) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162371) (lf 6789077440436839301140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3211591) (lf 103364428267546) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1135032458745249797) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 8855364999165921312826) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 136905372803241) (lf 1022408385884373028) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1204243) (lf 3285391) (lf 118758262374436) (lf 1204243)) (node (lf 9002857885867424645268) (lf 117660227125306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1117005965339295822) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 124809469624400) (lf 16040714415) (lf 16040714415))) (node (node (lf 119859250946186) (lf 16912523388) (lf 14765506622) (lf 119859250946186)) (node (lf 12819325103) (lf 17047519332) (lf 12819325103) (lf 12819325103)) (node (lf 1558312547387064346) (lf 9298239994716249522262) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 8121147479) (lf 7231817309306648477710) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825541157) (lf 113258623828046) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 918829987132964910) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 936826794463068174) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 7010609506107596963860) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 6789122477532624715798) (lf 1204359)) (node (lf 12550791339) (lf 131950321729620) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 9298122879135705120814) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041039229092) (lf 124809469132820) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3424597) (lf 8560036935707285307424) (lf 1155085)) (node (lf 16174686353) (lf 139654889177093) (lf 16174686353) (lf 16174686353)) (node (lf 8781587041621250719886) (lf 1144039662160740410) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958115) (lf 15235072038) (lf 1958115) (lf 1958115))) (node (node (lf 10182981059645284720644) (lf 3375485) (lf 114361021104176) (lf 10182981059645284720644)) (node (lf 11511308765289616048152) (lf 13825114190) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748167) (lf 8855464089352839921742) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 5460875833932270125068) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15100813465) (lf 837765192095219717) (lf 14765572166) (lf 15100813465)) (node (lf 1597507) (lf 1026922976333217836) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520908) (lf 1144039664710877280) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136904768684216) (lf 96766553096206) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1351813) (lf 3211569) (lf 999902481436082198) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 1080981565829988359) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 9298239972726016966702) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908841) (lf 16845553686) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3440987) (lf 104464342564896) (lf 113811198697611)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 981896874993287244) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 936849884207251512) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 12080701492) (lf 1044956072177893432) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 16643981396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882133) (lf 139652607197268) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 990879888347234316) (lf 2007251) (lf 2007251))) (node (node (lf 55528894308389) (lf 1026919677798285319) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 17046339628) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926708973774) (lf 1144050660229972070) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 139104664395965) (lf 990900779202691086) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 127553416003606) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 139652607549530) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 1144046258827952180) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835916005) (lf 1022418281220735008) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436219409) (lf 3539301) (lf 91270471270436) (lf 5436219409)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 8265082710607389065360) (lf 9150621000632472748108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 1022431477373730878) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 15301927012) (lf 127555966140476) (lf 14564139161)) (node (lf 12685107381) (lf 138553095848026) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043081) (lf 8412697199984778100822) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566517) (lf 8559955861018387841038) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503532199) (lf 981896874993221637) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 139653278367788) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 1022435872064864268) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 990879888884105236) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 3375437) (lf 8560145018799807512602) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1080990363466727526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920480632667160590) (lf 1080966172667183162) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9150634525732254580904) (lf 1022421580024102948) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3422773267) (lf 3457393) (lf 127554355527716) (lf 3422773267)) (node (lf 12819308695) (lf 126456320278586) (lf 12819308695) (lf 12819308695)) (node (lf 48933972369477) (lf 8412679181188222074958) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 16846028880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214813711) (lf 2080775) (lf 999907982081310788) (lf 2214813711)) (node (lf 12819341497) (lf 17047535718) (lf 12819341497) (lf 12819341497)) (node (lf 122610379350227) (lf 8486511200076538052698) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440295481) (lf 84671925010446) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7046897705) (lf 1026933973664432206) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 927837186387722286) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 124809334865934) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 107762072190996) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548871) (lf 3162391) (lf 14765162516) (lf 548871)) (node (lf 11879653541) (lf 1117005966212005966) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1144027566727348270) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 1022401787740766228) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033271307) (lf 3359055) (lf 114359544709146) (lf 5033271307)) (node (lf 62125695672361) (lf 139653412601863) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858267791) (lf 8265105217603160948794) (lf 114912858267791) (lf 114912858267791)) (node (lf 909387) (lf 1044959919126413348) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 3424627) (lf 104464745218086) (lf 10403111059)) (node (lf 12819161239) (lf 113263388508236) (lf 12819161239) (lf 12819161239)) (node (lf 102762974708232082422267924) (lf 8265123242996786741326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488242360368) (lf 122060287205464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812127759) (lf 102258474057733) (lf 999917877686108228) (lf 1812127759)) (node (lf 12819243169) (lf 17047683192) (lf 12819243169) (lf 12819243169)) (node (lf 122610245066907) (lf 8855464095949909688410) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466033208) (lf 7969714093854136991758) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3227943) (lf 990879889018322966) (lf 1597579)) (node (lf 26941055131685) (lf 138546787287047) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698520779) (lf 9150566940944269787182) (lf 14698520779) (lf 14698520779)) (node (lf 57731273252903) (lf 1022405086409916438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787531) (lf 3424599) (lf 990893083829141536) (lf 112709673787531)) (node (lf 3959840787) (lf 13825065004) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 1144050657277182010) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859755) (lf 1022431476434206768) (lf 1859755) (lf 1859755))) (node (node (lf 98966248267908) (lf 3506557) (lf 14765391920) (lf 98966248267908)) (node (lf 2039993) (lf 126457662455886) (lf 2039993) (lf 2039993)) (node (lf 122609976631447) (lf 1144046260572782670) (lf 122609976631447) (lf 122609976631447)) (node (lf 958547) (lf 990869992742436876) (lf 958547) (lf 958547))) (node (node (lf 2885984291) (lf 981880382318559237) (lf 122060556337232) (lf 2885984291)) (node (lf 13624729795) (lf 113255335444524) (lf 13624729795) (lf 13624729795)) (node (lf 138553499295948) (lf 9298276029010826690656) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089211) (lf 8560136005003482988558) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3391797) (lf 8560145016600784257046) (lf 581639)) (node (lf 26941189349415) (lf 139652338728965) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1144016572013559860) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243913) (lf 1022420479841370138) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 927837190347636870) (lf 3375457) (lf 7674737335355692335136) (lf 927837190347636870)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 139651667624012) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177957) (lf 1044959920468590648) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959257) (lf 13691314252) (lf 990899682778054716) (lf 5972959257)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 1035953265466703956) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859795) (lf 990895281510252556) (lf 1859795) (lf 1859795))) (node (node (lf 8412526037914533249156) (lf 918836583665713157) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1008926169741606956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 1022395190134030348) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 999917874062229518) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1646727) (lf 3547567) (lf 999887088541499418) (lf 1646727)) (node (lf 131403519221903) (lf 1035953267681312868) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 7896125300132025040954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915945) (lf 1022431475360464928) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715085) (lf 3506535) (lf 7010609514903689986084) (lf 10805715085)) (node (lf 134702859460757) (lf 131953475846196) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 1144050658485141580) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 1022435875957178438) (lf 16175194319) (lf 16175194319))) (node (node (lf 50031738707987) (lf 16107044871) (lf 999913479236878398) (lf 50031738707987)) (node (lf 4228341807) (lf 136354475212896) (lf 4228341807) (lf 4228341807)) (node (lf 1008925627905540248) (lf 8486511197877514797142) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114405) (lf 7231799294908138962958) (lf 16712114405) (lf 16712114405))) (node (node (lf 8486285992611741450374) (lf 1080976069681348684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 1135043453861691436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709622460577) (lf 1022399588314824718) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 990882087907393556) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 7010456384819777716246) (lf 548899)) (node (lf 15637815465) (lf 139651801792519) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 1080959575597416494) (lf 14564335817) (lf 14564335817)) (node (lf 130307766132901) (lf 1022418280415428628) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3490127) (lf 122060555894810) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 1135039055815114759) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439695047) (lf 8265123232001670463546) (lf 122609439695047) (lf 122609439695047)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 14161240211) (lf 3375481) (lf 101166881374256) (lf 14161240211)) (node (lf 104465954029718) (lf 123158993305676) (lf 104465954029718) (lf 104465954029718)) (node (lf 48934106587207) (lf 9150566958536455831630) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856721) (lf 15235530972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288063580436119566) (lf 125351036813317) (lf 127556503011396) (lf 1288063580436119566)) (node (lf 12416589985) (lf 1026916379263352876) (lf 12416589985) (lf 12416589985)) (node (lf 9224371956933029609626) (lf 1144040763819868250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 8560027918612425900046) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 6789149499130388987926) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1026938369496236037) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 9150593962542034059310) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563297027211302) (lf 1022420479572934678) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112159850864772) (lf 3211609) (lf 990895282852429856) (lf 112159850864772)) (node (lf 12148170915) (lf 15033172012) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 8412643151291691417676) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023323630321834) (lf 11811971120) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14429659287) (lf 360453) (lf 103366441533496) (lf 14429659287)) (node (lf 16711622825) (lf 17047339086) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962176150) (lf 1080981565829988436) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 87650737709102135901454371) (lf 1080959577006932014) (lf 122060556402776) (lf 87650737709102135901454371)) (node (lf 55531042021443) (lf 117653516222508) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025162959) (lf 9298240002412830916708) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436586065756268) (lf 7969849201842958352398) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1630343) (lf 3178809) (lf 990906277297782806) (lf 1630343)) (node (lf 34637904994319) (lf 1035947769988956250) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 139650057011252) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 124809469181978) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3490145) (lf 114359947362336) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 136351119769646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595473) (lf 8486484170782192386124) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 1022435875286089788) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416393367) (lf 1106004) (lf 999913479102660668) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 138552827412566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 1117019159478976596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 999907978323214348) (lf 2007157) (lf 2007157))) (node (node (lf 56628003282983) (lf 1080966174076698682) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 139652607197228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 193520556703776) (lf 1022405085738827788) (lf 193520556703776) (lf 193520556703776)) (node (lf 140204511707326) (lf 14899331086) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1646725) (lf 3260741) (lf 96767358402586) (lf 1646725)) (node (lf 105015105872015) (lf 1080989263955099748) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 1144026468021010490) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 1044959918857977888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14027071633) (lf 3441003) (lf 990899681167441956) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 112162668904506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586579) (lf 1008919572671791182) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 15235334214) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 16643981319) (lf 8560262132181328658494) (lf 102264984453258)) (node (lf 1564847) (lf 131956697071716) (lf 1564847) (lf 1564847)) (node (lf 1117015867454455960) (lf 8855473100950141190230) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16443547829) (lf 82472901722126) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825541159) (lf 139651667558407) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1144013273075974190) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714698912) (lf 1022413881966198798) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195149) (lf 7010591491709087449108) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 999883789738131478) (lf 1335429)) (node (lf 3959791659) (lf 125353251864660) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 8043744282121173909550) (lf 5302231115) (lf 5302231115)) (node (lf 134706081079461) (lf 936830092997951508) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11476885643) (lf 3342673) (lf 90170691190816) (lf 11476885643)) (node (lf 16174686383) (lf 139654620708869) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 8486511182484352008250) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056429) (lf 1022431475763118118) (lf 2056429) (lf 2056429))) (node (node (lf 10182836929063844724740) (lf 3473785) (lf 990899681972748336) (lf 10182836929063844724740)) (node (lf 1405154423310975000) (lf 136353133035596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103367511405016791359471638) (lf 8855446074954330406990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 1859806) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509830169) (lf 136347495268357) (lf 990910678565584966) (lf 6509830169)) (node (lf 104466222547104) (lf 98961684070444) (lf 104466222547104) (lf 104466222547104)) (node (lf 139103322218715) (lf 9298276025712291807322) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905574121656) (lf 91268994875406) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 565253) (lf 3440943) (lf 96767089967126) (lf 565253)) (node (lf 59926672416781) (lf 1035945571099918422) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9150620984139798331438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071984270166999238) (lf 124809334931478) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 96216999387275) (lf 3342681) (lf 990896382364074016) (lf 96216999387275)) (node (lf 1466515) (lf 2080812) (lf 1466515) (lf 1466515)) (node (lf 101553310987325458780586000) (lf 9298086866831360507980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194637) (lf 1022420481854636088) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 11678048302) (lf 107764488110136) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 15301640276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 1080983764853276756) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 84671790792716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476983971) (lf 918833285130780677) (lf 15571058792) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 126450682986540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612375) (lf 1144052859119042660) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675347516) (lf 104463134605326) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598033) (lf 3309881) (lf 122060555862038) (lf 598033)) (node (lf 91277957943850287122169870) (lf 1135026961187028997) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 8855446060660679245876) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 1022407286104293408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3424613) (lf 14765260832) (lf 5435957261)) (node (lf 103915996995749) (lf 112162266251316) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353737) (lf 9150593979034708475980) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211047) (lf 12617474108) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 15033475168) (lf 118759872987196) (lf 14563877013)) (node (lf 68723570860085) (lf 126458467762266) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622509769) (lf 139654083772500) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131061) (lf 14899314700) (lf 8121131061) (lf 8121131061))) (node (node (lf 10847144907794660253702) (lf 112155823800325) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118211393167559) (lf 1080989262411497516) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212113) (lf 1022421578413490188) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227907) (lf 82473304375316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384601) (lf 3227975) (lf 7969849208440028119066) (lf 1384601)) (node (lf 8781442908838841073806) (lf 139653278367749) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364581849158054887438) (lf 1144027567532654650) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052579048063176) (lf 1022413883442593828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 3375473) (lf 1044956070835716132) (lf 1543675923)) (node (lf 12819308723) (lf 119859250413626) (lf 12819308723) (lf 12819308723)) (node (lf 14698569923) (lf 1135020364117213262) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762097385646) (lf 1044959922079203408) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 981886983751221386) (lf 16912539772) (lf 1044957172092174398) (lf 981886983751221386)) (node (lf 17114325179) (lf 131956831289446) (lf 17114325179) (lf 17114325179)) (node (lf 1558312547386998810) (lf 1144046261109653590) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 7986798679) (lf 7969687072256372719630) (lf 7986798679) (lf 7986798679))) (node (node (lf 7046766629) (lf 981897974504865797) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 8265060175009817395246) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 103364025614356) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 7010483406417541988374) (lf 1335431)) (node (lf 11745452171) (lf 131948912214023) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1144031964773924910) (lf 6107521091) (lf 6107521091)) (node (lf 8707908163813707907236) (lf 1044959918052671508) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3473749) (lf 91270202834976) (lf 9887652990688889487364)) (node (lf 1080961229026295952) (lf 11677319212) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8781650092566125297806) (lf 1144040761672384570) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056431) (lf 16845684774) (lf 2056431) (lf 2056431))) (node (node (lf 810731505810817156) (lf 3391869) (lf 990910677089189936) (lf 810731505810817156)) (node (lf 1515701) (lf 117661569302606) (lf 1515701) (lf 1515701)) (node (lf 119311441748119) (lf 9150621001731984375886) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 5903597691702104670220) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15100813457) (lf 837765197128482862) (lf 14899789894) (lf 15100813457)) (node (lf 4765294659) (lf 1116994970222805036) (lf 4765294659) (lf 4765294659)) (node (lf 123160135155916) (lf 8855473106447699329120) (lf 123160135155916) (lf 123160135155916)) (node (lf 1024123) (lf 999900281875922958) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3309873) (lf 103364159832086) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 1080981567373705302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 1144046258425298990) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454243941) (lf 1022405086678351898) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 783705509597364358) (lf 3473755) (lf 7305793446681575456800) (lf 783705509597364358)) (node (lf 31339638579237) (lf 113261375242286) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858317001) (lf 1035940071327039564) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315693613) (lf 1022431476971077688) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 12482723845) (lf 14765457464) (lf 2214797333)) (node (lf 105016045559963) (lf 16912449620) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603545) (lf 1080987063388209236) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007219) (lf 87970325725196) (lf 2007219) (lf 2007219))) (node (node (lf 55528894341157) (lf 1116991671687872519) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 1026938369496236076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144037465621479638) (lf 1144052859253260390) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104127525053) (lf 999907978457432078) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1106053) (lf 3473723) (lf 7010483408616565243930) (lf 1106053)) (node (lf 105015240155303) (lf 139652607197191) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1144050656874528820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803303) (lf 1022420480244023328) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956877) (lf 3359079) (lf 990888686051000356) (lf 9731956877)) (node (lf 134702859493557) (lf 119858847760436) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855378520966094717072) (lf 9298194953222417596492) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449927727) (lf 124809469476926) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 15435874309) (lf 7674737351848366751806) (lf 1269787)) (node (lf 16980091067) (lf 17047437402) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043033) (lf 8486484176279750525014) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 81373390077966) (lf 7852564565) (lf 7852564565))) (node (node (lf 11745419427) (lf 981896877879017548) (lf 11745419427) (lf 11745419427)) (node (lf 127008023109831) (lf 1080990361923141676) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025113761) (lf 124809469067276) (lf 123710025113761) (lf 123710025113761)) (node (lf 3383707) (lf 999887088138846228) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3391821) (lf 104463939911706) (lf 1138699)) (node (lf 1450033) (lf 1135033558256893957) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 1116994970223018042) (lf 122609573945547) (lf 122609573945547)) (node (lf 9150666052579047833768) (lf 1022424878559035428) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 3482023) (lf 96768163708966) (lf 10134659219)) (node (lf 12416508055) (lf 131953878499386) (lf 12416508055) (lf 12416508055)) (node (lf 48933972254741) (lf 8486466157483194499150) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 120960775381080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228128795) (lf 2080903) (lf 108864805060676) (lf 4228128795)) (node (lf 12819341489) (lf 136355548954736) (lf 12819341489) (lf 12819341489)) (node (lf 122610379350219) (lf 8855446081551400173658) (lf 122610379350219) (lf 122610379350219)) (node (lf 66528440164409) (lf 6493974567954688507918) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11342766245) (lf 1035941172919189582) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 7896134300734210031662) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 124809469083662) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 990906277163565076) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p35584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2232904d20910b14c6e28e874ca6330a5c1b783270731236646c88ff10954c5e11e931591ae245441652f58ed24bd2989c6a30e394c4641c885ea3fb47f439b52f5807600f415592f4906724ac419530f837e39ea986c1eb1d354b86970805c814b017497080a4a61700fc8c753098dce132c38b5307864e0da4184530589861c5a981c6e50f9d4c063718638917322e449588c70b954bfe37482970e314bf61938796a5f317ec97c52fb85660c2297cc7670cd2186a97bc8ff11b14bd619382f08fcb24343f2805c897712ec960d2c100b94bce46b891512454bc60a7807ca5df097c0f352cda59e4b343cc48079232201a976c219248d4bae2b1807ca59b056496649059242241439b52e9915e1ff648d87fca5cf2e6c972c35717414b8e02e809f25c31fbc3f148b19162243496fc81703354b761f284a2a5b7158c96cc4d900f94b5e025804d06214b563b08907922a241c39b48479242211a969c90d11611fde48c87f6a5a30c9c3cc52498eee144c9248628912322443f7c91b0fdd4b3e0ad92cd81da01f2965c04b009a0c324c2c35906ae2612964c0ef00f94b1e39c83270f2e19cc3cc92c92596156496352cb8ace3c542ea8f18a5931ce419387990ac64b1e78a92c58f5216823f3c05d0fce22ca961c05d097a4b063f2890d112529ee53c8a7b00f94afe072807c82eb057403e417382ea008c0b952bd853a0a6c03e47afa3921d6c34187ae8af70ce4431857aa57713c41d483e0a5730c441848107029e04ca1bcc7a70de60de2431c86310ce230a95bc7a70dd61f3a270c4e11171229e48a88a6a56b1b64254869111da11d2447c8d1111d4ace0ae820d256303c403e52af90ce218a472c8ff11c94ab634b869306e21f3a220c5f511a621f4306823908814aae46485cca55347d448e52a78f4605942bb52a5a4c21aba951c92111914a8648e88879256221a925c5f724954a7e07180c0a53b1a943a38590a537087492f5299879a18a294bc6c90f854a562958310a52704a40c9524585664912936c4c3093947ce211845ea3871eac8e0834f23860ae415d926c8f8b1eac3e287c70e7e47ca948c7e700b947063d586ad0442088c8e04853902e243442948ed91da248444448b5916a215e4628856a51f13b428a528d8c6a19f2945c38906114a26374871c91e323c434852878dca1f32939c42d24e51ed63cf87b4a4d31eac3a582b9057649a42c952858f5616343a583508fb71f6c48f528389521c12940c21d0d5d49fe93386aea4fb24ac45c527b80ea01e40d0527987be46f2467c0b31f651f763ee88cea3a71eac8e9523180ba48c418e45698a7214522b2c56500f215a293bc7ab06ee1f4293ac7ab06ee1f4a939c6e70d5d10ae217842b005d18be2fb862ea4e317f437683df0c750de61bc87cea4df17f430081e691d7067419283948fbf1f7c475869091831f7446048bb924222ea936c43324d149ae04c816b24d310c401751e38f560acc8f15267885210940175265805605c2931c63f0c5549862ff8601005d497e1b4925d8f560acc1a8525b924a220e47f8882a4b3166c36887c6a4af1c0c92ac91f124223e2929c5fb0ed61b3430e525185021c12927c2b306be4912471c91511c5493610a828104a5472e8e58690a4970f34317524991ca23fc45452478d2222fc47f88f0a48b1a8c34f91e2a4871a143478705049211e2920c4e90a2548fe35a923d8f3e1eba91dc8b9125621f291cc8b91256247241cc8ff107148de06380c5004601c40995235864e1e6a919c31b00ba48c642a87e791ea1f9a917c2b70e9a042c185522d87420f8a915c04d0c66098c0f342f5807a07fc0d881c685d70bac39f82f4a45313c42c65227820a040c3a65225855a0d22911c2ab0615488601d8769024d431e28d874ca18306c40e281c30ede0bba85fc1b103890e9e02783a708460f8223fc47f0bb61372247c48f07de0fb4860448fa18e0fd485f4269891e0e9c1f041b784d20d1c0db8224a377123c8dd521f88461aba08fc101023d48760fc8316a437162435752198202055408f5217884e1aba90ac04f080e01f2909d0db0dfe433a908c3832149483e2fe920d8f4e1d32054c0390151482e1c2838f2229207e48d881e8003002c001800100ba0f3c3f08873923221ca902c7a7240948263ef87b7923a1eda903c79f10b221843ef87dd123a23042ba85770e4e1a0c3db52058de60dcc3e7418f86ce02cc0c752038f4a1b343b587c2a4030cbc198807ca3ff104403e51fd920e245442e51fb81fe04928eec7a90b5647728fcc0710acd47de44286910fba23ca8e6c4f10f5247342c9843107c547d6495885889c324ac46344db89b601d427051bfa37e164a8e8c5f50ec21afc8e851f38d360d228f8c5390b9547be2fd861aa3db1ea42138590a3d70cb417751e988161e528f3c16506794796159874ca3c70da41a451e18f4a1f128efc7a909e216d48eec42d0b15476e3d484f10b6a10b42c951d98eba1b0c1ad87b0a3af1eac159834890b7248442d51d585460cda8e9c2b3043a0d228e8c1bf0c19473e0b282190aea1cd419e51cd885a13c42c951cb924223b28e4c7a109d615ca8e3c3a108021d9c1e251c58f42059419c51c38b221d2c1a751c18b2246fe27b84f9005d46f62fe86ef03ca18ea8ddc3a707d119e620b83cd08e919de33b807b0cf1) (ReplayFast.packedGroup 6 0x473620c91c8a37f1d8499850c1808e4d3a052c031014915ee3d1857a88831afc2204f41882e4ad24dac6e1248524ae1b391ce9243085c7a040958092025248dc01b2545246615b89b4922b17dc924491389ae4b6a486d2d725711ebe3cf87ae92171ea48df4909807a430230dc5fb0c35240e3bb929891ff013c8e648fd8f46479a33cc6dd0cf123d63d191d491e7013497748f185664c1a477c6db2499237e025923688ff103c23f48d5870a4842316c5f70c590ce63d183388c0f17d430341178066045a314c5f70c51070601a81c0877300dc1dc43b7806e0eda1ddc0370775028e01880a2813f00c404f40a180620282095c0430255046e019811a816b010405a41d3808a074a0eac04503a9074602281d0823b00cc08e41d7808a075a08cc03302310f4602383d087a7011c1e943cf808e0f3a1eac04707a918ae2fb862a90ff248443f489b9242226a468c92111a9206e495881a835f24ac0d748a39256237a44ac92b1145202e495880a90df23d443747f391ea1fca43bc8f511291f5e48687d690db24344364827921a209a3ffc90d0ffd219e48688769063219c418481190ce2042455c8d11155228646888a0910b2344442480f91a2203a474c8ff11e1235e47f88fc918b24544894849922a212244ec915113921c648a88d690cb219443848b790ca22da44bc865112d21ee432887a85532314154486b918a23a241fc8c5107d20a646288289043231441047e992361fa2421c91b10d51f5648c87d490472464411473792161cda420c9090e6d206e48187368d2323cc34847eb91de1a42154c84305511fa642082a8835f206c0d7405d8fd601723f1c7e900b91f863f1805c8fb31f8402e40118fb200423ebc7d70021498e36b85f724c50cde3d18336867b1e8c19e433b8f460cea2bbc7a10aed15ce3d085728aeb1e842ba45798f4215e2304c5f50c11182e2fa860a8c1b17d4306533980924ce286ec5ff21b94c0e3d39302a53f012494f53018bfa4c027c1c4c31f0526263658988a64b1b2c99252c78f4a4b1a95dc04f25754a5e3d29296a50f1e9c943522b840248aa9aac0e9015148b6027922ca4b31e9492c52298f5248a2912c7ab244946ee02791ba84d3013c13450bf83fe42fa0dbc097036d486601d9218823f00ec08f5353811602a20f3c04d03cd0f9602783e487d3013c1f443e3809e0f8a1f0c04f07c10f9e02783e68fa31e9c3e847cf8f4e1f3a3e6c7a70f991f4e3d387d2838b00f40e2458f8f52163a2c6c7a90b190d463d583508b271ea42c9458b8f52162a2c8c7a90b2102b601c80ac837318040dc43ab8bfe0eaa092c03b0249048601d81208187012406140c78092031a31dc5fd0c7547ee01d91fa8267012c09940c58092031205fc049017d030602480c0815700e405540af807202ba091c03b0245049e01d81268c3b17ec30e46398bfa18e231bc5fd0c6d070e01e81c2839700f40e541c7807a071a0e4c03d03910f0e01f83c2878300fc1e043c7807e0f1a1e2c03f07890f2601f83c886931eac1a4434b8f560d2a1a6c7ab06990d3e3d5834ea3b31e7c8ec461f8bf6187a310c5fb0c411f263d287c88f8f1e943e347c38f4a1f0a3e0c7a50f814cee024933a99271e7c64952f58f3e4bd297cc6c725f14a763d4929ca4df013493751c7807e471a7a0c3591e8123b647686909e83059490391c4845f08cc1178f40a6a30db40b947d58faa00429a7c3ef0975025605f8093012a1aba9a6c05d022e1ff43f1534b8b5a05ca9a4c58102e54d1e7e8817d21294d161f285ff07521d3299ec74d02224cf29a1c6a7044608843a6934189e613d4017533fa16645442e49156a67b1a9c352809b24c14cee0728481267302540605337843a0dd413c4c938f421e8c649532d8ece19a43ca53298d7e06fc11e52f58f423662975c04f0a654b7620b84a708f1441e7db824d220d186e3b391e90c35273609789cca547009c21792dca41341842f950dd880a102c1d550618ac24baa810c151029e1e627c1c6e70846127a4e6c55f0a6526d696b8029020e079c18843298cea0ca43cb499f9f0640840c390609323419481381871f11262637384c30e392616373867309921c5a02fd2f500bd1ede3cf920880bf017c009806900d61edc14b86e90e3a2614193836f1321261614b86e9043a0dac13c83270732068426580c08f6f4bd496387b72606270c4ba932d130a26224c8c3630725262619383632651247e951891e8f6f25d499687b7130b26144da835b13111ede99689910f6e0dc44e14859828248ca3dbc3650f3e00fc97c87b7135627348ea8859125624748ec47b786ca1e7c86e899f0546085c19b885912561eda99ac27f0e4143760df801300d2017c05f8327002e00f403690dd21d2079c1bf931ea1bb00f47c8932906fe437412690e0932324ec1b2932d0eba1e7c01f92f9130226244c891d50d764822999c73d0a3e1e62996c05f00da005c037801900d64cb2998c5f511a6211430482cd0c7a0c4c3cb47b78eb21aec3cf87b6a65f1d6435d87b18f3e1ec2996c32705660da4983830b24de079c32f86e30e2e1e7431b85250ace132c1f0532b909620be47f882ea65300ec01e9327a1d23fdc164912ea64b00e401f84d108d14c8e20d91c88f671e7c3d951d584324752990c6e709961c7298fc65f263b1b8c38c488d91fe)) (q (ReplayFast.packedGroup 6 0x18eaa4ac6ed0d5d524e04881709f03037c0574c5383ca24325e5c1871f0106b611a81ad292a16b42ec85b10b6634346c989932926314c4708bcb0fb64762a4ac5a10b0251d2a49cd6105660ddca3a9477256e243436a8d89039a1ddc925549186be5232a47c7510f65523615983690695522e3ad93aea8eb0acc1bb947528ed0d361a686a30f9d522615983770695521e29c85cca8bf1af4a2f5485883210faa41d29111661542a40c7650f2951fe0f28310a8fb041c099547b9232079c0128170a8f30854a1e524f8642493aa3bc3770f9d51d63518350a8e708648e254718546085c5d5546f86be51b634d91e2a8d71bb41ef8636a8d3104c3405467837e1d84304542b8d7648f29d4c35711e9493e15593a893270da418f835d072906b60d68b8292cf0c9c1ca48118eb61eca11ac36d06be50aca1687c2835b0dc43e786f10daa1a4c95b9205035a264c4b388bf118620449578aff249e08d2a32c3270eca1e62927c28f12ce230c957924ea8b71dcc483524f959a23f41518ae6951f03b40d0428f8eda0d843e14235911a20e43d08a8f151630f46dc8d2506ce08642fb841b01660a3c8e288e9046a095a626c2b503cd23f61b3821911f92f7e1b3821911864abc47e4bc185560c84176428f86ce0a3a5dcc76f0e990a3e10c816508361b840599431031e11f4a1e819304b2036c1f781ed051e04e441f4bab82ca0cea0d6c3710f9e1bc495b94650b6206b24b3d45b02ca31f49918c74835b258c4b38b3b16ee2ca40d68b4a9327264c1bb82b306f24adc3e786a30daa1bc41a8815f28b622fc446924f0ae230f46dc8d250b42106c05985b108fa0f346ba4995837e0b324c9c377256e1f3c35186f128ca16c4159835102be516c460892706920d4ca038c4d0f621b0c5dc8993132a2eac5ef81ad178151963d685710b41518e35d86c317ad51862758574a8bf0ed4306545d88361b8423e545b8aea15dc275841b19e551661a0874ca8af1564a2254558982108ca04c6ed2811514e3b791ee9137226c4525451811200baa27c6c3247931363ae875b189950fe1b5943ea89b14f428a544b8a7a1402a24c53d251d511e36093b0a88b1da41968798a4231b8490854438c7a18e2a20c4590d5d50fe10e9406a87b02cc3708256a08305ec0bf9040a8771ffc08b54398ea21d6c6a9543790362472a1ac0b30dc24b722b4c4e90ad150ce3a89382a3d71da48f55431883602cc3708478a85f01cc03b81a0a85b1a4c3e7542b8e7e1f3c3518348a54b05b40b58347254950a603884e4a84f0ab41775425867e05caa11d05303023f1aa10c7fd0fc1507e36783c4a83b1d6c9c192392399506e37a86aea83313a42805417855a1d32a0ac75b0a721ecc48f85cc8583227446289070a0a0b043c35413a58212e2a08c7db2479503e35d87592479503604980c6a81702340545363884e4d8aa04c3df0931501e1ae9224a80b0e941e054038dd61f329dec36b277950063b18906a7ff22fc97b8606a7fb0ed435e875f09d2140444f889925ee2254303851327f718f41e58636a7f318f429b8782a7ef06d40e153f59142249a9f9c3a107c14fc69c184a726d34da449353ef8d7a14e43af84e9279f0ed428084391106227a9e0c7510eea4f0429e91c9079622f49e78636a7db1d4c276853d27954e8e2cd93a2a7d71bac20293e9882618da9f3c63b0c6e081434053e582f641229f1d0cf219611bc7c653e189e20f5c2ab852ca7bf13fc80453dd8eb64e0a9edc3b710ca01729ecc6cd0ed61f029ebc09509394f56481878327a7228c48753d1882646629e7c8c50c7a1e0a30dc66f0c354f3636783bf23dd1cde4608736a74b1b349d253cb876a4d3a9e4c091017d4f1e3b2935b08261e629e2c7db12214f0e243919ea5571d4c320878491cf4eac955453f883613b447088e71176223c455857908fa061c28c41ad879a1b7420d84ed0f421ddc2fb875b239222fc45e888d11ca229c483847d08ea240c3178513016602c41fe81f1035a14fc3f1882903a14f06276853d2392144c45388bc907f20fc3f153bf82aa048a9dec21d06914eee9d88576a77306fc8df53b78122031a9dad0db21a61e04856428d8fc620fc14653b38c824a8e35e92a2a69f4d3c8e651e7a3ce46e29d8d2390f614ebe36187b0a75b0ed48c553ab91761f6c3d753a98ed20bba9d3c12b100e1f629d2c76b23dd4e8e36887c0a743024494f539f812203029cec6990f814e6e3209176a733178c3ce53978982108c24c5395852a0a4403e539386e64e4637987d2a71f05cc0b2908ca71b0a8c19e538b89c217329c4c607270f14049c2c8a111b54e0e360923ca7031b442cc87c08cf3129c33c537f8ea24df6360936726f748e491e5379885a165c2c5537781ca03129bac88d117d4dce36887c2a6e315242e5536f81de06829b6c17d0b9d4dae290856ca6d31f742e5536789da10642b953658c7a0f2c31453638b2a162a9b0c6f10b661f329afcf8d03063dba9aec20703954d6e3b28796a6b3083c33d5357883615ca9a7c5012663227445e53078eaa15243c152ef8fc620fc14752db8c7a181a96bc5a909e2162a95cc20f256b1d9c33d52a3876a181a94cc5410f05493610c833ca493060486c52438de21f3291bc0e30189484610a88e889371a8424d51e7a2821e048d951d587420f928e7c53d0f05) (q (ReplayFast.packedGroup 6 0x2b2c3058355153d2b2e96d876d15720a8c3d1876b15922b043dd9259157a0ed435e8765159e55442fa95410f72165c56284eb0832206c46986070c9655dc566460ba5b61db455c82a30ed62b2456087bb24b22af41da8765159e55442fa873d2a821f1c3648a9f159a085c0df864b269e234c30547bba5b61dac56485f50eca2b3c3b68ab915821cf4aa083530f7a1eecaa8835f2ab62a7c55d86bf042e06fc9a788d31056182411e863d0c96190413f8acd263a2b2a9a7c7a32a8247d440d833b09d613a40af8ac5158616a42c65335918a23ea96dd2db159e55049d18abd2aa24d3c56686c90f821f0c560859706a62b143d084eb08324ffc31e836106be556c55c8a9f157655dc10b956d159247bc1d6956f0d8a220c4178439047a129499a55778c7a55042fa86bd076a19044208acb11061b8cabac439094a1c5aab6c1bb037e187456453ffa7462af49a78acd0d921f042cb8ac508322b0427587a10f864b6c56795512a824ffc564956d0bae15cc45e9573159617dcaad8906aae7196cab8c6e30e2d55b69a78acd250e2b4aab5c55b0be14ffe20c84eb2a821af41da93fea69f4b6c56793a3157a550435b934f2406478456485970c962b0456283b509d610649ff534fa7462af435b92db159e5544aa08353269e1a6436687bf153e2b24325835f1576085c1b08ab9054606fcab5860909ce234c8fa833b02be16445d58ac4aad71e8c2fa82a3037e210497b8608aaa31dccab58acaa69f0d4c9d192db159e1f042cb8ac5269e55443258ac923de18740dd956d153e0eb455e8419158213ac10b9571117e05942bc55718d6e220c41784390dfe08f2ab7c84b113e0b343c08500aad71dd45618ad32acf16c4a015551a5b64e8c55e86b70f82165c56287a1158213ac20c956b15965544ab3556b953e556c56787732a8255ac10b956d86be2aeaab5c5f70dae55a64748840a69f4e8c55e87c10b2e2b1420c8ac109d64d3cab3c8bf0ae5556e1b0835f15720a8c55d534f8c7a4e8c55e87c10b2e2b1420c87a1269e2b2caa8c8d72aa21adc38084a9157e2b4caa9c5b32805554656986d92aa2500a9a7c6b7269d4b6e9d18abd1582554c2cb8ac50f4213ac20c955b0f864b6c1d683b515924be48f78573159a197445f86b715964d3e2fb86d711d20d7ca9e8abaa5b74e8c55e92db0d8a2a7a96dd5530b2e2b1456093a3157a559c566841909d655042b9934f117e14dc97b9541265a1e5496d8ac8aacf4e8c55e95530b2e2b1420c8ac109d615cc45f8883087212a455f936115a5558e20c84eb2ac54ffe9ff8572aacb4bdc45f555b95824e8c55e86cd15920ed454f95530d62165c562841909d65504aad8ab9037e1834ab1c8d324fa15caab0c38f0f31557e30384392abb221446d555b8d9a2b241da8597158a13acaa094450a6e4d3a8f4c3c9081a47a2aa9d3a30f82478435886cd06c22b0455e8ac9076a2a7caa08ab9037e183446d88a12aa614dc2ac9419158555662d687ccaaaf082c0e555538f2a554caaac40d0791554e3ca87990422072c87755518b662afaaa7d3571182249c3da554d8de2552e1b887ceaa93232c2e55547879a2452aa1c7a729c55506aa08ac90ebe2b02aa0d5432a822ae2aa1d54315a21b34aa1828f15a1551610b8336aa871d6c56055418ec62b02a9fc6d1051d54f610b8a9ea3e713048f9553b8b5214b2468c8d111f154e63258606aa6f234448855358252488aa99c321244554c63ae83570f6154be3ad923caa5b54ac0a881330a3e0c0ca94405f8cea017c03e552b8212042ca94c78d0e99549e16481c0a92b0f941f083a72929549608581090e99548e04480df015154863778274aa3f0544292813288d31a4c350846288c311a434c8460aa3b0ae4110834eaa37045ca8cc31710ae200aa8bc3ed073e0464a7e83b6aa2b054c09041d38c4e074a90fc3c507821b3c90f55139046074412280beaa2315bc03b863b0cfd543e01880d70fb1543634d86ad08c922c6014802502dd1c2620884e50e1e1c24357405980b6016402a88b10a9d53d63c994f52a171b1c33e48098bc21c72250c87b1011126e24d84a0aa131bac3e955078b9246caa82c3b710ca1fd2a81c0f109c9540622a84e4a9ff101c1f34bc38d261a842324bbb977615242a08bae97772eec29c8bc2a9fb219440254fb8dfe46e2a7cc07b00e6138aa7bc63f077153d63c9867ea4af1ad492b54f387e61f92a78c2ab061153be37781e50c7153b622384570d5d53ae0fa8035008604ec94854e991ca2102a73c10d0e99539607b8118a9c70aac3a654e1836a071aa6fc20b0052489c17494dd8c26071aa6dc50d0acd53660808120a9af0be43a654d5860a1d32a69c6150789534607c8118a99f120c29583e0a99b022c05554cb812e05c2a64c8211005531e1d091d50cba0f12a62c2b7005d530e04080b4a983022406f80c0a97f1d2418654bd840e071a92bd257247952ee1fd85c901b612eaa5cc615079152de278852ea96b1dd42a08512a3fb47f447a54b39036243aa58d2f30c0d52be1fd8ef6a95b06940ea4e999dce3a643138f08a9571d543ab8c4ea3ab10048ea54a9878a118aa53c1a50381529670f82cb1d0d528e35d86c3177d47963d591e4a943055c093549f82b6159c03a81a0a93b0f2c23d41ad835a2e0aa4dc0e101895266376949783c6) (ReplayFast.packedGroup 6 0x1e431a867eac9707bc18b56498bb2068217ac61305e9591e0a885230265591602296438fc6215c18b41d590520752b20c02d038d58fe08c92e90a9d58f6293810b026558ee2489338ac7307d418b563787ce0fa403a8027018558d60ab8120ac6712541f051f980ea47e2b18c1e7004a02fab17c495273d58b63658466ac57024c12e80c2ac53100424a93f2a3ff03c48ff562784c2079c01280c2ac4b00dc1fb9290ac47144471d56218122498275bce4d0b92392a707c5c91d81382e7058e791d6e0b2c707561f819a37dab0ec3211dd5586e27f9500ac3338240a18e689a8f19146a35603858e050408b530dac064c347435617828e04fc70d5615a522200408c561381be022405f4319a5221e0418c54bd8bf61804a5e561182ae15bab07c0dd019e37dab06c40b07895826b0482eeac171d24b04c30b2c0f052c07f81209c17581c70882c51c15581e16382c91cf50c6642a8318ac0b1154055560383ee07c473a4e7f806e00d473f55ffabfe1f82b00c0d301b6376aaffc7fd023957f622d83c685c30b8477555fb9dee172478455f98112030a745ce8b1d5a07b474d4e8b83f607c474555db880a576a782cef50b923c12afbce1b0b923862afac8e910be0ceaaf9cf1b2ba717ec2fe95d29a9f17943e04d499a9218fc6a755e982020492ae9d5d32bd257c6322864b16d9047e08f806325193bae2fd86011dd539168fa88449c83391472082c91c0d57be06c92ee9c63011c0218e30abdb1d1c2fe85ff0a6214bc24183e29e173c6c78587811d9157ae209867cabd317ec2fe95e796ee19045b755e58bf6180410581c6a7131af41da9388abc73b8c27f8f0a9cc7398c27f8e68abc3122ca6055df89da15d2aeec5fb0bfe0f12aedc5fd0bfe14841f255d9927624f403e55d79e163bec2e48e70abab113420483c2a5971d24965528d80764a32ae9c5fb0bfa57465b88b7f0c7e2de2ae7c155024d54062fd85fd16762ce431f8b369cbb397456d53458bf617f403380650cf520fe0759500851720fc1454eeb8412071a72ece5d1cae0b247044e399dd63c142888e38a51b0404045926094e717ec2fe8a2380f201dc33d49bf81e2138a3e4c76b0f9122d62038a7285d3010c1748f6e8fcf1f9c2a7431b863622d42a845298d261a6c13c430585923d7a174c0451f2e011c7e0830505fe3e8c29487690ede26e47e489bf080e10047e882e91f7526fe3b78769008a3e5c0238fc1137a3eec5398fd105d31e044df8a231f2213fc1748f5e937305442928619880a15aa294c0451f2e0bfc7d18305008e3f048fd8f5f0c323f240a88525080a15ac8e387670f1a3eec17a85291fa118668fd8f5f008a3e5c17f8fa3060a011c7e089b909fe3eec2008618937301147cb89b905923e4417a86130ece3f443c08a228c3347ec7af8305008e3f048e383a1137a184430c8fd094e7081494649bf8f02181453949bd87420f12437c86f1165186618280451f2e0bfc7d18781144626fc27f82c91f763e4430c83c48a533e44164860513790c160228f97008e3f04702852902a21494202856b00960c1417f87970c6a4d1254dc42d093d14a60228f97008e3f047028e03153614a4a6a55cd902a572e3fe811695373f240228f97008e3f04ae586352b923f4418382ff256e3e8c3c08a9aab9701147cb80471f82381470195cb060e0bfc9178132ab9701e41f283a929a9572631a8794ab8f06c40e154b589da52d2ae2c2b30615570e15c822106915706310820b23dd54e63a99538ab7f03a40788462ab7b1b2c26a80e708c956ee07093c8ab731c4c38686aeab6f109c2ca858ea4d31d2c93455b58d5a0884111890aab670da41cc55b18e3e0e3c3ce55afa40201f433a879cab5b109c2c555ab8412072aad4c6e30cbe1c5aa23d3692a5d239e2a488e6a6cf511c9b355a789da5672390d2bd0e3f1c84349871eab4b1b2c2688716920717dc481557d95a655f456695a38dca51daad0c14d0265161e3a5857d0b0e47041a8559fa4724762aced23d24724d5aacdc6f128ed13862709370ab331dd42a09591a47a56069e28782aafb566456886b52afa2b0cac08ac515a656442769541247a247493e857502be5222ac9d2390ae55646569959915a25604562957d158613b41ae8ab9153e476448e927d0aea057ca3a557dab022b1456995412afa16c42dd8ac7157e564c9b6c4af08361b6435a923d124a2474493888d24fa1f7423c936d0aed562e2db87d2ab035604ac595912af9566611a8ad2ab2f1d949c05591958e2b4c2dc8abf095e2b0cac891f11581565699a8700ab232b4cac89593846a2b42ac8c8c90fb6550491f558f86da4adaac6c3cb094a12629eac6d90bee19149ea558b95a60ddc56995898b5a1f42ac3c6f10fa55616451891cab07249446b8700a4eb1bc493a558195a616dcabe557f89b646aaabed27715a549a62c9843324d155ee278852caaf30f7c29652df8fca4b7aabbc64b0f0555be1af91e2aadb078c01753dfa31a4f7c8d9555b86e24adaaa8c165212154de2d49228a8db079c18453ff885a12629a7c5a926c520f63058ad0813f0354145809f0fde20f296dd5370f051eee3c193d30c51182e3dd860b15762b2c96d876b15922b043dd9259157a0ed435e876d157255042cb8ac5269e558c306534f837e2a7a565d46d0f8d182e96d876d1572)))) (q (q (ReplayFast.packedGroup 6 0x5e6e075935291ef228c47b579984ea09cc37a939ea7af1a8c35386ad27ad5e5e0a88132aa430794a904dad8c8a36b2bcac09901161192bc9c4eb0af15e46b4891ef080e5702942d2850d5a163abc7c74b06821642bc6d5c70c415e2e13a929f04f95e2601380c0af0f0ae4bae8350ab83570433f91eeaf0b15ac0a8815d061d1876bbe807b081a070c30e57838dba0f3429f862eaf031e842758904ada31d54b68577fab6a49a41a8577d8c4257040e1511785664a6c278816d09ee24340ef802e9fd7447c7f584ff222d3e0e36586e708463e0c24c9523137a118a056c08b01595dee3ef88f6aef308442038680aeef0794baf8311061200acbbac14f0265489610e9224aee74edc0638093069d5dc62d89392a54b109c36592a4aedf086c0ef81b8aedb09fc38f576b8d761d643045769886600babb3c1e303715d9627b84310b155d8e37385ab093d57d63d195f4aec308549945747a8ee1a8cba3575fa37a53bc20383e0a69f13c49a7575d804a00a40b853bb88324eeabadd42d0f8d5d6639a8578aeaf0d6c10a828123b24ca49d4c83112514b6626b92d8a55354c495493a8aa8b0a8c1aa95449a8f192c6a3431b82920c6aa88c4132a21017e339805ea54b1eac95252e982864ba216ac15505a9546e0a0951aa7ab1ddc9ea54bb828e52ea9a1c7ab26853d0635b8f4092571e8c495575580e25362437c3f110dd50663ad9418ad4749bcb5153cb8ebe4f2a484c1ff1211219e1078866a593012c964564f8282593a5dcc5fb1771597e068965eac4f038cb135527827e04620e9c1f103a553d60fa9526a98f104ca7a53e1881a531a955c773255517e62d593e0835f17e40d75753881615aaba8c48b26ed537610594dc838f08240e35675829659d2b31c5db2cc5529e0f594a6aa731acca9c54f1864253c2481c6dd120555ce3639572a99f100ca6754c38196530aba7c2070389518e35a9462a6f316ac9bc48f3840223ca55dd57d15755cb606f972cae9b054ca6c562b81c658aa174c04105d126f620089bcabf3037cafc574b881657729f9c40127e548b6200922ca17f00f485f574983023e7aba3c37723ad5c261589708ae8b21844608578ac7f050cb1f5743839a0c223d9d2af12521eca9e6c66b27995d06b488636ae7f218c19d573d8cd25cee3b392fcae73115438e5737882615ba94ad1bd03ca4a520bac20d02e95cd610381c290df04f41cf8511077621bc2a8573387f603743ec573181d602bab97c40309060f9ab96c08929821bd405f572ba73e5ca637a93c8ae4f010c09e87e4a8a7070ca2981c4ae4b1d9c30e48678e220a7a3f6c46f01a21fc43f688670fee0f3c00580b4aadb0134ab6572381ca122c9cf57218d32127ab8fc6f5093952e620694b8ae3b05243f2571bad420482003c03710da1f9400383b6ae3303a49a9571781c64f22b8ac6a30d5a128ab89c7ef2d7d5c46075845529995c3e1d183c0a3ff083c8ff570d8132025c357570b81e2083c38a829eae130abc01757078dce108cb82c6cb0d5d5c0e485970182d600bab7fc6c1083210e2964c14d2591505e3d59416adfb0974b7dc0e301295be620b8438adef1cb428056f58eca4e8ab79c73d0f315bc629993330a5909ee20183e284e709ec351827284af1b6c12b4c038de21bcc3758c02addf1974a7747c98d9a1f228f5c2ad06ba47aab76c65f0f395bae1b887d0add30dc498156e786b22be2b72d41f08c95b8e49292f70c195b8615996df86d25b32b6ec0e1273d5b6e27885b70b155b6618f9222adaf1cfc18556d581ce4d4ab69c0b31f855b463bb853d27a95b3e39e92d0ad9b0c9c18556cb8dc618dab64c3cd0c7e2452b63c3cd0c822452a72c13729c95b16b1e874c916714ac0994553a52222cc2a943a789364754b4883a70dda127ab61c3c12d220e8c24c56c187c259a41f254e7821e539ab5fc08101960282b5ec1a503a15aee01b83f525215ae6202807cad6f011c96f56b58806121c1f056b3892a5302974c11925d215421eac3d52d6321ec02e56af8b02167ab56c5d90b024d241b685beac0b03acb0256ab880a056c29085dd0acd5aa63f880a1086a0f02970c08301ae4b84b46470f8e1e1a02b1cc2c92c715a9e2f196a582b615ba250c12b09420f4ab51c2b70e995736ae6819aad43008c054569f8b021682b4ec40d07895a6e20383e4ad33116c055569782ba1e4cb4ac4130ad55a4e07380aaab97572c43a4bb985562ee2b48c3a108020f02b47c40b0acd5a3606b843701415a2e04180a0ad1316ecac3568787de0f3ab42c21100f95a0e06283730b855a0621b9516acff19a43638718acfb5494099567b86061d32b3cc40507c159de40a819aaceb03fc09942f785ee1d32b39c1012c6953ce02394f2ace3005400e807c8037004c00d807c85a70b4c090566fa44e0482b36c07100ea15ba910d5252c8d0b4e9109226838f0b4c0e342e3842219f216ac12305aa0b8c3a6566b899a4182b34c6ed0c71599e16e9218811f023404786aeaccb148cb2e5663881e05442918566a9a71034a6955c783fe571ab0ac0332c295986019814307f65852b2fc081086e028ab2ec15128f91206240848d0d5d596e1f6839f079e0edcb2cc84310e9595e2dd9242acab0e941e356538d8e4c2212ec25d04ce1abab28c0eb088e023c055564f81f20b2408b564d80ee) (ReplayFast.packedGroup 6 0x2ee46ad8c8709d21dd4981937b0a2a248a6add6e91ab5359e3258d9a9ab71de42b282ab31122d945918b45063e5b64b68853d06122d8c0f28ac718a3237c6be4bb9855662243d384f10b6e6274ac58bb92a124c0c18f96d90d261a8418481312db662342d397c502de009404581e700f653e4a544c2196d22be43aa930326f6248c6ad8c210dd64fec5a24c2199264c0c6108d5b0eaa4dec48e927d313e31426add6890eaa4dec48e927d315e2d4a610c75526064dec155831f2db230841848129039a248c48e927d1ace1bac9fd8d5b30ce51826b3c923114e24944728d6731414dee91e86b516c9308698187552d12308464c86b526f66192610d68905560c7c18481cd2db24c0c3aa8c21039a1e9c9c981e50a4e2ee4c519882a7f71dd429e84e9114e231428993fb239d54c69bb8d7d86ce02cc7d74c8f86b2522a3d9c3570f6531463aa8c8f1afe356c6be8c510d6a13a43ba85f7054650dca98529382ca481ca394d07a4725182610d2930d6a308491e891d24fa62ba610cc8f1a0e308410c83670dc202cc12c9411106934560e69323301e3452949cd7f1932345c61693ab2db205941b380b3101a4a4ac5bc0f92a35619e0b28c86a89347d45d54d67a892603cc338d66a893367c6b48773289162d635a8755247a248c48e88c524fa60246be93231a29589e1009626b1670d9c95458b181c20302c57d89f30c962b65e398a118a256148ec58ab81da62a6100829eb14f518c91e58a5842e0d9c140943cb147249448e88e524fa627cc50cd7f301e35f2a39c36728e5627e0b29460b13b16dc9c954c5856a5312c4dd6db0d4261bac4cd15722ba1e0489758978d426232c4ad7312f561c72c49c6c90f81624644e89232705623e16b874cb11b13c42db8592b11700f401d82f2b11316e4ac3574182be476a40ec6e3103947be32d946a903b196cba091ee854b0a9c15287d5103a0702abac6bd076a106437286c9239a22fc97b88832aea4a8ac43d5550792102438b55758c7a55d2c42d007236213fc8c558398dce130c38d5535898660e4a9a588396d2503c5b047b38f6623d2940c6e9250162068ab914909fe3fdac3fc0810196028ac3ec40b0add61ee0b6816b24c161e6b8697fcaebf4e4c2dc975eb0ef16dc3e858758b72490ac39d37b264561c63b69380b0df16dc3e6586d86861abac35c5bb164561a632d871ab0cf14f43ba928e980330849918c00b0cb323c9918c72b0c702cc7e34515918a229c29e85152f4154d636584c32f81145618995350a2961864319460b0bf3ec48218181216d6176261985b8846118ac2cc4090791615e0b297b0a7174e2c99157bdae1a5ef2c2ac8e5301d614e094851489c312bc2709322afbb5cdc20997dcb0a31bac31b54b38eea52cc8e7584f88160f228fbd1f72df1613646b88ccb097059492358498ed661163668620afd315243aa97e90c96611497b872d122e1e0ac23c03f007a1882c22c755076a4e1cbf4584381c202529e5c4eb27955f4e27497d2a89b13a4a265841af16077c935583f884e1192c1ec13109ea0442a2dc5f728b560ee29e91cf303a14023bdc89d0eb61e7c2fa92a3076a241c3bd8500b073548c24e5837a472503ac1ac6a50e9960ce3678464b06330ac0f28d8eb05f13a4beb582d82ca2d7ac15c6cf08c560a6099830ab04f1d9cbbe582587fa1f92c11c73d0b2160861da96f8b03f1bd424f581d8c7a0eb48f7581b82821412c0cd3931849605e37088e8b02b0134027863aaf6f1b5cbdb5813912212dac08c1b103cd603e36b86450ee618aa259c4b301a61c14343843cb01b03e408b580b806600dc28458098c8a1dcc3c2580782ca5ee2bebc5f72fad60163bb9568b007489c092576f856a5dbac00c8a110995ffe25496f8affb539c0b75385a70a1832bfdc3b50ebe17d420c86b725ee220c47492a30df610e25e0c76917815fe635f8606afef5574a4257f58bee1b74474490992120baabf9c4f10e995fc62d4957aafdf1b743ef57ed805a0ef4bbe51cf8eaa473abf5c5790d1e0ce2bd0c7552f41512e274944aafb71b64bed57e9876a54e20bbc08b02ed5f9e1e28460afcb079418457e383ca0c32bbcd4ef2ef246f2bf0c6f50931473e3ba91ceafbf01e4beec0770d015f6e2548700afb31b6432586b3076a12a4a9c88d191a21c02b9fd73f2f611a2e3458906afaf1ddc4835443839a510abeac1cd06260c223f5c8710fd5491e27586db04321e8c35b97b1248e1cac39997d0afa714f428257d18f4622f44618907255e1a3419e57cf88160f0229fc3cd0a7e240a923c419248d5f362d99586af6b108cbda57cb82ca2d72be4c4eb02ca10642bd57c78b5a56dabe2c027005605baa26c77528995f0e26097c188461192bdfc02b02f15ef6a738178a42f1b2c90b5247a48e5ec2ba4d03d03023e9281cd0a92e9240e2bddc15529b15ee6275841b0af14a0e36c9282af6f191438157b58982127a934d5b524d20d3abd9cdaf0c8236e2bd6c75f076a5eb4bd8c4eb083215e2055c08f01555ebe40d88d2af5b559430657ab81d202babd4c6930d42117a1d1c3a3078d5e9e3af86b30c9613ac1da84190c0e55942bc57a58db61c0a8e9c37523a51876bbe861d078149960139264af47023c9aa57a18eea14f43c3579f82ae048abcec04f07ba00ba101c20303cd4fa62b5861927d1)) (q (ReplayFast.packedGroup 6 0x648e3659922b26b106447458bd8bf662f2940c7ab25015d7ec4e975eafdb1b3cbf6578784425e1a90bc7a9242d5d8e26597628fdb0fbc3f658698d8e61a2c68c7a931a1517e3af945eb0bb1b2cc2e52a38ebe4a8abb3c2b52ecd519e35f9466851f1b2414741c7836a071ac99d21500fa012424d42c18eae0b02b22c0352c8964c631e86410c6e36eac97c13f2c2964b61da928925fe129431e96f92aba4a8ac95c6bd321163062d68597325663043509558b2571a4caac55698dbe55a2c94c6cb0dca134492c871d06fe1f3aa9ec2192a79649e268846508c22f0c212969d2b49649621386d10b326302c91c4d10e391a3645e88c3120e4abc346833ab243130c24c591f8b5a4d8ac8ec35517d5646e31e9902b23302cc7e65917840e0e6ac8ac6e52b4912ce06c84b2b22717f437197a30e3564464be92deb21f1db41b091e08a2f011c0218516b0772274462983ab21b13ac2748d64a93b5274a074833843220cac23c6cd308d642e3259902b2130ed4c84549d8c8252728fbc41723ed642625396f8b20f1accc82c64b2aee4cd4c8155958dae1914aca59038db212bc3805901842e5cfa476c41711d963fe375863930a207341e5825908f6223c41d549da78a4c1a419c6db095e02cc41985cb039a233431d888d293920ce05985cb04b220cc46358fd875a18f49d25595ab2a4c1ac7dc865100a045ac7cc5b1250d63de10c8336a5071adc94143c387420f0ac7ac4af0e0963ce25886b70e0961a63719868b1e310b42d58592b1df1e8c10b86b911d155de3a99576b1db132c2f8839b26421c7c34c9409298f0844a6358eb95620d5457358e98a82172ac6fc4d131bd09de3568276b1cf191448158e58d924c829cec3df0a694c1637386cb2609163e25785ca8b1b16342c7873d2739638e34c86a10e3163863778638b1bf1b2c94458dd8e061c04b998782b1b7134438f4475879611d2a2ac5af28a951e61409478877b1b3c933802f077a117ac1dc75530756366059945cb12f625cc3758d78b4e162abb6c4232ed9635608982eab1a70854140823eb1a317f4bf958cf8dde18dac60d8c10f8163369db8fcd0b023f3ac65c7b7066d35a63718d689ad71d541da8d6aafa71d54be958c98d262f0c233840909c5631e038829ea86f17d4a1b940eb18b0f641d558c382b20682c60c73d0b155a1eb589686b17f100c26e58bb90e65a1a40ec6c90ed62072c32c4f10b2648a421385a6a96716dca845411a82224429d9d4c12e4611926b4c6c71ad1464620884dc9f07086468b4d9d8b6e55ea6b5c64b25b654e264bc755276531ce32286288d171db418f83612c111456345851515f208d45b54b45852e2622345cd6b18e62b841518b4509d61d545b59205256e2b1c5b183670ee61a2a643c153034131ce28a876d055636743019864985b130c7c14b45b17646445a98515168a2dac11a8c8709d214f41b89889256e1f3c6398c2d192d35ae1b88b6a985b1b54b634b459ad662ec61691910c9617d43d1875515c22d1415184e9296535aec5d8c2d2322192c35985150eaa0aac3b6831f06c20bbc17696070376182497b89172db20dc48e78d6ab17b17f433b8f1ab1772d4cc5cd8ad16d562d6291830ab15f1acc1409467262b4c5499458ad86e261dac1dc4e930755a4e0459692b1470a8c168581d918a22743aa850b303a1e0a600c369180146468c88b60b1431dac9c051918a2a1b343b58b53185a1be43bc8b6b06e261d49c09877256e2c8c26d8b0f0aca2d145b1979109520f3429e91909b3b1454155876d063e0d8417782ed2c0e628485f830f06e23672c50c515313f0d849015883837e519cc35c8d905a1619e155876d30cb0c7c1b082ef05da581cc14d0bf06195db637384c32a6a26f422f4e458546085c0df833b1c8a0b426bfc4a52ed9326637193fa985b14546bf8c2d302e369411a8c98985b605c6168da4a5130a5c9444c2d86e230b2c0bd6e916d535fe6c296e91afd5fbe27891e4aed35c340b742bf8c120afc3c253318a0a4cc42b956d1826200bab1bc6c90f8d567e19d959ba3ea234aa54c2ab063e0c22345c1650f4623f4be8885d0d1615e28b0d7d53011367eb7d849c9ad3196c38c4d178dc2105c3ef4c2d8ef24814c3b987526064adc61685651ad2345c6cf83670a7a0f3405991612c6e3ebaa44d3f9117d30c60b291c510c24abc460892918614fe620d9816a6f71f3c3e886f10b7930c63d886832f2530b661893031859366e491889d0a09356e1de83aa9a2b5d94bb4858a984351ac9fc957897a307f4a8d45158a2a2daa5dcc5f72fdd14565b4851517720ddcc44930317a230046104c57a3a6570c0f34c2196462d145578b6515c25b446ad91d898030acc1ae831f2db20c24b03890897a30ddcc3b4bb98a2a0ddc5dc87d12b3616f25e3c077064660a25dcc51506ee30843e8837726065a24159875506f22f4435a923d123a49f46008bb930d61bac36d86b5247a249441c891d24fa4c8c5e38215050202cc92b944304a92ee63aa8bd10d6a48f448e927d316a2ee418993ab0612238468a4bd19afe315c68b8bd12b3e4c8a610c37706ba5b64a0394890262532a5dcd8b506260c240e698ac8a2b0dc45b48af90a2a3084c448bb926061d545708b6516462d141ab86b52da21ec46adcb6312461bac9fd4bb9b0ee308228acc210eaa) (q (ReplayFast.packedGroup 6 0x368cc8f92051b2230ec991841b0dc24bb223dc37b08d64a543b7876908f609140598367183635041b896d90fa24adc2d886771a8e309e46f8fb4983715cc620847b04320dec35d879f0bea306ca449322983708ac94a87690e7a306cc8f8b5a98371da45b3447b86f615cc62086bb04564a543b4874f0e7a11ecc399205185e647c613447b8ed233421bdc37b0ed22cf21bdc46b0ae6310435d92950ed21d3c64d98fb0db24db4257952f124a249c44688d70fba640c2e5863d0c7e14dc1bd80b306ce086423d98ff0796362c6ce8d7086f7335c1bd8c3718360dc4a59437b8e7e0decc4e97771ae1335e61394ef1b153296257952f123e47c264dcc410ae61aec3b4952f124e1f748f884af16fd31063b4876d170921fe3bb853e84574a543b4876d045621fc9028c4098230dccc44487f8eda1da41158dc110fe4a52443c63f230521fe36d876d0ed235642b98ce5076a1acc4438d2909523044444887f2ffd3046059841708f12fe664d91cc910f15cc3b4876d19ca35643a798751b2e106444397cd2d12369c6bc84b127dd221e1b2836d30963292115d2950ed208ac66188871a7261d43b48cc319ea105c3b48d5309521b642b99205182202cc23c994d1111221e3b48d53252a10644438cf50db212a45fc8cd1a40a30425fcc5730d761e7c2fa87690e9e1cfca1888891176216c3ed91cb0aee24ac3d8821302be31fc1a9834e910f1da494a874f2cae4df46984881a4b65ffa2cec76d0e7a5f52115d8fb27824a542b9876f0ed21db411585c7110233442ce83b50962462cc2c91a89103503c49387dd124a220c97b85c70d7661d426d8881196a12bc8d591f10b6e332a440c3b509624a8cc8491850c7a18fc4de98511a3d08aec7d93c10ae61aec94a87690456360466b9875076a3464bff86d90952105c440887d10e2221c951863d0c7e2fe46d0422ba52a4d84c7d93c10ae61aec3b4822b1a1e334436c84a9082e0ed4b7c888110fa21c444392a30c7a18fc6c58bf988ea6142115d29526c263ec2b9876f0ed21d3c39e85ad2ab2500c35086d50de619dc2c993b732aa08ac66e8bf90c7e65b2115c6bb0f3e17d41da84a92ffe47dc440888310e22494a2f92a30f6218fc1158be0b2ab1da459558fb8ed22dfabeac5a732a9528ea078572a78315ccc1b8769239a2c5a683cd072a5d4a563b48b869b0f4a8c97987b09abb1e7c2fa93f9124a503a68ec29f073115ce3b485730ede2dc259bd27d23ea24aa2b9c5730ede2cda684c367067133f649188c5124a23943b9874f0e7e18acbea878498431d3c39e8c20986710b42c94b4786ea474c16f997e8f5f0c7c1b7997e8ae76584cbc940332c215cc28a85ad0b6265e43758c330ede1d3c5a38d5d27f6248c3d74b478ae61454cb085b30b6265e43758c330ede1d3c2758b4719fa528cace4b478e9e4f049fd86831067248c91e4573b2f265843758c330ede15cccb988330b7216ec6ae93fb12465ba4a9786b51b0d20ce3b78c3332f26584c7d857332e61bac41985b7168e33f49fd96e912463474611c6b52a5d20ce2a48afb0b8e1bac39f8d0906e216f494a96e91846361c1b38832968f65cc3b7997932c216dc2a486eb168e172c2579974968f232c9fd8b46b303109c2c95973b2c2500ccbc58a788c6169a2b9c54918660af43a788e7314e247493e8572b14f1dbc61999610e9e5ba4c5358fb98666584c7d891d2a5e1ad4cb958fba4fa66023d7d44f179115ce27593ab0f5e51848e685731192248c20f85cb113a140428283f501f204fcc7d83b8b3031524619997932c21bac3b7874f0e7e0d741b6834b2606057cc5394611246249ccb993fb0fba172c25799813112562c67e59819aba5a2468457b18a92248c48e889d118a47d419e87350e5e0a9c282930717a21e1a91cd7b124724f72cbfc73f2fc951fea3f89b9237965f638886aeb17722fc446945c839f1b7c3b985f709d61e7c35a86451b5e36cc91e9257282201140e7854d124a248c12388e511ae4fe4474889d118a18a4380841f301662ecc6e597b806600dc28559798ede2dd4aa596eb0f961b94619876f0e9e52a40e68b6f1b5e2db2cbbc5cd0b96051406d9642b2eb5ba45b759738ede0db49818b6eb2e30db4a0386a30fa565be1ae834aa78b4f149ee596d81663f42cb5c6e52ab165a62c993b71fa1659e3659280b2cb16548f659638e7e132c3738a9b23b60f64048810702de00bcae1822105ca06e2cb0c76f16e9561629185649b671dcc35a86452b2136be35a980f2b0a48f2484c35d121136ae257932319374dd4a184c338ede1da43b68db31b6e0dc49818daf240a4adc3e78c331b5619dc3518645280e45ec1b38c9a9a931b6436d8c069a8f351c6a44d4b9aaa35643258d4ab2bf5d0cc0752b38ece4aca116c22d087d4ace37292b2b2bb1564a325565a39a5594a2f595b880a0f92cacc1df043609d2cabc5ad2dd5655621685b90b1559fe048816ea65b0dc49bd52b38d8e19a4b3f932d0c361c5c9598796b2a716bcb3a568588225a12ca8c4af0d6a172c48f923cb29f1d9c968594d8fb6503aca5c0a701e565261eb849ab28f109cc4654118eaa1ad4a0891ceb28b13c49bc59438eca1f02ca0c7910a3e1d32c9fd1211fda13fc88c411b9002046ac9ecbc5269e2f3aa0dc21d283564ee2769356b2735dacc9bd2f3281d) (ReplayFast.packedGroup 6 0x249497b8607075a174c2688d190b8e1cec39c97070df24c9422f85730d7603f43a78353265e249497b8607075a1184a608923118a0b9c21a822b1aa21aec30383b32ed600d43c187850a9a13fc6d18fff1eb6010406892c29aa31a8411580fd0ae60d4c9978923118a473c48e927d0d760b9c17282df0e7e1cb43b98d35302a354420a8d051a265d9c2bc926702be60f26a8c6a1302a1d3c39f953b1a7b5d9c933983d020e05cc19f95c49a6b348c9918d8e9a33109c2ca845e8ba715cc35d80fd0e9e0d4c997892525ee181c1d9976b006a249c3ee8923118a1cec11582bd0a2a3644983878b0ee6368c2e992170dc62a1ccbb45d381fa08ac3a7857306a64cbc49188c51b221e2c28a889d260e1cb428281410ee61aec49292f70c0e0ecc39d87392e0e346439c86cb0e761b8c35784290ae608ac1a9932f124a4bdc07e874f124623143c58da30d76181c1d6976b006a249c3ee87690eda0af42d08d350ba61184a9183170152215c064966d0fc601047e245d38e721b2c39d86af006a1be425294ed2676174c1748f55224e08c4af74d35a6aa118438a91b69a33348caa78d8e811b1a8c365808d26aa5ce2603c73b0e725c1cc2e8989011a4d52541c4eb27111dee8b992a28747248c9ee40fd845615cc32580fd233a301c67186411b76355ca0e8d950d7618f49ee91f1124a35dc441946b1a4e64241d1851481fb1d3c2b9822b233a346460380fd283250745a040fd8ca2190432782bd19c22a1c5418d51076a13ac35d93dd2472249449192f7110622743bd96ff290a326c28080fd01ae050c9a64d198ae608ac3208b7d1a322d045af919d180e50642b9863d04560e8c8f88b2f28d62d4268ccc070ede1b8c31e8637137a4c042b9876d0b4e462c30290bf21f133e6356845e982b56fcbb14c07a88e15cc8ce86bb0f3e08ac320864b0c7a17d468c8c071b76355c6ca8da51a3e2494491891d114e49f499197d51a4e64c4a3583cb296a35da603d4470ae6467435d822b0c8218f46038d8f1aa254bc48e927d26464c146914c078d963464a238573233a1aec11586510c82193c31e8769057a1cec39c86e32602301c52f8d3d14b636146c8952f306253bc18f892729661f746b2946b1a261704059997722723e7cb368094980f1dbc31e86e30c6e26f41e593010ae6467435d822b0e9e1cfc39c8c151b2213aca978923123a227493e91f50a0a4c8c08996c729de0c7c6038909125631da60acd4529de503c60a89251246223445394b51a6a51acc6c8cf89a3318f468c8d79045615cc3258be5045615cc325863d1a3253bc61f8215045615cc325863d1aae53bc61f94471b2a467435d94b31aba5b2c6bb57d58dda1bbc6938c3f083648445f257d1a646349abb1c73b0e72118cb7cc08f01513466a23919d0ae608ac3208d8f1aa260dc68c93231a4534662b9822b0c82192c68c8dbaa88f15cc115864116fa08ac2b9864b0c7a511c31b86e31705511e11585730c96511c5c156cba8d6349aa23c76f137a109c31e87390d965b2c8ce84a509a22d042b986bb045614546c89446ad97644c23156c78d96130cc89985ca7fb14f43ba93fca33b1db45c443a3882e15cc1da84350d7608aca0797d923e2249449192f7110622749518c97087e608431e83a301ae15cca2f803504564a8c328864f076a10d43b7874f0e7a4674b6391890f0244dc16f914904722adab63c5c70a6e178c28590c5027e64421d1c76f0e7a26f41d183c7079243746a98d772d9635ca8cec46b231626f41d183c9233a164403a846f273e3f32a9dd8731ac952cea59822b0ae630043ba853d281e248c46295771932328aa59c22b0ae652cc15e874f239e19443ba97a10f3e13a468f943712460a9c44e951b2fa552ce2b99489b29a2442a0cd55b16354fbe2a48d1f12462274cbd89270fba231449292f70d764c1c303976b0f161cb41d981f50a0a65dc002951aa7834344a4d8fc6a5db192c36d828124ad4a56a1f925ba9de2bf28f8c53d23970ed49ee93f528311eee32087baa307368c18b5173a5e64f726e0c6e70931369e12180d50479368e32881f52ed5368632787810b96173406d84b89b2f50cc6554d918a9214526c5c0b31f710aa635f921080230aa40084d818a7a13a4b634d798dc656926acc3d90931354e39e953a984316bc6104853828a066c42983169a8f10b4bb14d41a2e606147e54d39924654ba698c7870c9e34a632899769a3f1aeca97422b8ed208ac5c34d19b1be1344365876f0e761ce4373970713120a749eb89bd2f466172116c68f0459343e1ef939d28125264098842a99eb0ed48fb4ce584324fe266ed3b12645335ebe8857884575ba41154cd18cfa1c7a63fc4e918fd326e27583b50a1131fe29c850098830ed4bfb945e9877169c8d44c378cee46e2440c6b3076a22049ee4c2f8166633260dc6ed085a1dbc3b4873d0b6a0f7ca049579081e4f9a48fc9bd231d11ee376876f0ed21cf42d7957907be155c9f3437b923e521a115c22b32aa310494a85730ed21cfc1bd837131125a2469c8d3109da503c48e927d0aea057c0b2996f18fd0dee620929506f60dc42b9940f123a49f4275857502ca057c3b4873f32de2c021bdd2950ed20decc448b5a86f70dc494a422b84561da46008b00845715cc62086bb0f3e08ac94a85f50ed21cf41bd847b1aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0e044fd8e0607cc15e84fd185602cc14081c1294e30040d38c9506ce096227ec2452ef25f8c0f281d72c0e3fa223dca49269e1f520b0c22b000a1cb400880fd124623148e7889d124a235c97b808d0ae60af43a7849f02c22a1c5248a0f035211ec6c841618d761c0c38080dd2ed607cc30383b3006a1dec3f28893096e15240b0878a893f1534c0d878a883b4d3c6c7847b1a2506a63b78769008e2a1c5248a0f07be51ac37693d127cd058635d87030e020374bb581f313e2181a002c0110c5a15cc35d80fd0e9e249497b8607075e0eccbb580350456248c46291cf11ae24743bd879f0bea0af43c18785260e36442a684fd1b4650dc0d48161093e495c38080dd000a107425b88a3112629243f2441d8f0615346c891cf0f3e27b420e934f1491001635d87011b4600144f8d6bb10aa460a451c4b71146224ca2a8a870fc927b63c1854d24fa1e7c20e87d5a646297a20ec70101ba00d4c6e87e30faa208420e81c1044e1f7a451c4b7141e4b020b0c22b124623143a780fd0f063644008862d239e247493e808d1aee36ec9a78c2102c1127e046892525ee15cc35d80fd0e9e181c008822b124623143c184fd1b2214dc316976b0376473c48e927d02c61b6c046849f104b35cc405c7af183d127e36d86d5269e064439e847b084616bc2608a89150a30e424c849f0a5e5dbc1ec80bd2da1064636c86871a92344c69a8b470af2059463b41639aee36ec9a7847b02c35f446ca40118c5a15cc35d80fd0e9e249497b8607075e5dac01a822b124623148e7891d24fa1e7c04682bd0ee61fa43c1851509fa50dc0d481910d0e1b5c5498d77269e36542bc816302ca058400841918e9e15cc1158923118a03f449292f70d761dcc30387830a9a14dc3f485150c5a0ecc8e7891d24fa235c472808d0e7a18a41e581910e0235dc9a7852d1b2a16bcbe8419184561dcc07e892511ca18a41e5862b124623143a787830a6e15cc97b92ab1b465dac48e880b057a1cf4b2280d101ba036c92b8d770a6233f40948365032118b62b986bb01fa1d3c49292f70c0e0eccbb58923118a235c472877b011a08ac15e8ce3283233843b986d724c64aac3c187030e0207ac2a680dd2c89023607e8573233a1dec2b9919d011a08aca0c8ce10fd21454316891d281d1fa63b9949c8c5b228c115808d283233843b989f113da1fa42b9919d01fa1d3c39e8825199a16a4a078923118a1e0c29b8d530a5e0f2c314862d0dba1b7c0e68cb917f60dbccb14825a912473a3f4d19d0f3e023407e822b0ae60af43a7873d281e2494491891d25ee2394462927d25465dac8e7941919a6333467084eb26461dcc955945b197252743c18da30352145429b85af0a5a0f2c314862d0d0e1b7c0e88579104a05940b087e88ba7558c951444ba5464bdc48b8549260e1cb49c442e586ca65fa046c76d171208ac22585d3075a12ec6c885150ae60b9435686cb0d7654bc49387dd011a12942e545d381fa15cc3a785d30d7652c4a9745d38456174c6c8851501fa15cc3b6874f17d65fe446d92f71142245cb7b93068ba7112c07e822b0ae61db43a7934f0ba635ec8e7891717d64bdcbfc45d381fa15cc3a78a5c889703f42b9876d0e9e112c6cc86bb141a1db42258d9905ca1ab435186cb01fa08ac2b9874f075a174c53084d1182a1c722e9c3b3075a366415e8353265e2494491892725ee23143ee85d30a2a36443c58da314be296ccbb45d38d5a1b2c268808c88970b9435686cb01fa15cc3b6874f0ba6301c268844b14ba0eb4046c45f011a118a225c76d089634aa603c5c10b4246d22e9c2e50d5a1a8c2e984c30d961dbc39d8739180e1c744de8d9e8ba71b2c3b7876d2eda637c2d0444b8eda15cc22586cb09a21a8c3b6871d25ea1ab410985d3117e4c8a2e9c4d10d9603f42b985f50eda1d3c97b93f90c0e31141d682992ec50b9e35d987285cb15cc39f873b0e725c1c17285d305ce3544689940f123a49f4a30815f02ca0d3c63b4d518ae60b9c2e9940f1a7b247493e932316bd0b9e3b685d30e761ce4b838d2b05ce22fc6cc841b0e9e15cc11580fd05ca34f497a85f531be31141548bea9a7b29845c445d385ca1cec39c970701fa08ac2b9874f242e1b5437185d3233a29866c885150d7654bc492892325ee2274462976b260e1e2c0dd872d0626635428245d381fa08ac2b9876d0e9e4d3c25d83ad0ba6297635d8a0db26e181a2e9cd2b1b7e36046bd44bb8d96134468c42e58eda0b945c4444b8d7e2faa173d3231b310b9617383530e761ce4b8386cb01fa08ac2b9874f0d764cbc4928923123a4bdc462927d0c0e0eb42e984d11a32112c17286af08c61b8c37494c11a6a1dcc3c184ff0976344c61580b31ebd12ee9918b2e8897297466e8a0c85cb355c22584250ba61d3c2b9822b01fa1b2c35d8353265e249497b8607075a134468c85c707665dac01a8923118a473c48e927d11ca0b9c17282df0e761ce4b8386f90e7e1cf46a887830f0a14dc2a684ff1b4635746898a611aca34f46c784bb0dba14c467e8131060e06e49334d5d8e9e15cc11580fd0d961aec1a9932f124a4bdc30383ad0ba6134468c873b0e725c1c6a88923118a1e0c27e84152b2512ee1e58d3507c618b43148075080e011436e93391eba3ccc80080cb0975355e3a7857301fa1b2c35d8353265e) (ReplayFast.packedGroup 6 0x4c8c93e88c70b8e089cc2895090a5616f2154c73f04561d3c0b18549118a1e1c189830b0ae64c1c320863d0f4217d42758907113a141407d9577000a1db415e82df0552107eb448b4e8553340c1548d2085bf1524275850502824f2c9d588c91b4250ec44942a9b0a214aca844227950265da0b1c22702c612b423d8c01000a08ac2b982bd0e9e06a469f8c7d1436287ca07891d24fa47d416f92a7125634bc20d8c0f097e33ca113c163000a089cb748d36844f0014b74841f02c6001411585730ede1da41b882271a5e562c2db989d0dd6303c33b8d4d06ce4e6a113c00502c60dc439f831f0616089c679841f04560aa425685730ed21d3c28685410aca0f546a687af18a2303a20fc16318020014b748c7c844f058c00281a930ea34da0d4d6e90009058e0d482a902c611ec11585730c961aec60080050e9e5664a078c79124a12fc46b990318e106a623d822b055215cc32586bb0352503c49288d7320624748fa927d1246231400281630ed2059495385750d1e1cb415293932aee0d6411341a98a9a06a42ce82a9000a058c23d822b0ae6192c35d940f124a235cc81841e8b3b0aa411585730eea1504c838ba683530aa423d822b0ae6192c3a7859d291206a22cec00502c612fc5d7454d8552058c23d822b0ae6192c35d80050e9e0d6499789251246235c46299030352107c25f8c111a5912fe2dd9392883f33b4c4e8cea855312b459a42a582ca2eac39a857482c711ec11584ad0ae61d3c0b18c0d25da2eca0b1c74f0ae608ac600847b095a12fc32586bb000a058c63895992cae31e20b1c47b0ae6503c3a78573045611ec2568163097e192c00282bd124a248c48e88c523ea06a41528bfd18162e3415486f1042e0d643e9836523890a9636d864b25ee5dac92b81f32a7200dc35d879f0bea086497688e91762263420f8421054a23f225fc64b0d7612fc59a416388f608ac2b9864b095a1aec0b1854d124a235cc818b348a9b528c23d44bf897e640a0b1c47b045615cc32584ad0d76058c21a854d19de2ff46cb84b10db6560a2a6c4ad0b3a00120b1c4ad0a7e058c677453f800a13f4c444163800a058c2dc8b1c82c711ec11585730c9600143a7940f124a248c97b88e5118a54e40d4965b09fa561ca848bfd02c633c227ec371000912feca688f8895b0014b748005240a2b040029361163a1b840028c01045615cc256836506ce1f4495b8c7d0b6216b457e864b18f231ec3b9853e895b02cc0029361240a300411585730ede1da439e84ad18fa192c25f8c7b0b5a5564a0186a10cee65a225fc47b045630042568c7d0ae6192c00286bb0ede1da43a784bf0b62569c63c44bfa80630da256c0052dd602cc002857308f61aec3cf822b0bea1dbc3b485b10b5a12d469b864b095912d60b2841b19ca217c45f975911f912b69b092052ab60dc4b6c8677184d11ee60080050ede1da43b68c81095a11ec60983672ab64d841b896e92db219dc3e88cf71a9616c40598c26895b12b4002876d096a490c67b44b5895a1db46008c81000a08ac2b98769096a4e4c60944b59a8611ac3d18a25144e091410c836701661b8425a8cc5097e34cc20e8d3b328e4edc1b88fb2897f14342a085651f8e4f0446f93b720a605ec84544ad8eda350c002822b0ae612b469d85b90b6e33dc69987750a82641cb748d54896b17d435e88ed25b912b63b68d43180232045128a27000a08ac2b9876f0ed21cfc0b2847b18260d9c20e8cf70b761594699854106e25ba4b6c90771a96041ca3e916f178e01e4340441d86ce059420d818f095a217c45f841c895b065c05986e108360d9c10c87a30bea20e44468ce501fa50f412c94310d6607b425695ee88f74814002418f82ca106c0c7880d1176216c20ec5790e6a49321eac775079a1b743dd42dfa81e249c3ee8923118a1aec3ba95990a8234c2154cc090b762ff2113cbbb0b762e9a002c005168106a63ba9298832302ccc5d932282c71dcc0b0c6df0c5103f62fa82a8811b1e8c7c140058eda00145c440118d66640c25788fb120221c446287dd0c0e18243c585d1076607d40cb81992c8500162b9940f0ae61aec04680fd04560af43a789251246247449392f7118a49f43ee976b0c0e473c01a83b30c5a00440028a9302c636946c8878b1b4665da002c22b000a1cbc39680110c5a15cc35d80fd0e9e249497b860707665dac01a8923118a473c48e91f524fa2274046876f0ed2058434486870daa1b6436d849f032214546c88a610f1606a41a982df1b4611ec11384b507aa359420e8578896b47246c743d587be51ac31d82050d0212fc20991a5233212d41ea422786a6089c412447b8db21a242b986bb0e9e35246918b4732fe31dc1b298ca844f1da43b791db1836057c33b8c3906764a520c8c6d90e7a06449a793630b5634120c8c6db0db21a1c1138579083a1a1c2bc815f0db605940c8945518724a6c64f441d9ae6307c0b28b471919089e20e8d6482c308ac49288d701fa15cc35d816132061454381870101ba4bdcbb581f3000a1cb4008862d0e9e181c1d98035124623148e7891d24fa227441c879f0bea0af424f847b2d761f643f188551046208411387df083615348c1822b01fa02343b787690e9e1cfc3c584ff09f915369a78d73327a08ac2b9874f25da202a27ec46b09fa34d2113c1f3044e)) (q (ReplayFast.packedGroup 6 0x18c2b348f98dce013c024842324d923b6375981491cf4d1c86d48c9880a103c24c48a38cbe18da44ac04b009e14d2438d2b50f39216e3d685a690670ad43a6482584ba0252410c04f2d712036156996e901702cc7d847dfac7a16423edc22324b91f56c4686a12b151f4e08394928f77053ca3e47b78f42553c39893f88f5f4b4c2aa476f8846130424e476d86be2b2a3b4c5b10fa11a2eb2c83d288fb106cc9d937508f91a260be8fb28d0f108cc0f464f88060f92316c2a30eba632a154c7770551181e3d498350b25174627594008b770a04941459d843250f498891c48ae71edc19d454d8432342229fc5fd0bf619f228bc3710d15144e35a87b089fb1b0c1ac87b0895b1ad4954447b8416071220fc2b904420d421eac2b3000a0c7c1ae82ec876740fc0c08fa885531b749254255840a0c3a115c08b005d058e3d497f281f7001401e803b05e1004636d86b5247a249441c828111de510c92b4005857a1d3c2b9822b0022058c3ba84e90a7a0aa43d080050d76503ca1b89251246247497b889d114e231493e82550a0214143c38783075e03ec0a08641264613a428995cb07a10016154822b02c6004429e87750e9e00143c1890f112a145c94740058ae608ac320863d055215c40b180110a1a00149f684ad07661b9498295a50b7a1f321d9c22b0ae6192c002876f0eda556cbd942a985520ecc00880050e7a0f54c8f822b02c614542b9876d0e9e0af423d987516590f561158163002214f42b984fd083e472c29f83d4883f13f41158163002214f43ba80050ae61db43a79875083d0f5665887e907aa145220fcd21196e190496d8c9687ab08ac0b180110a7a1dd400285730eda1d3ccb583d51ad6472c20f43d5800a65ac1158163002214f43b6874f196232dc6d98cb287670f5411581630022001437583b327f6248a1d9d4a30456058c008853d0eea00142b9876d0a9a2254487957707651536008876d0456058c00282a91a224d8428a87750ad2145e094851687ab08ac0b180110ae61db43a782bd07aa14542a6847b1b1915361ea822b02c614542b9876d0fd22d7228bc005097f0dc4b6c43d5855200143b683d5097e4d8468844bf845600443ba874f02c614f42b986410f0624443ed942a87ab4d8468542a98456058c008853d09d21dd400285730e9e1cf415e84bf08f614541ea91cb0a2e229c46285130f0655dc1e5863d30a2153415499151b111536cb5991f19b5145e2b984bf0e9e1aec41944fdaab6001225fc0052dd21d3c2b9822b02c6004429e83d508d600143b6873d097e145427e97d9095a647caad8d8c89fb14f46c9841f0b5a500a25fc5730456058c008853d0eea1db4c838b80895b1db4a0c8cde88f713a43ba853d0d76347c4928923124e4bdc44e88a7118a1f7412a997b0a2e473c69497a0883f36e41ea8d2485530014aad8cce844f108cc9041cf9f4640ec0c090ac802300141b8801083531e8c25a4011800a08ac0b180110a2a4c0cbe685730ede1da490287d1256e16c42d68677035233ec60b8d5f016619047e8917b276e0d9ca3a8c84835315cc0d480050456058c00885150fa216c495b920526065f343a782e717fe34040e78cfe835300141158163002214543e885ad0b62481498197cd0ae617d43b68c1d1ac635d468187a10d6612d46008c8a80230014b7481a90ed2171c11384fd0552159411581630a9215cc15e874f0e7e004435d8d1f124a248c49392f7113a1f7412a997b063e52a4b6c967512124fbc3258651147a3064644997706ce44c2008c163000a08ac2b9876d057a1d3c6b18a45148635d4c4480111a0506a611384fd0552058c11585730eda06a4a5487af039a107c3b986410fd24c1c6ba9855122d107e0b18005045615cc15e874f1ade357c51a8a333112004467f42a98456058c2a480050ae61db4b4482a9083e12b4c4e96e908f512b620f82a9000a5a2411581630a9215cc3b787690eda0af43a781a90cee11ec2db94a932e207342568d211a4a1dccc0793d32aed12b62a484ad150229fc0088db8895b1dcc320990722ee30f41b38ca088f734446c682df1b25107e15480052d1208ac0b185730eda0af43a786eb2b16296452b8d1100220eceb748d928553001411581630ae60af43a782a92a124fbc31e98510a565b62154c5730456058c68f89270fba249446b87e90d760014b448549057a1d3c20f83b30fa61a84372997115fa11ecc46815f0552300cc858c3485530d9c154447b9a16642c6c443b38b6e172c68584af0765107ec4e8d0b32160eceb748d8885bf1dccc8342a984325ec212ac3b30c9e181a008c5490c960042113c00506e2058c115854905be4e2c991927d118e4dc406d84af117e20e4275874f05522274282813f0ae60b9c28083af0766089c3b9980b118a21c415e841f0dc20644059804707a621e443988570fb219443c581f5243a592c304868504a9107e002876d2dd20c7c6dc997f18790b7e1548163045615cc15e874f05be1524275889d0a020ecc28293cb281e239c9d5891d027e232493e937128c2036c07c8117100221dc25c864b27dd0b7e3b68b2d000a1db420f42a982c600142b9876d117a248c9918d1f083e2cb2113c16309d615c41158549000a15cc3b682bd0e9e1cfc44e88c50a02602c9838787076618f4320865106260c2c154846b05ce) (q (ReplayFast.packedGroup 6 0x32c6a578f08994317ec2ff95d4993f3bdc3138e96993b39643138e6e991b323478d4c978d761d64b71940e991b3a743138eee9917398c7044c7185ba573a60ecf1b1dc618147444bfb8ebe31c254ccc1d1d5120260a392de8d172adc58283591711047e39d868b023e4a5c645880904220c9c5498bfa90131a2c08f873b252e322c34a87c10d3a307c54c871d192e2a4ca32902110123274646936f07313276345811f051e2bb264bc68b023e0a3c39d929719161d24102830915da32362fd8ab716ea0d94345811f0e764a5c645863d0d4e55bc6428b0499171a7434a8719187e2a62642d4672b365512640c0e918fb006c0544c798826270a53cc2111525270e107853e823f270c08f82110d161be434e86a70bf61a542fe8327063e19f45498c791dd601d420384131cfe2fec8f18a79188e39ec7668ecf1d96011c944871d18320e3c7468e5f03d652ec235846f018a37c25fdc69d0d2a0e2438e4a7993860c7c6308eeb0d4e17ec8f18bfa823f270c53c868b023e320418f8c3f18fa3b42640c9c314f21a2c353831f187e3b448f18c46823f270c345811f187f1a7434a83890e31047e4e18a790d4e1d242fd8ed119023bac7438c85023e0d3c6238c3f18c1311e973835b06b2311a642ca7913863bac7438ed10d4e378411c8beb1736478c9724c81863e270a63eceeb294a318263cc5fb0bfa084463c4c7b8d3a1a5438e4c79881a19f2638c6bb1b0d317eaf18e20981738946f481811c7d2d1e10281e695130804937405fa596017a4e1c68b13862d1c5444bfb98f232a25a3c74918b60e1c1844a8993862a24345869d0e921a5439d8b4707021c641768c1f23f6382c5764b4793864b2c345805f8e920c2c184814d0d3a17ec34a85fd0e3a1c6420880ef040a017c33e49c38d16302c54c89c3057a56cc1b14a998e920dfc62d83089387302c544868b0e921cec4e182f12c160dfc5a38a9897df07d40fc8e769387302c9658a790d161a74353874913860d8c1b4925f06160c2408392610122316c13c8bef24de08145fd4c5b8bfa180462d4a5f852e297a62dc29b052e079a628ce7d1d720b247094c1386de0a5c1cc4c0b95121d2439d82ed181623cc6098c7b1735304e3a4868b18160a5c14d926f06120d9435391e31512304c39d8a890e920bb46308c4706b23b52605c6a723c61cec544874905da17ec1c8836506de302c5768c138bf6304c6548c3f18e1304e2fd91d906b6247473d91f5037e551464e4c0b97ba2fac5cd8b9117421aec9544b47ac0e307a544c68b0d3a17ec34a8601181a11ec38c4a798e7618f497e8a78950b39d43028e9094f318f4345869d0d2a1c642fd8a851b6a29e45a3863d18261a2a542cb470c7a1a2c2fe8a8518162a246de8c1398a23c2a544cb471816304c320868b0e9217ec2fe86010e760a6c14b81c524de309c184836906fe329c1768359261e2a22628c8f302a24b2c34e8695257a103c38b4a998d3a1a5438c4a85950a190454c4c2797d219045f14b47968e302e31e86950d161a7438c4b478626304c34585fb0bfa09fc613831f07122a245a38c0b17ba0d6c76a4c0b98a2190457e8c0b17c531465f48ca718170d6c6054c278c7a30aa609c73b0c7a17ec6db85fd1b7e190497e8dc491e71d242fe8601061623cca5f468b8e761a2c613863d25fa304a613cf1b18a20af4613868b0e92307caf28c5b06120dbc62f8c7ba3f6382a63ccc3f17d631c61aa8e7a98bf0d4c2fd8ab716ea2eac5694c5b984e300a628cc5115da309c60f87490bf6180439d847b2c0e0bc2628c73b25fa62f261fcdb7037e2faa61ec2c92a3530e601a81f525bd30de1648e84986b0b245764c2b8e764bf2613c68b064e304cc5e4c2181b2214a60fc749061652fc1b78c18983b383427f8ea298373a2475882311bc53066102926e982f17ec2fe8c1580ea01cc33d4c138bfa304c325863f1b79304e2fd85fd1b5a36d2608c6ff1d61303e3a4826504c20c22606c5fb0c025d3a605c2a30ec2085c0df932926560b32603c0092a4d2ff63cc841326b11a2e2fe8dbb0d3a1a943a485fb0bfe1cec5fe867714e60c9c603836f06d230fc6518c030f320c34209867b00e6302c60681311aee5a6c3458d27093a598c2514c0d8d3a1a94a8f96470946349c0598dfe9817031405f93c9004604ccb2391db1b2a05947274c078bfa17ec5fe8677064e1d24601830897fb2ff46034c09820e5882603c5fb1b6217f46dd873b0f2e2dfc3208f1a980717ec2fe873b0cee08143cc8bff882619ea5fec5fb1b6217f46dd8327063e19dc5bf8eeb18ba190474381bf17c92fee7008ee1049e3ab2345c5fd0bfe11ac05983cd07d237ca1dcc68b07712eee1b78398976759b45d8c40f09c5296e52d8b66975f0ddc3b44bab842a62ba5a3c323064e1a54353869d23c60e2438c871d1527104429f4a8998be31643208c5a95032e1c5ba864116f929fe2ac948094c32df45c386451705297e374933694b714546a24a59881e4afa524d0971e7e08c48524a45a1ae46c42e491a8947b447487982311ea128d601681e307c528ce3c890c6944f1a4cb904a1f9b221e1a50dd4c50e99283e36087510c8a560c9c14a0d8ce619d403e49f1a34e3f2c237919a93db130424d498d9f9a41640c090d692571d446d9490fa356467c2378fce921313c4ad6490180ce) (ReplayFast.packedGroup 6 0x392c666817f1db932860668ca11c05347e2438d0299433284b8897231e1d32860448c5b19424a7a681c5fd0bfe09ea650c08909163282666c265017d328662d80c91942393a658c4111a5d32860bf80bf04ca3b7a64fc39f079d316e06c8eb0980f1fbc3fe8c07014130de1f7929092df0fcc9484781823a1ff4b3b40019dc65d2c77185fb0bfe5a7400044b78e76347a004c5fb0c023a2cba7930c8003000400481f10f02340c25b8001001207dc3c081e905fe0bec681896f1cfa060c714496f8bf618040e244b7896e3a2c715817b1c8606040c18ded02aa3a3a25bc1e90bf6180417f81c52619002600081e90f0217ec30081c50011055607181d28013340c98682fb05fe3b840c18e3a80031e04681800100120554a6c8e4d02f6581c71a40098002359477380091a063b8c7898ca11de2036c78496171c3600cca7984b680133b8c7898ca11a060654aeb40019dc63c4c6508d03186e340c00087811dc63c4c6508cb11aca327c4b781470bf617fc66680330fc201743f787fd10f60f1c7718f131942359468185c91dca3c142e38147007e1d1c21a845b1bb6358c05096bf0b0200240058df72a4e012460485390a62316c2de4ccd9a0600042e487811dc63c4c6508cb11aca327c0a383130bf617fcafb95fd02aa0f1c6998ccd1bb610d43f087ef2d15000677185fb0bfe34ec7718f131942340c61b8f131dc63284658878112de35940008c9f1a06051c1898d211a5a33346f187e100ba1fbc44b968b1a863854bdd8e489a8732846a1815529b2394a6a1c46b1c32381c25e846f0dfe37949d08e0c9a5b34b47714d219e263b8c6508cb10f02359464f8d03028e00cc3f284b7902e066c6814001993e340c0a383131dc6328401f85fb0bfe57741e3806708b6580466687e100ba1fbc44b84b71dca376cb458e4b01425afc0008df70a2230247194ccd806600d40188d571b91327e6a582ff1c6130de0648d452c020224b4c496f9dc617ec4de8d031dc63c4c6508ef701b657ec0a38cb10bf617fc776804712de378401887e100ba1fbc44b95dd078e01d421a80a12d7e12dc03f8e0108d603024b7cee31a5a3c4a3c0cee31e2617ec2ff8c9f186e1e04afe8de08f3703e4b0a47819dc63c4c64f8c370e761e6c6818d49194232c42fd85ff078e26f422d8ddd1bb637543c085c901b63334b038dc9006625ba666cdd9008e37743a385311b9614445208552993f17ec30081e9193e07f40fb81c51cf1327e76381f903ea3ab46068e86986f327c6818d491dc63c4c6508cb1186e340c06980311dc617ec4de96b71dd930de7718f13194230dc64f8d0301a600c46a48cb11a425adc75d4c37993e340c06980310e761e6c6a48ee31e26328465885fb0bfe30dc6a18e1b078e26f421a8ee729e61fc46664d439a06034c018896e9a673864a6c8e4a92df1e044b78d02986f327c68180d300621cec3cd8d491dc63c4c6508cb11a4230dc3c0896f92de4b7a61bcc371dcd327e6818d491dc63c4c6508cb10bf657ec6aa95f7193e3b0461b89bd1dcd30de0fe8d0301a600c4771804729e61fc401887e10ffa17ec30085ff2bba0f1c03d84350142002408b81c5186d327e6818ee31e263284afd8d552bee3c142e380d300621cec3cd8d49196200fc3a385fd0b923afc3c081fd1ac616046b28ee5008e53cc3f0805d0fe21ff445b8d6f0a7234ccaee8df700ce01ec6048d430a62327c6b84d6f8d3a1a94a7285511c6614340258c09093a16f26b2cd211dc5358e6818ee31e2632840698eb71ac634847724d63810600c42fd85ff29e61fc469d80a09aab340c06980311a923b8c7898ca10bf617fcaee83c7137a01e421a94d91d6e020c05087f11aaa53cc77385c91dc935566aa81fd1c1d357e26a8c169abb0dbcba84ccd81425afc0418df9199a39326abcdd105c237526aac1fd03ee3afc1708e829aa32cc459c83cd163933c60258cf09a9b1d84c414d4b808e01147494d49828e05147604d4581b6587a6a1c7490bfa18040f3826f061534fe78496231dd934ee21a83c69a6f33943a483109a6b1c5caf94a37991a28da699c5fb0bfe0f1c779843508b65afc6ed4d2f8bf617f46974d3187e25c72697c71526b1142627485089a5b17ec2ff95fc9a531a743e74d259e162dfc608cf1b18223bea690c5fb1379347e3cc89c38d3a17ec34a85fd0cee270c38e4d039a063c5a52ec75914b9344e0a6947c8457012c083822a9a17176c684c0ef1a0b056c0d04d039dc639c4aee807500f259247894d0181ce068267fc7470096013c2984cfd8092514267dc4550b4d33de207961099e731c43e14cf181fe4982677c0ff2c8d33b622a9730999b0124666464f8bfa17fc3274ceb81c20682115c6010bfe00e41154ce5840209849374ce3828258e2670c5fb0c0211ea62dc46b079d074e13293c8801f074c313800f07a5306607b934c80bf1a7434a8c5b00be306438c405f80be1a5497f928904f30814549405f852e1a7435387490d2a1cec193928906de0c2c13c83992042039402f8d4f0341300e39d8c030f2d337e320863f16fd333e667817b02fa379a66dc70324aa144a669c73b0f2e1e640ab8a0c97fb17ec2fe873b17fa1e5a667ce27030e37aa666c03b0c0217fc0488101005d311e6238ca9323a318264fcc9f1dc9327664e8e64996332c41ff83fd1de1)))) (q (q (ReplayFast.packedGroup 6 0x569b08015003201bc3759403256e16c427d83e113b7483c180863a935713ac34089552dea1d94541806d00de19ec3ca8a7f0a6e4f2c4f389db2d9227924aac6812dea2a0c696806b00d201b40378a7b1356285c4f198c1149a4d844fe895514d625962548bf892ab2a0c036806b00d201bc53d868126c227f450b98c1149a34b44d58765250e1b24c7c98930bae28c4ad48191079a2992340ca830d02256a4a2c0052a851a064b6894d12f61d4c54189450d0255d4c6089548d0301b403786811b0a192c4b24d85876a4c2a4a2c9450da200fc01c859b08ce1a84aa54d818d921c726bdc6e7099616ac9ff4d798d921d943e14d77896246a2451c6e3114533763ad8cdc9aeb3c0c1604d738eb61b049d891cc9ae30c9c3ce4d63876a358a6b7c005065a1e5a6b6c6c93285359610e83752a41358e8ec92f323a1355e1da81bf21dd355602193a69a9300e401f8f59231e10dc8d64d45837e64e2629d29b056649e46294d438bea4b5269dc6b50f690a96953868f054934de36093ba9a67061c8144d2f8baa1f325e5d05f1796407a696d20512f5329635a8ca49a431dcc32293068a5314a49444d038ebe4e2267ec3e30a693326a7781e50f260c3a650d46706aa4c52443c4a9110d32769e291ce984336446d94c09800a0aac0b14a99876a4742541c76b308d03ee155831f01f5283e00282ab3115247e02680490d5a1a8413e48c7ad7e11bcc094881873e017443d94db079d21e607198a88803081420386350cf50f0e20083c28c9f53d4a64964e89431bfc1fe828c87d35284002966e869308041c3830e85cf07e461041d5960a0d2457c96e915fe075457b8af32a9a2bc4257932324fa231c173937116010b9e3a787650ece2c0c1738afa83ab2bccc3a8af106920fa45808d912dd22bfc57c874f32a22c0c3b581d515f6626cc83877515e90fa6b748aff06922be43b28767240a2c0c5798afb157661d435a8af1110202cc6528aef319a651c57a4349800a2b5458283e916061d943b598c115e62c0457d8af706922a8c57f81bf3252559457743e9960a4d84578920515761b840028ad50e7a0fa457d876716022bcc2508af7323e16b4cb58aef28062bfc57e84a9141d128699188c1124e476455143e987d22bca225d6e915fd0fa635d8b0526c22bc43a7873d07d22bdcc8f955932d62bbc3758aff076a105c2548afd0c7e557a1f4cb0526c22bc43a782e68693192c551946725ee245c8e78af5160a0b7e1b8876883ab075457c87b90eca2c04579876b15f61d3c16f8af70b322bbc225863d0c82192c57e8aff0dc64ff431b87190e2e2bd41ef80f1317d0b7e5798d9109d61e842fa800515aa2c1416f8af50eea0b0445e93232a9a2bc216fc4eb0f42595c5789323117a0b043b9955b15f907563b28b0115e61dac57d85970b362bdc57781d527da2bd42d88b0483ab2bcc3b58afb0b362bbc1da87b90eca2c0439e834903aa0b7c1f4891f0a590b7e5798afb15de0ed4320864b15fa2bfc3719887231907561a487b90eca2c04579876b15f61d3c29b82df0bc20754320864b15fa55c457f42df8a6e1d94580876b15f62be45829403250e490c57e8aff05be2bc21a4c7650ed60d2458243e98eca2c04579876b15f61d3c57a84e90a7a4e24577859b0aca46ca1a4d403250e19da0eac5970b362bdc5418aee83a7169ccc085a080ab4604237917c801b00340e9973108aa548c0ea88f300aa074c69080c93185075675580cf1bf9074e02a800d0192074c0ea83e900020eb43a386a70e921a540298f810222630c1c2838b1a320d240b941d591e60034a9181d483a7015400680c903a65a840a987490bf6180439d805302460754ba7838d05d9074e02a800d03a6014c1f4c38f03ab583c6f780d11d4d074e00680c92d41015604480c900aa075473380d101ba37ac72d81d31a6d0756006805501125c447354055801a022402a8053199e38fa02bc4831a05015602a8089001a008cb028e6a80ab02240068e6701a2548c6f54053807218042ff8cfc801b378c06a83e919923024650864f001a3a9471680d51d5214440448e5b0192321c06a8001075a2a64598400d91e6378c0658089001a33941c78dea801b23cc6048cb119923284327808900a6015c02a80011a5a0e3c7348e59193a39941cf851107a6128443c800d03a934b64798089071e389a650c747194214c2604cde301aa035c0448e6718123a9a664c3e9019234146644d1f8d3a1a5450687189993022473843e99bc602241f48cc90bce17847354cc981ae3bea1f4cde301ae1d1c1f485310a5e16bc6818efa87d3378c04483e91a3e34b46978cc91c4e179471b4d2f9cd217947804d2d80020eb4352869508ce17947384cc98b8e0354065808900a6015c00085fb0bfa34846f58e5b1cca32c4672839f0a2232741e98cc91ada21cc1da88ad0a9d34862f28f129a3f378c06b80891cce3bcc2ec8ef487d3378c06580d70bfa17fc32783e91bee125477a4ca1880657b262dc1532c9130261c788f28113034c06680892c02371c6048dcb18b605ec6e64c5bae46377a604c0d30112316cb008cb11bc203346e38ce51ba6347c6ec86271a4201246048ca09a4300042fd85fd007a29943028dd09943034c0448c5b019a371cb008dcd02fe375c13297511bbd022662d80db019232846a280892e32) (q (ReplayFast.packedGroup 6 0xbe009802e80fb004c03e4db3802648026d8c7ab0f5205ca440c3ed110136be7a4823121d136b637986eb03cd1fe6009840f256102d69af818d030a40b2051c08101961fc43fc8893014602d414084b89b4b16bcc7644b38d6e12ca618c005186128ae0238a2a8ba31e842e84c0781a6301a698c0471a6118b61ab862c8b3b0d9c2ce418f86ce063a6d1c75125d908b6342822c9b431d6cc394d4d8d7e353253dc6e714f5298e3558a628c9f586c0004097812e193a6cfc74307d1365e3d5941a9943085c6504d95829a06826c9c14d2c9120ce30088329b1f1d54a254c9b8ebe326a43fc6dd10fd310635e8c409b1b1d446d74a4f86aa293a6c3c6bd2f59001e09b80069b0b03e4b0149cf81ca273a64fc3ed193d01b6217806c999b038c666487984c221e2629c37518a535260f596bc8a2f0aac28b4d3989e66312696c005284d3486002941685db001417642f3800a0bca177c00505dd1dc60028770989b010c82d4739800a537216ac7390e761cf416a4c378ebe64b2618c2ab2c112a363b9959495071b2cc934a7f8d42632253dc4232a6929ae365976c94cb1d6c6184a638d364f5a529d5dd243d293e3b08e448f671d743d94a4d8f424fe251ec7a12ff5005e35b97fe8017004c209820f259d001e07b8116800710dc00387f10142000c005801694770e94b4e4a31ac7a535217ac00505e928ae06d8c36943b43648bc81851f9d28661ad8aec91534794bfe451989da1464a2e888d1151285e188830902165dd2508c01302da1a842169840941f05f47b5453182f64162255c6930d32127223cc73d0a6102c620b84ab016211e2503cfcf2492416a501d3632b6e4d3c9f992bb0806101423096d50bd527fe260939709365cb45e1464f80260884b8041a5834a193a4fec49709221aba178c00505e127e60a7963d29ad27d691b84972df5279e009922f24fd2796331931c93c74cec06280c109c6137404986e92e09277e009968487770e7c1f683ba93b30fd401b80db028a1f824eac03101961f624e7c48701810f3e01887e50fb21fc443996bf079e10d41ce83c0935f4dec2df454b808e152c29c96869343022c2c08170930301d4039867e92f7004c0ce92bc92eb0c3c626830a8e0f1b6425786451a424cd4383496d806600c479643e982ae0fa2498c01330f6058a48dc6b30eea1504c82450b8b561b3cbe1952313d9140e048891a88ef1ae410a8281047903ee3b292fc8187009cbdf40bd819e0354793406f8286036c2e495cc80db087c05e809a80d7142c393850280d3087413a4055802601f40ba820f0f2d00fe00980f123fe05d43cb403d8d8e19a4b92403b8026012c97840398eb64ec4bc940198cc21c5a00bc037086e0fd49ed401381f6004a00ac03b1fa1004e00a897b1a5a015403480170072004c00c89a0802f00f401f942d0c3d004e034801700da34b44bd8055256e079c01d801280d325ec02a92b71262005c01f806d00de19ec33f87cf0d26609a01dd17b04a2442a01cc97b00aa4adc01c80150076006602a897b12da24c400c403b93ca18fc4f1401380aa004c0348d2d12da030c7da801700da34b44bd8055256e079c009806912da030c035803b007a3e547c78f5d04960b2c1648f9b1f4e0e247d0424981660d9c7da405586e225ea01cc97b06e224c44bd801513ce25b400cc069007200fc03787d10f9e1a4c350846908ce175c271401592da00544988a0300d201bc21a84df12f601b4aad89ff00320154503867f0c8a352202ac97b002e00fc9569826803325b400a89ff1262280c034806f086a137c036867b13fa18fc6a4401580d201bc498896d086a137c6968039007a01b400a89af09520a7c51e8980802b25ec0358931002a0924546875d08ee129c531897506ca02cc00c85b10b5a28ec9be8a52803301a4037893112da10d426f897b002634b40618039003200fca8483e300aa10dc7944975849224c423b8015151a1b0403592a9139e02cc4bd801300d234b44b680c306da00e401f8fab086e3c8a23bc93100d201bc4b6843509be004c69680c32da50926124801512e9092635b806b0f3e1d7491e84a90d6e1b8420b806900de24c44b6843509be25ec0098d2d018601ac00b806d124a247444688d70e0a1c0431e824908ee37d41e58d1730a2091c0f38f92849312a435b803b007a093c124824d1a2e3a5476d8e171d020bec1648ebc93571ab423149a985025d824cac75d247d25b6aa6897a92b71ad4c594957a7f634e24aac37725f52536aa281bf23ea46fa498d6e912f500564988a0f002901ae035806900da01bcaec493ba2263d1411c90e092630d8400a488785660c42340c761132900564bd801506e225ec3b28a8300da01bc98192b70cf64bf200ac015150601ac01e806f0ade256c4b68957129a24ec4988549037e43d21f0d92b24764c8a00ac01512f5015602a8fb8802b1a0400a86c932861d9498192870dca175c2ea871d07061e6200ac9550d025bd43b28a8300d20064036806f07c228ac4ec8a1d31824d8400a89f509be28641f1867b095218fc53f9193079a28421f0c97b12aa1a04b7a8765150634b4036806f31824d8400a867b0f2a14dc44383e113424f2c4d4488793aa4f2c4fc43e180da2a0c03786810eca630400a867b00d25bd49b084df12aa00fc37089ab13be294c52783b5110d) (ReplayFast.packedGroup 6 0x8d43b2859916360ed435e85970c0626ec15e85812bd224e41e189d1165e5dcc6c54939970e36443b18b510aca13a43ba8f0722aa24e480249d18b0a160411a897f0b32180c1e18d39012e55ba4e6c599046a2c6c1da859716d626ec3b1811f156e474446d88a118fe5fbc5a849cb86be27263b2946f0f85271e2cb990e937708d46008aec936f1bbc10e837503ca4a6c629978b012209f24d9c079285126c6105821105e126b6255871c934f0a8c6a143a5874a0f124d2c0f91879268e07b9602933b00c406a9290932f0384b17498f81ae5a2a4c5c5f7079a3d024bdc4f10b6a20aa4b9d68d086e541248fc21d25360dd448f8a1092bf17ec3b3874c92b30aac17644a183f612824a9c65d0ece1e5a4a5c76526b61e640058394927f35e4364893e92870d84573493f8cbe4c7c1c4935a927317d416582c32f5e18321e1c3c32caa613c296492d937a27fa44dc35f24b121f60a49642908f1b2438b474383fe6042387c281194107760ee866326011c2620884e4885f1bb4c0a927107be51ac0f1820510561d0c6ed842f2812128c20880e5012601f404a8709139a1b3c387482ba8d649c410281e307be1bb4c0a8d0f0a5a4e74098815108562964251466f8b966134380462bb0c20cea285c2812f490f2e3d09934847f00c401a803700663f9c797845b1fc901ae11f806b07960d7401b8031006a00cc19382b311e20da4ae3830b23f63f9c7978fe508b6169a1e5c06b06a625cc49783cb042e08544ce920513a50f2e3618031006a0f2c3da406b86a60d841af894b127e00d401b803312721d8c15182d1109a228403585078a6e519225ac75b1c2e4fd491f443b8812137a1e5d3a904850e8e31e95a4847f257c4a18959074608fc53a8767153a4d8450492d10dba14dc2ac8a25148613a41e6850b122909de074829e847f0e8c4ac823f04ee5cec53b427792be5cec9b082df13f62854517875b0eee0f3444d8d70847f08fc4af863d04ee29dc16f8a2f142a1d6c9b089fb0eee0f34481887f113623845259445108e16b44dd87d112a60db44e542778c7a257c36b8767087609dc5058a29064e1e6429b8559148e0f34274891484ef10ec4af994f125a19c4337863d0dae00dc01985370ac615646e98de51452291c3ad84e90a0e1ddc44f882f11ca18ac31481cd079612d44d986f51bb202ec13b971e896b1ad4706899888771ad44af86d726c2481416f96eb0b5a10ec4d189f713e61d6c70b889f105e38344c5443b8ece1e7c96885ad240a4d843d386710cde1d9c31e8037000200c401985370ac61e4c2ee882b096a02cca3b836d0d460e64a039237190210ec78e44b58bee20ac25a83cd10fe24542748a12896b272425a8a2c9057269443f89a68877489cbcf423f92be17dc11f9361240a10ec31e882b0cde19a450089ad01660b7c9b08a0112be00c41f38a39079a21fc52885ad2ab23d3cb968fbe905727ec53498f932d628bc43f8a4a88775cecb748a68847f1e7c0188035006e29dc4968a910cd21b1c4bd92ff1306266450589b313d61b0c10a84171a2e20ac43e823f1afe10ea4c3c615212d260e3b3866931b64f346e485631c1d25ee33496528e6f1e7c27587372645226e01b80330a6e156451784e92482226c283450b8c7a4bf21d1c3a314820b7c54b45098d8e16bc2659309264219ac4bd956b1b910e8e4af8943152a28841d18a05079a2a5c50285091132227493e892326464f7452a89e90b5a1654501919e8a131d6c28443a392be28844a18a95074629543ad8e17113a248ca2789968747257c4a18a9512b229c41d189e909821b3c28685951a32475428543a394421d6c284889d0745142601b80330a1125664af894312b2260c9028a9c9307260c52b8987153a4d842d88a09148621fc31f96e91515261e4d8898314ae1e842fb8a9d26c21f449438a0906da2a2c4e886b30969260ecab8a9c92d71e4c1cd496386ca0c9c1c94959806a00dc64b4953806a00cc1ab98a2928725ac4b1895312c6250c4c189871272627c4ac49879296106401880370ec6385c44f8883087e1b144974983adea00d401989dd13c2480cc4f835306be26dc4eb89c7054638924a1c94312c600c401a89531882252a4a1d6f51285258e3b2859727b2643c6b6994323c21ac41a9835f12c600d40198983131e261c3b082a330d6386a4b1c03312c624fc49c89590c7e0a8c6a64e2589d61d8cc05980105a1386e01a80370ec2183270cd55d23a1385e275980a9c2b0b4499582429c2750cc95094349c1f0cc43ce457782be15da706c031006a634a705c5992c6d347e163951a8027004c68f4cd38026334a678c01319e129660098a58941b004c50648218026208250dc01314353826009977e9a1f004c6874e0780264aca390c0130e41380e0099932877b004c1de4e01802649a26ffc013298934560098d149bfb004c9a14df980265e726fbc013222d37d600992a49be3004c96c4def80264b226f6c0132ad937a600997089bcf004cb814175802605d26f2c0132cd5378600995b49bbf004c8ff4ddd802656ba2c3c0130b0d376e00993409bb3004c9ca4dd780264cf26eac0132411374e00990609ba3004c9664dcd80264b3a489c0131225372e00991c09b93004c95e4dc78026470a215c013085536e6009926a9b6f004c933490b8026242a6dac0132429))) (q (ReplayFast.packedGroup 6 0x2ae4c3a808d15b128868a4985922a1284e157806b15cd095e4e5920300d62dbc3b282af0f861a4c90182572a96316212bd20304ae2b249028b7484af480c57d8281042a0f0c28392032a8a217c5ba883930ea095c0598b248a0f480c5098b551442141c50983c30eca1f0c358894d13962bda510ca130eca1f0c349954b179d284e4e59203144a2bec5108a130832141c1e1954510c223049534a259442141c1e187650f861ac44a68af31442141c0df95651425288655b8a1f8eca4ab43e14507855e1d943e186930a0e552c5cd4507855e141c3b287c30d26552c62a450793960abc0358ae714260abc9018a1f15c60abc56d821709d61d7c1da8a3d113e141c2804a1f855e2b52509ca1328c928560e59557065e1e72509c7650f861a4c9b991e1142617543e68b1a94270abc1e187650f861a4c9b980fb2a9631224a6c2a306aa2532508c76523c2282e9b9859e940764ac1da8e1894030abc1e1876526e603ec5c949f3899a131c03e49dd8ebe1d8c62c4985aa0e46aa4b1c4b1094e2ca246ccb65161e12a459142af865a1d943e1869524061e9449f82af11b20bba157c2af08f64d6a49fc32d05d623661f49444911f1a0446c91d090a3010c07b93a687871d941e192fc8c0b0aa41aa8ae2847308e430282a88787258c3b287c30d260d94901806b041e0f0c33d981506510f0e4b1836500d60f0c41dc07500f60a7a25bd06f210e1bfc84a447d879a11f21e1d20300d61d94a32832725fa4f1c1e1804b13b90ca619383c2863b0c9c4a940fb81f6553458d41358d7e4ee207dcaa501f632b40358cd5042633646359205042e55145fb885f050220e4a1e40fb80d6136c55287650f4a03ec15183552a8a217c8fa8839026a32cc35c8cb9240a2fcc9dc88ef195e07342fd9465064e0dc418787d1245e591a09acaa500d6136c07d806b162a2c6c25786d9240a2af435c954510be235c92840fb80d603ec1098c6d18de12bc09a8c67064e0dc49e392b707ce2bf41e6915e826b48145f8806b18da12bca3c883b111e50c4c568c6881f7084c631406ba8ca03ec501828f0c7a24fc18e8a01026a01ac25b8ad915ca105c35f82170f462ee446992a315b501ae07d863d0d920a3c501806b063a17d45008b93172a1af45cb92a3186e234c0468b8a826b03ec31e8a0306522804642831d00d624fc09a885f10a22a9497b87a30d7a4a8c5d38b8d176e105c10c97f4826b03ec31e8a030652280464282a3063a01ac6bc8353051e1b2419b86852a7a04d45548c37154d0c76193876525fa14dc5018a01065235e41a9863d063a12944c286bd141628443af92a3076a340c469955f0e6a27ca508c28f15b5282e31e8a0314020ca46bc8353190a2aa43b082a30d7a4a8c1da88d32abe27ce8fa868f066d26160358a0314020ca41478134896f01ac14796e918910c76501828f0d9235e437394a106521c741bf93031ff6180caab90eb186a44d209acad7190a2a92035ca030c060ca43bc8d79127e01ac1af828f0d921be43d28435063a11ac4c288f91312130c9828c2d168a0e241c6837f1b92555c09a89f300023ae473e8e61151212dc76e80892bb6352c0fa83f5282527ce37397072f466174b4e8027005a089218ec327063a5bd46b685992dd21702428c9f301f50c768a087650f3235e4194828f2942282c5088a030c060a3c07d95571ada166487d87791af20d7c0fa82c9063a21443fe964f02e6424a508c28f29424022505ca0b028205147fc83811fbd282e8998ff1070204fc8544a09a0ce405c0c08f7a940b01ec03b856694075cf4b748b74940335e41af89fbadd22c124f9c6750d9227cca3249f784da4cec35749f386de27ca194cd7906be0d949818b050eca0ca41b286c928ca4bf44f9930306ce2b4a4f9c413064e4a2498c80ef1bde056c187804d141927a6151978093c31b9c54d42a985522f724eec30f1992081433d49d7ac0e27324e9d0e7225a0b247fa49d18b0a05c24e6d4f1217e26ea48ac2af038917462e888bc91c7067c0ce88e3141a15842f3872091c7067c0ce8ddd141a135cad8483789b2135c6d9879d0e2a0e6241ac4f124190c169ea86450e4e2452154d205171e0dc4b7492b70f9e2f5c5ea86a30daa1bc45d482a9173a084c922940728ea0acc5ed83531732518c3ae8513124a239446b883517b20c9cb6f88f12c0e42fc9db80b31f460c147c848358ef21914c07867722f6092c38142a986e24adc5ea96e917ae48141548bd90cee19145c7836722f50aa61b887cf0d3a5bac3d3832705520734184830f0e7e48843cc42a986e21f3c3788ba90daa4adc5ea9205171e0864b7583670166096441b883511c622ec1548bbf0b6e2f24c038bb4939307e496f49bb85560c8417846298c7e519a287c77511c62314a2d86290a1e1e0a109cc01046a084c576432b838a0cacc8b494b8eaa287a49cd44d16a1226e5b58b8309622c6a109c35f24060d7c4e482128787252c1c94213878608d45af8235042613ac5a04213842608d45a0476d876a4e1ca2f421392721db41e1949102be226c2cf893906be08d4a48956f02be2dd435f85f50426474c5c38575117e4bdca33863d0c962e0cabe8a4d260a2cba44dc23511362dd40df8d87163524e611a8ab687870d7c565823516820f0c11a835f24062dd21e1d49106be273439f93bd2afa) (q (ReplayFast.packedGroup 6 0x5ec7b2498b8a3e59ea0dac98b036a05ec7b649cb84da50324c5d067036a3e2a4a6c1ed03f240ba4a1d1a91eaa10dc8c549419ea610dc8c4493b83ea07e4870400387ea000a117c93b045e36ba45cc541117264ea499d46b165d24be36e95469227102427248f592820d644bb48dd82ca49f48fa97ea906f20dc26b84d9122636cc14d839891b71adc46b8883087263f438048a1800a17f4a71489b82b203bc4ef4885800a623a42ec04914b1213691b85c304ce09943e748318366070a3fac69f0d5212723b6c023017d1ac60709633092a5e22007c82310e6003a348c3ed073e11bcb2f83d110f61fd2337c615217d18aea9295a08b1f056c2b341b582fa34ca035c077318d00fe0da8371064e06d49e387650f32481401f806b0f9e1f4434999430baa47e42b3807702b63472197c371073106d60da808d06be00fc193858f0c560cbc5828765156e2dd435c879926b64f1c4a685670c7a0d940ad8ca104fe0e620dac62b011a0d7c1b0803f064e2d041978b0505461e8c3b183530eca1b344a98ab716a22dac5be821709d214e42fb87772fae206c42e8899066e14041b283ad0c42609cae381b506110cbe046835f160a2adc31582a30f461d949d18b410ec6163c193803f0d72085c19785970eca2c6c5a8990d16be10643378b7d12a61e649ad8b750a6e18f4681466f8bee1b5cc02432f842e18ac15187a30eca4e8c5a087630b1e00fc04683530f824f6434d8b1b16a22dd41da84e90bea474446988dd23ea206c41895450eee26a4994836516fa0cbc305462b811a0d84576458f80d62e0a2c6c5970b19141e2fb87770a7213a41e68905114a4902220c0ad01e51076094899102f606047bc432f84fe548218ec21913150abe071807c84af2be40b28b5284631854aab403f807e02341b0835f06a601ac56d8aa915e62cec1518b41240a595c5608b1d06ce63dc9889478826b0384071839881f7012c026830e807f095c09a808d06c22b5c09a808d06c201ac57382af096201ac046836101f6095c09a8765083a47a4197831d076a171c49e90f1230a26ccb9894651e9a157401f82312231107615781350b8e095c046836127b2167cc568aec863b04d4046836115c504d615785c704ae03ec046835300d61d9420e831d23d21104197862b096204d426d8507037e0ed4876450780d60abc2e382570eca02341a980fb083a0c74220832f0c5604d426d84b10a0e1ae48f482170f462c9420b86d91df2461434884ff0fba163a09ad1e90546085cb2b866f23b6057c19d91f5026a2dd2337c5c70b3e355c5ba462b863a0cbc22080fb055e095c0358b11037e18acb2b8b1a8c57171c26d8b07095e43ca283c31d0882107415182af04ae03ec04683530a0e12c42578b11160e353431e863f28d62c4a283c5070fba0abca3285370b95141e18e841d05461d8c07d808d06a62184426954505a206fc5ba920506ce2b22197c08d06c2072caab832f26b511063b2808d06a61074157825700d603ec18e82a3042e2c545b781bf026a517cab291f511b62d6419d888502be64ac8ed8b28863b03ec20e82af0b8e095c046836100d61d943d285fb0d9a4f6418e859f09e262b4419861d304e009c1d688a923b62e0c10b87a30d72171c58d889b16fa2cbc2fb86d723ed1076157825701f602341af806b0eca2bbc57f86c50962107457d831d15fa1b5ca3292fd0a6e18f4337441d837e517c46d888532562bc4b2b8b04855f6574046836115c203ec12b98b9011a2c3c3b183610eca167c5a993d909d62d848f481bf076a1db487785371429095e157876527025bd407d808d06be0d4c0358b6516a62be45b592052cae2b1c12b8b22855f1d949c080fb011a0d7c1a9806b055e10745ac8aff0546085c1e1441d8eca4e04046835f083a2bdc58292052cae2aec6d58af0883b03ec1578765270202341a982a3042e1074902965707862c84562836728f24c44aa2441d81f6085c15782a30eca4e04046835316be0f0e0b2862a86530134102807c855f1d949c080fb011a0d841af835300d62b7c4a18ad515da4814b2b8ab915b2095e140859c81f703ec154808d06be65745518aaf055e095c55642af925e24cc55b92052cae2a7c20e8aa681f702341af80fb1545071e28f830c81f74f64366861b0bf603ec3b1808d06c20d7c1a987650f4a071c9c097ed28ca0c9c97e85370abe19c41578833304e0eb422d8449155a24d42758a1b00fa14041948899153e47d4a394329843e02dc0b9809a855f14dc3b184e70e96147c186830b2b8e0d941b78621075a140444c91f511ea2a7a0e3d3d9038e095ec568ab6838f65742cf40fb811a0d84550408d855e02345509203011a0aa43b291e10a0e165c50082af0f861a549b987a5126a2aa41da80fb02c647a4c018ffd22920b1c1659137038e43c207dc76523c2141c2cb806b28ca0c9c97e832906de47e4a4f839b041e0a7a046c76523c2141c2cb83c30f861ac412b89cb011a03ec4a68af881f7095c04683c30eca1f0c358894d0786141c12b89cb011a1d948f0859726e603ec0df87610f861a4c22083b528be2c1446d986f114231fc57a444193961d943e186932a96320a046c765055e4dcc0468a1f189102364e582570bea1d948f085070b2e0abc3e186b124064dcc5098adb15aa2b843af83b5096228842208aed240a) (ReplayFast.packedGroup 6 0x15941938a05240a47e437c829f293e0cba6a6c4232e3d13de8f68461307e13dc205941e8adb15b48954d338b42267a5edd0c51e7e42948348bdb14b1333e39d87490e8e375a605cccf181529de06c8a7695234adc4ba47dfa0ba40dc37f90508adb43fc313911a869b0c9c1b88974811b02342ea8d330ada0dc41a68395195a2a440ea915921220cd48ba408d8ada15943ef808d0b4d1f7e8fc8d33265a0dc42dc87df0f9e1bcc0624d338bba527a694c265246d2a464b182fd1a5116f666a84b702f62a5c4c886ff20b915b62de8a9102ae15b42b285b30bba59d40908023253e34ca656cc6920d240b40c490bc961f2c3c85d902b031241a22b6ca9102ae1be42de856d195a1754b4a899e9a3b3d147ac86ff1ea132b62de856492eb48144ba4c6998d241fc0c1901a98d305fc9f24a91952216f42ea856498a31e248d649db93b64ada5e5cd1d1fd92a462de85650bba16cc2e38a910df215b4bd58d4d253e48dc1328261004e008c95b97cf32b65e5c6348bc9176e0e2446c8c51161e32b45e581f1221135362b285dd18ce1074b238151005204242b5920527d6079c1bf928a9a7358f4a3a894506c534ce1bf89de904b12444124a918df216f42b685650bba31ac63386f9133e104c54881510a6115b620785db136615b268ed00b0dfe400a68cc17d1f6d32f61c48bfc97b332f46558cbb10fe32fa507c00505ba1e5a4cfd1a9224e1bfc8db45bd807e16f2450c99f17b205f40bd8f668b7b16f42b185610baa17742d986f9141e1e9c68c841d2c8e58f4084947512be0d8c6b788a126b134661578291246d343e5aa8c6398c6336a507c5bd0baa17742d98a0f0a62481446f4a0f8b7a176c2ee83710f9e0e6434e96970f22335425b896318c516f650785bc99f3103c272494d979205ec4a68f3514b2412a2dec5bd109b00fc2d345bd8b7a33e4687884d0b7a0dfc3efc7cf13be1a840a887de9a1f16f467c929d23f24814062878b0df2136c687878d12c62a5a687ccd5096e05f47e14cf98b1e104c1c0838b0f2e1f3c39e86a10b21336e7be81812035318e0be817b1edd2e6e0718054941f61d499645318a62435a4c8cb9b20dd14c62989090883b318c20e8a0f1321199e333807c99ab484c8524cc9a11e05ec82b42d785ae4fda628cbc9145e3142659c74b061932be813818d1f1132b6842817b209d2c3e587907d02f6411a650c4612a1a108c2058a53074212624d5c69b13552456ba594408853118401384292dc90bae177891505d5325e15582ee990b571c9fb8308990737a41774a8980862a2263fc40b2e1d319e03d8c6698db011c021902298d701d4038856a98d3104c33f8c6780ee15aa631c41d202931660d88dac98ab40d40bd906c98a33f7479e90a7219a419486190c90282011c52c496382a2258a620d027216e06248324b0f82fe060c80c4a39828a48c24b1c7a72cf91e2637c878891b32c3c51c478b8df223644b184af160d1e26af895d087cf10141f347238f121c8c3c5401b81e6006a61ec2ab05e130e610b95f4986f06cc0e44c35885612725fbce4102fe31423cdc13f0f352fce3ae851282f300940bc4bd7a74a104c5eb4bf18d9a5df25e4c033006e00c47984bb5838653845e44b8d971a2ed2544c047151128e651c8fd302763f6a5f0c42b09312e3606c8b8c976b2e3406e80d51e7500d6019803500623cba326c40526d5191e32686530c8e36a2500cbb503ea07f487b49df9402277a0bcc02902f12f7634d8cf897b707e40f6909897b33dd40c0901097af19fc33b820b30892f2e06d83fd25bd2efe01b80db177d2ede0218bb693bf2f2c4ef8f71031a40325eac17b030641ea587c13f161d2f3eb86802e979318043a64bbf87ea4b7a3fbc9d50fee530a5dbc047008a40c2427d513109d2ed687281f722792ea6026820100f92e9e7ce906f030e40da5ced0a51f3a060481b4b9ba14a05ec81b40b5816a3edc85e818120912e660a0814322752e5e01995fe863307f418c4b95a026060c83b4abd957a2d9a565c0db159525ce1fa89729473050409f8137203928be51c8a2e972720043f9968a855f01241574a0193be28040c281831ec1291e85690c5148e41a4867814114b12e3e5c791ad07e646525c7c3fd07de46825c6cb8d01a6036c7a14b8d9e72035c8504ab995723dfc0658f3897172e2c5c680d701a23c7a5c6cf3b01963e125c5c0d301b60334792400f87e6003a5aad0691f1a061c8164b4583023e62588cfc303024142587c14502723f5206fc04901be01f2565c0cd1f852af63228d668f0304fc3c04ab981a603347904aa58d6a1d4466d4a9da65e1d64a584a97a10e433c0bd9050952b4edc0794a918cfe23b403e4a8b8c9618fc5f04a8980823da253bc0cf01aa3c7a095c0f7025529d682e81811fa125be023896e86330ffc18c49d98ffa276208ec1412a320472538c1510ad929a60ad968e94b30fd49704a578f4e1ea42df4a5587ea0e7c4b94a518d2a1a942314a4d81fe5452525d1fb000a262a16cc00505b21d32523c047008a426a521ca43221a07cc8724a4383ea07e486f4a41a20207b48874a3983e207f484c4a2fa13a07bc8554a2d858e0b2c8714a298d5e1624bde4a25a9fa0eea50fc145187128560fe982494270acc6fe4a01a01e417c0c08f7293bf277c0c5817f03123d8a4efcbcb02fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c425b44f7891a114c8ed85a10f4a12de6d7839888df32849a442879b0e107428d80a32cda34142de85812d3e1ef472240a38abe1aa49b7841d109a13dc35480a31cd23472051c6a917b6315420e8881014614c45d340a3968a1aa45ed8c55171e283c5e587df026e010c4408435006614345d884b7235a468423780a30fca0a0c14387ed30fd12de5a2841d141e2f2c09b80330dfe07ec8ca94f30fe25a2c29884b698ab14d439e838b0f2d2f6e2908d869763359c7e148818abe33aa354cbb10a461aa486c487b808e1f8402e884310f62f6a3c8c04711011aa637c841d19aa2ec429285230f2233e426d80e50d5239349ad85a68f231be42ae841d19aa20fc5d885250a46283c2868435089a467c3c891b9225231540fd80d9008e2f243ec87e110e6210c8c68bdb873e53dc1e947918a3e04fc5ed8e230f22535a66ac4f71763335420e86f91bfa393c2988a071b62114c5d8848d012212044e783430a6a1cf4c3c4e4f89b6167c2d385b50f5213c43b287bf0a6a539c65084852ed137f666a841d0a62361a66ac6f91bfa33545aace0f1a662d526fec41d0aba1be42de8dfd02f606047be8bb101ca34cc24684e517aa39442298dae9bfb1be480d817d1bfa34cc7b74a0f941e5282298c5810a365a7c3b28e448757147c29283ab1c851076789841c890f1484777441d890e107429884132d4914c620e84871c9e14c473a966d2e6e53340ae89091cdd39d6243841d0a625cdc0a88e0e9cdf50941cc45319c9e121c2988e6bacda4d4a727d1b51c9e107424386f92e6e5f740ae83990a6250948ef858930660cba298c5230a61393e8da86f91a66393a734c0e71a09399679b8f3503123d2a730cffb1fb206247eb4d3389162ec220ec41d133d234636797c0883b121c207856f02b605741cc81510df22ecc8ef94251c1e122c20e480789e247b23fdc8d108c104ae3fd880702552c46a348677040a49c2243c4870a3e39943c6803f1e2a47947309528890f121c73287930732157c0d080e122ea41640c68fcc8b7b16f427bc5231b0d121e243855d1a661ea427891df1cca1e347348b1109ee0cba734d1ed065d3996243899e9a670e0401f84871a661e3478a898b284a14c2731c7a71315145659a851516cd000e06b8002942f1d2c50b48c787de231a725d749216106d60af81b4953b1aec54e450b8d72142a724c6b53205275602089d486930c8c1a44e2d8eee5e0a6fbc1eb295904ae09b812a9ab7054c6804c59884a356a113c6e7044d07fe0ff8c58879f032c1e749e781f6279a24fc755093d0dd61ba8df69a37055c1694c218eaa3082463c0d7118d128606e84a099b3346c2548cd889ef1ea427b84291c91121e78984871993148c8da4a33a27e401c84889a521f1121e51991df0abe4dbc716848b090e14d427a8cc89c5b157c9b78a3323be107471681730f2238fe19f83989c5b10740b98e45067e146c6a04cc9a9263322519c6f909b638b42788e3f084e47b45198e4a9a17427c81981811f2d28ce3d4978f067e28cc6854e4b8f5200fc72590c7007e398615583629c9700141b14e2d8df238a45d88e4b1c9e38b43e84e4f8a462632716c36d1c5935066a090d49c9b0be4ca04e4b8b8246d267ec5c119f931b66348c6c96231d34a738b109c93539c650816e9c8b32840b94de980fa37a44d84e2d82e638b2721c04b0a3e286a720c51b23da170271fd1df1212136a71dc04700823ef271ac7a507d11aa634f86a90945366e3da875b1b3538ce3b386710f2d38b684890d702fa3f32279d60d137a13cc29a4e2ba80a5a4429a4e29881e03bc2714e279ce638f40c08e049c4b1e243e54bb181ca2ec2650c7ab28b12f0ebe08bc30d2e3282636c8d91fc242b48678c6d219600cc0fc80dd07de48ca5c9c0d71725361e8d594fb225123469ec840b1b0e613a304c8d10c1109d6349869b04e9386ea0583509c33081c70b48598066216270bc2eb0395332666490d488ef06ec23b4e0f9bfa4362706c0e5279137f6849817b20b537be20995c10ced377639f830c9bb70d8c1cd408d811a5baa545ca8b055136be4fb8094968b035406b911c95732d148514a7794ee2ae26d6c419007134e62f084da968b2d1481a4c5587f20fcc8bf4bdb827e05147f94bbf91b22f6c4a69071210207e45df4a7598aa428a1d9c3b321651f2e53a90da811b34e4046934b0f9536ae81b8183222934e61bb87cb011a17742d99665016a48149db47cb8aca0234b328d390bba16cc6d586f3276e1f2c05a4dab9a7202342d693510f9d36a613793b69b17000496f8bbf07da3b926bfc0cd01a63caa685cd0b073125d62c0942484ab4adc12a89749adb0ae40174d39940a556c046966506992c46045834102dd258e58890ce865f1e2c8d4408d9a72023419785b30bba176c2ea896318d6319ca60837113be591c0a89671081635b269cc08d065e258cb7a85b30bba1be46bf85630bba0c9c1b8896707322ff469c4d7fa982343a4b1c08d065e176c2ea8461081616cc4b1842918d603046bf4d8788c21b449ec8465084a0f126bfc56b02a20cbc2ee8d0e92c7023419785db0baa11841d68001081635fcb23896300561d9c1e24d7f865e02342ed85d508c2102c2d985dd085248140638d0e99b72a245aa81cf19b624ec919817d07da3f026b6d7a90f9d359e37f8fd0865f) (ReplayFast.packedGroup 6 0x9846ec81570abe054421485a10cba1ea429089152a2211165e48c691cc21114732448182fe45e2222ca2f148d107629180b487a71a8434985a108c90eae11f852300360dfc1c680b4860354cc1b1423f80360dfc1c68a1c80ab1be400d840f137e540c11f805506be0c042da8172860364940b9405580aa006c11f86f9081e0dfc1c68301236a34cc05a43018df2540c4df842308a616843d486a9091a5bf202ac01b02a2103c078856f02a22ea4025837f0712015416bc73f061108fe11f801b06fe0e3437c8e0f1a66277a11fccc90df2006c20789bf06fe0e34a81842308a608fc3d2803f0ade01ac0a8825d13bd08fe37c801b081e26fc8ed85a08037006c16b86f9047e3044207841d107e17ec2fe8601007e0d840e48f1b18362a2a16bc41d00360b5cb4f8f1685af0b5c37c801b047e304420e865d0b4234cc8ed8e2918150b5e00d841d0e8e1d2439d85230c0e168211fc6f9083a006cba5873b0d2a17f46f78a730826305c9a2807d0e9200fc11f9673136216844988362847f1be420e801b2e961cec34a85fd1bde00fc2d386f9083a006cba5873b0d2a17f46f7803f082629cc60b934500fa08fcb8d85a114a2476ca7c423f883a006cba586f90e761a542fe8def007e305c682823f0cba1d1c3a4811105ae2944029c05318150b5e20993450e8220fc6998cce847f1be420e801b2e961cec34a85fd0fbe37ba06fc4b119b1028e883824b049e3e5a00dc41d0036028c0ad9737047e1e34262803f0b4213c4650942f110a037a11fc0a30036056cb9b803f083a028c00d815b2e6e19744408523070206d60da823f0312062c7b7423f9efa063480d41b59f6e41240c3907e834b0a0454e82a881bf26ec1b1401b81be006c735841d01be006c05184130df25cdcbee807702a206942cf85a70b0238ac0da41a581be028c00d973702ba0e6419f86f9082601dc33f81512fba10743678db1284a4d24278842712f614d45d9863108c61844c3c40df8146037c00d973702a216f206fc0a30036104cb9b81512cda10740d280df0b3e0f048ed80270182343a06fc0a30826107400d96110df20694bee861101be5cdc0ae839900ee19fc0a8966d086a139468784491c1e12dc863823f139603141388914834b037c051801b2e6e1be403b81512fba59b420e81a50b3e169c0dac4f10f7a1efc4428620834b1b3c231826d1a1d037e051801b2e6e1be420980770cfe5f74b36841d176633e48ed92710d9e11342d087bd06c25e3205bc39f07da0f4a053c20b05ad006e00d884d0839006e051878d0f26104c20e86f9014e006c22980b70cf606942988db10fda5c343198631036a037a0d2c41d0fbe1be400d855f016e21743ff40b7883a028c3c6801b08a61be43c994f9016e14c46d887ed2e1a12140d281b593160e620d2c20501bf32cc29a40b7883a006c22686f929f2028c10580730f1a13142228453082620fc3c9877923b616843d280df09ee23645e480b681bf149429183ab01be5c5404d40df8902024c1d540b9836a282205bca771c1e22842908cda8037028c3c6855f082602dc00d841d0fbe029c05186f9082602dc33d841d0f1a13143c9855f0ef2383c4c88d0f0a36148406f8c6d017216843d290c7047e170437589da817363448ed83010c7611a4377969d004e031a05bc41d01461e34262820b016e147c05c8e45194226ec9c08362817302dc291851f0172107205bc0a30f1a02dc0d285bdaa46343a0d2c08b0fd902de20e80b71a1e14c450340b7883a028c3c684c5014e16f45c6820504161e4c2af8a971c1e148405b8fe1215a41a484f9097149206922dec0910fd9131668d8e35258909b62119338847f0c0493840b79c1e082c11f820503d201cc2098c69016e1164b4e8027017e030413684b713f902de5db899111b225345df9083210212bc3c8401b8fda022c00d40a781461e3405b86710826157c367841d08b6188463e80a70fda131437b851b110a16842e087a50b7a4832442c7a90b7a058a37bc03f0cbb61942d044c5910a1072237d71f0a421a1a05bc6cf01461974338878d0f26157c209841d0df211bc025851f0a4a0a1c03e8c59016e217426287df1b621fb44c5970d29aa09cc37b47df8a46147c05cc03f03a502de2af804b00fa148c28f801b01e6074c3d28e43017202da237c0a30ce21e342af841d0df21f7c42e8a070a3611bc3ffcc6316a91f7e20e80a3082619743ef896d0d9e19c421a878d0f26157c37c801b09ca31a468789cb0ffe1ea421399470d5e09c437b496d9a3658d46cf87a70f5200ac67e401b8fda024400d47ed9b62539c0b8816f0682058a3efc6cf014619c43c6855f082610743f6844d0fbe18823f6c0a30ce210743f68885a3b61ffe01f85a08fdb1e342af84130a6236c470194e700c203cc05c816f02e20d0449847df90ba131403e804b1c4e281c28d90c70b7b22149fb40b78a3e262c7218833016e024c37b89e6850f148c14344e591b225b486790a51fc242b479f9069205a263c0fc80430fe229643ff90c52c9e261a25bce5502f638f2143ce630fa1028e20e82870df2103c051966d09ca15bc0a8815d17665a9c25b85bd0d521664a1280b48d535a7c50345bd8df20a1c207841d01465a9cb368bb30ade05740a884b709ca1134a3591db0b424e9471244b7881e1394229848d09ee)) (q (ReplayFast.packedGroup 6 0x42e2529c081049a027a528c03328423612524c1ef03f243fa523cd7f01963e32517c4072c9a0ca250cc001075a2942507c5870b21282610481c285e71d2460682f2929b253450444e380f201c42714a09997615246654885910a418c85a81892049030e69680c31905277e4ef89db03123db204fc1f9013d26164c290d88cd719b4335807c9103220450490b48903120486c4a099102418c0c58f8693cf4cec389870d2df9278e868817f22d9277e0c589da8fbf24543ef49db9f6641ec0c39044939f197c5a349cb89325ca424d49bf9bba1e624d3c40d0651263e4e780272d69262e7e3817d211525b68888fa5049a440a344c96d02fe1a224b6d07b030a3dea48ac91512d9261e14b971692db2f5480b470981e21c54384471b8d361a8c38d41178286045a4a6c5410a72330a498d0691f1a062c85e40ab8e1a02aa48ac17f02f64112450d5b909b522168208b949103220483b817d1f5d22060bf81851eed21ee8bc818320b511be2378caf30bd21763ce87990ece5552426cb692dce2aba41fc07728f90f1e1e483c700f659023ffc53916991fb63f68b3c8ff715243f6c54116610eae1d58b888fbf419c0c4902881571c4c05547b3a996478a3c8cb0315d60d5455a46f795fe2e041ac8ab08d5363ac57f46878d6a1ae455a465d9712286455b464795ce2e041ab8afe81d703aca66408783ca0c3a042c087010a23a231dc00529c50c660a483188c431c541cd4611864a0c8c03e4607b03a55222dec35906b62b522bfd16b22ca172485b457387de590a298c5f50f460a8cbd791d089ef1e8c4d344f38a724f2a272c2ab064260a45e044d5a2a642bc2e4914c8987130c86a44c58366081ca2944c3a34e17248d740ab81d602aa233c6990d421c7212ac6e7098609544c440a98d961ab41118bdd08ce135405442998532334225bc69d0d2a270c38b44a381ca278a246c1790186041c5e744858d861212243c413081e1c6a242c2170ae5107620e8c4088df11bc0c181811f6111be82181851ed5107620e818302f641e220ed01502fe410a1e9c6e709450a66209840f0e3d037e1b387b28027076c187400d807e003406f873b07a61e5c02f869d0d4a1d2434a855f0aba107414c871d25960c3400985231abe11ba20ec0df0b423c4a1e9c793187d003606f800d0d3a51dc08f400d81be0034352874707a64a742c596730a461d242fd8363065a60a417843d38b4e037c006855d0e76157c1b1832d07a616d43cb95dd0e92305c67084e305e25c6c52843d386c60cb406f800d0e921cecc32967305e233843cb400d81be32f406f869d0b420d8c755832d1d8607e4aa58001006e143478785230a4217040068e371c623ba4235813b07da5ac464f4255adfa12720ddc049009e126a06fc55d0abe037c12a81bb1b92012cb70428789d64cc212ac03f01be06ec12a837f0abe15741c68485050e477c91b841d23690a1e1bf828723b616d4b8b8a1c850f0dfc00d9237035a287212ac0df0376157c2ae838d06fe121412a80e307a64f2405f873f04460d4212ac1bb050e037c1c6837f0b4235020ddc25503750a661c4837f01f63722149c293053201f2242c2911bb20abc02580b488df13c4c6b44458d9660e2143c5232dc1037e06f825584aa0c9c1b892fd0fa21cfcc5a42558f1a1e4c143837104a90eae5a0823f956e2bb458d8d6316e9037e5a080df06a600fc0dd835d1712157c55b8aed2916249497b83ab0e3e4dbc11f43ab8c7a19a4a338b748377037c96383e906a60eac09a8005065a1e5c334863d16822adc5ba948b124a4bdcbb581bb137510965fd8b74875700fc5c4423f864e56ca09ac03f06c5037e00d8b8280ab3234533401b8036015460685fb0bfa1be41c4838d17fa62f432380df000200dc2fd85fd0df214347448ec91ce262f477d81f7028a022455e84b110f6121c78b40df8df22ff4207856f02a223ca02ac0df026a015400d86f9071a0dfc01f835f075608fc8ef93d9162251ac8da852302e61e24587423f8dea00fcb3687a50f7e08fc29085b5104a35342cf423f8dea08fc2cf842d04ba2a6a11fc42304ba1a1a06fc13501be006c37c803f240a0eaa06fc135047e1094290805500361be401f93d907565f74c6780df2e323904bd540df8df24f64bee87fb01be3142212c1350f4a08fc3df801b071a148c37c803f075610942c0857f04ba343a212c5c1047f46d409a803f2cda1be400d83ab0f4a1efc11f840ba6720972180c30108c90f4e0248b9a865f0f64017426784ce48da06fc0df19b212bc65c4301884a5f9a09ac01b06fe0e3409a85a721ae45d4180852303064162180c5a7236904d600d832f071a015418081350b42435c78a952317860f4ca8684610a46102c529905924ca05ec848413587120dfc09a84230f5216d48ed971701220a4437a825d09321b3c41087ed0abe1dc2180c32f00360dfc1c68055060210a67e690d7030a45d2180c42308de006c37c85a10f5213c42da91db1536126cb8c84690a4a13cc180834112be0eaa180c01b06fe1be418083ab907601ac2b7432f875601542d3832e8757006c1bf838d071201541d5813508521014209840b090a148c9cf929f246e530401182612c6a1112242c01b2742530432e84608853006c02a8389071a0dfc1d5962b026a012437c929f274248dca60826d04ce) (q (ReplayFast.packedGroup 6 0x33c404d80e3181e654c06241f38d4e1d2406e82dd2cce0df20e9ca190be216942c08a1900a6048c34e85fb0d2a17f438e867703e500260048c710223581c47980dd82461a742fd86950bfa1c7433b8d24801317c4091869d0bf61a542fe81d300125c6438e8677182206b49a440098d4e1d240048c0d07120bc470e4053981a1d241c482f11c49002621a8e291c56171c0918001075a1a742fd86950bfa1c7433b8c1116fe3c2c16d805305fe002406e804514da2a1474d40dd824617f42fd869d0d2a1c7433b8c1101ba000401b805d112e12f477d40538e8e1d24088805283a717c42d285ad023d048e2ff92cb0bfe018c00e81d307160cb4775893d024628122ffc5ff03a6199c2f38d088ccf17fc0e9873b0f2a226c3cc45ff9bde074c39d866714e637bc4b585ff0cce251c0e9496b9bde074c39d866712d629ce005879692d737bc0e985e30cce251e0ad869d0d2a1cec3cb871d182e0682333c1d3071e25aa2ffc1d30bba3c3a231c0010bf62b8c56d83b515ad074e19392cb128e0c9c0e985ff08c63c4a2ffc749181a0bb2231c9470e760c9c3cb820f19622ff434a8def00020eb435285fd0bfe52f453995bf08c6334c333995b19165c644ec4a7394e61cec0e986950f86169a539c9470e760c9c3cb8def08262ff42b18dc880ab00041d685fb0bfa307402a4239800217ec76a8f1b1bc608e47444a059daa38841658e8892d71e4c63d8c112c3a00041d685fb183a2dba0f9cc1103e5251e61581d312d637ba480c13f25bd074e0e98f1283e700042fd8b3b16de0ed458a41d39bde003439d81d302ae31c470881f2801b156400641f38ace104c3cb41d38e760c9c0f98e030e760c9c3cb8ce1064e37bc0f985e1128e00343a482f1007e0e6450285e10d3a1d1c48085a70b42074c6fa8362940b0c9c1cc803f1bde07cc2f08947001a25d420785e100020eb467d91f90b4e38bcc2e9682928f1cec3cb8def001a17ec2fe8a0517fd07ce193873b0f2e37bc19384131c6229cc0f98001075a1a9434a971908c6251c01f8001075a1a9434a9719314d251e5fe8def000217ec2b189471b9107ce6f7869d0bf61a542fe871d17fe07cc0068a0483e737bc193869d0d2a1c7460180dd1c6207cc6c54e318d3a17ec34a85fd181a082c38e8bfe94e70c9c6f78a730bfa17fc708800d32b6322c4ec4e2f8e82159c4808151199d389635387491c3b0d8c1bf835093b300047388efb1d1238847298ec903ea2764b274e119bde37ce2ea8f1694e70c9c6f784130d3a1a5438e81f301ba29cc7128327180637bc6c5c5fd0bfe171c2ac85d532b6352c00080371cda3b1470e81411b1535fe00083ad0bf635fa645cdf319ca352a5dac74905e2322c72e42db8e8e1d042fd873b04120b6c5da4dcf8112396c06a8dce81bb022473380dd1cb5251e4ae894f076a251a66accd5000137f672f8e4702f638ba5f7ce5703d63962327cecf1da2193c70841f39bfa2fbc0f98e789be7011c0208df29c5700041fa83f71de138a6b0b9618991700041d68c8a86fb0df41b14e25801a159a701ccb10f2d33ce34a873b19e537f65f78ea09bdf1cec9684ddd9d2e07ac741437d86fa0d426cfc31f12b135fe60e8c1b0551121e34e8695090d29e634e869514f21c626b3c06700ca14fa6b1c69d0d2a1c641cc8a7994f21c726afc63b0a4e488a248c4910dce122cb7e871c9a9b45a42e491709a871c2ccbe4d338916136a538c13b028a40b252bca5714e1348e363974e890f148c2434a498f52486a520ca49148124c6498818502fe3df268ecfd703023d7a67ec0ed053d33e6363977c94e316fc93985c2890f121c5384b8d971a0c2a67ad8230f8133ae0a68cca99b7115426d4cd98e3e542c38e4cd587da0fdc7734cbb809659ec0978cba99a3617421191d504a9332e0998029021251b2664d66d1a0932f68fd94a1296d32ee335877099735bc46da879c948f35fc5238f3e996704ec6aa40a38146445487f82511f3932be34d931299431b9c513871c991b18d45a348bb91764d5a62ccc5922a90cbe3d5986c837706ec197849a98fb1184bd495232f6928be1fd83ef232d28b609c8d54930328bc31a8980885f17f421746678abe157403e46658cca199a162ca2d1fc60b147f7445d81d21172636c1bf0d7e090a5dcc2170f462ee2631c565234922e625788b898b3453c2e490b08ba317449914c559b920e4a304c6b30c1103aea6680eb18d617c2628c5f70dbe0f2a620c56b0be130fe01683e497c327cc5f04bdda9de348a5edc6c324212f5626886cb08c9090635c8281042a09025e7d4452a6614dcc294bcb8bea33d2346c7250d192f0e3a8878287230c7c1c88959192e081cb039811061d2efe2748bbe97830734a78468d8e621cac399868d0af12efe3d182a30ec647f25dbc63d17f5279603e8dc913c92ec6a2283e9249d0afe46287570d66192c15f8d4297370d8c1ca49d793ae54ca47bc8f72f6d089ec2e91d5044d2e561408aa483ff07fc1784b8f807e1452504c6bf037e4c144c4863d04fe4c5ca33403d8cd200f4504879c971b080c1884b558c96519a346c7a30d192c463228aa4961f13a4a744abdac0e0bc254ec7512b02523a545c1570c9929de95789291a75299e213962c8573088415c81b88fef01043fb49158d321a8438b445d88ba5be23efc7df122a) (ReplayFast.packedGroup 6 0x16bc1b48cad025224e45c3417580ae2d042ca8369064e23c4bc3879d0c7230042ca81750d4b2adc36186a48d4f000436585c519a21b9c22e89888d4b2cbc32e8cdc8d3b14f490283710d2b220446f88848d131654333c3770ccd17fe3a885fe8afb0dc4a22857c8ccf5e1c1598377175e4814a3a92b7121a2e3441f81e68c9f4814a3b947506ee0acc375975d121a080c3274191879a0642327cb470f3918e6c6f89ce8c031b2cad445ffa2c236322bec36312cd05d60ba8767064e23c41b4879d07321004bc3887924561dba0bad6cf041d015e0ba80570b4a5a442be97f116a115f65c48b410eb62c6c1d6857d0bfe2e1a195d23d065650e22ffd8911b1d17f635a86c11629124600086e70d361ab4248456f800215ba24ec027005a10c44854491892212722fdc1072af604ca2dec42d2fc115f6193885c8adf354cbf7437586ba34b202bc05702eb5ba40ba40578b4a0dd42d2817516a217c458d8b410f52160402b8b870a7a434c84691a502fa25047c08fc880af4be45ba8b1b17122d0402b9445064e311c5db879c80af2d0402b823e8a970e641cb831f06c514fe2de8aa306ae2a82298c8f1064e0da494d879d083e273a02bc00106ba24fca8e805682c31dcc32288f702c112f6080949286f30de4abe44b7a46e102e00080e308150496b038127024a57a4038802309f230cc06080b8890f1b5c63942f3a84643420bac5a505e62e0c0ba85a505e617c42d485ab170e2d4458d8b41165e14f425491a488c701146c68a86879f1a842198ded0c710df6216981e82eb35c42d2817506eb16a42f8434fa4aa5f6a0bac1750c7a169417982da865748fc3ad875116790bce2d685f085c30b84344906703163e2a170c68921710b7618f8c9685b72e1c5c48b51163609e664e8b4082eb05d42f84239800259ea115c0012fdd083e00091e482eb16942d6817483e748fc4ca875b15b505d6193863d0b4a15f43d481d312be05d20e9c73f0f3105d65c48b1b16821dec5ba403787ea00da0a9c3651261048e2608c7c823f057c4ef4111941e4a1206ec7610a61026e4718836808301041e7408987de152a030c03314b1017e3ad873680af0cac0e4405589f20dd2029c76b17ad013e0fa89a4806f10dc06b968d112212f2000cf130002018c01b8061009e178c0d040378002018c0338123006e15bc027c00119fe048c6b3804f009617ec2fe895112e225744b086411a7d00de09180011ace013c026804b0e8e17f401b889500a6178471c8a3680a7000401b8747112a018c0338123188100de2eb81230002359c2ea8067096e00dc608804f009a303402a403799fe048c6b3804f009617ec2fe8a3f14de29f466f8d3e80033c5c01b8001013633b40448c0d04710026078805e800300dc00481230112014c1c4809b19ee30340918001075a17ec7858c1d16e1014e029811f00ad017e207817480af022404d8057006e33b43a080dd07120a6c14b805f02221fe40a89751199d044609180010bfa3c2c5bc8b3d1c4213fc74c4053806e0024b4f80528137048c2ff8089806e048c3a485fb0bfa19dc0448387071e017c1844089806e048c6588c790012575c0918514806f00dc044815300124dbc04d803701120024091811124f65842088c6950d3a1c640918c1116fe3c2c1708d5b1afd026e01b80890012048c2fe85fb0cee054c34e869526de1c72044c09b0112048c2fd85fd0cee29e41cd409b806e0444091869d0d4a1a9c34a871d1ac625d467681d319e2357404d41d3824629e460f80888223048c2fd85fd0cee022201bc0370113048c34e86950e3257ca01bc123006e104c29f8205001217f42fd8677090e0b8ca5f40378d2a1a7404480090d2a048c34e85fb0bfa19dc38e8a9300ae33b4a17803681131c6404440379b9e048c2fe85fb0cee38a434e86950e3a2a4c10581e904f21be4000803719aa352c7588c1b25dd002600485d71e2d037609195f2801337cc0044089824600041d68c5f2a0262f2004c00901ba1a5439d80890f85037600480dd19e6044206ec0090d2a1cec3e185f10b36037408fc35f2691037634a873b0f860df4606836107120dfc2318bf717690026004869d0bb21f3408f408987160e3406e400983a6022400481f323f608ac6068d9e83e728641be8c0d05e6281423141d3811228642f881f3011200243538749069e37f410781d311e61a9c3a4834f1bfa074c17082dd0471074e091869d0bf61a542fe871d0cee074a107c749011217c450c87470e821cec6eb837d0b4a33942d58d29062102260449607041d08ae8fd831f01b9083e044928d2a46302a044c5c705b608ac7148e2b024617ec300837d2e9e193c4e184071916276409189c300f2083c17f80888c9f048c2ffc69d0d2a34d2044c0e90bf61804ba781230d3a1a542fe86771b6a1be46459523312a10d42ff80891cce03446f545ff8bfe2fbc0cd881910ee12f46ee45ff800200dc02e92df112e12f4733437d8246000434e85fb0d2a17f438e86772ba630447848e1f09fe2cea16dc00905b617c42c086a723c605ca16dc0090d4e1d241a781230d3a1a5416d88f31a6a0b7609185fd0bf619dc3a486950c020e0c9448b8c85b7048c34e85fb0d2a17f438e86770c9e074e60886f6801317c40048a1903a607ce2c085a483a700240e981f3071217c447986a50d4e)))) (q (q (ReplayFast.packedGroup 6 0x89c2ca81c501d612cc1788a06838b0544a3e81330ad600a40118413122a242a075c23f2f9e24846338c6b0f5a171c0e280eb05e22784b3c848f0d5e0dfc1b1838924451abe72582dd0a7d123e38f88f715725a5c46c903903f2123c15e8362891f2a245c58bc92c86214c24742f1a792261c60996970e3d07163d487ad01721f7c1b780c5017e1b9c2168c33004a0254464874b0d8e18440e282f106c614fc839903d02f642c2113cc6b0bc217542d28227118602e40b983690d5e5714b8c88fc918731ac0a881332d42230a113d8df2c2603146169573044d24863d483e891fb057446148f78e3e5a5c1cd48c38bc25d4c2b5846908265692357c71f0d1b5a5c2be42f385e6383a16dc31d0ac2158c193868f0baa5bac2ac85e10f5a1abc16d8ad3160a2d7c1b38921156d0b6e16d831d0baa5bac2b085630f5a17842ac86af17061eb43d4868d06ca1ad4193868f2dd62b4c58292a915da001431d8995128e160c55b837f050229d2357c3270f560da4b7088f10732251ca3e813317521d9c704925f005603a4b0689ab0b491a36193868d17351a3e6ec8bba8bfb656c4e542db863a158c2fe865f05b6158439042db8bc2136426b82da8d1b00144a395328bfb0c742f085610ac63724390879307320e6c96388f726320da435785fd055626ec305c743061917f63d68362885710ac6ac802e81bb0ed406e45b38dc22f2a24ec6ed281255e41ef949709ea10aa22ac1650eb60a8c1ab87b100722474347944885830b0449143c18d6e1b14558431d81360f0422a96e90323166c2cb819115ee2d6458687a326c24814aad82df1642182c5ab831d168506462cd849d16124d84902955b05be2c1c3058b1303222c2a24ec49d0b660594c2b88c3255e145c902860b04320d9c47e938d0e52491c57345b395fe4d849028af112ca182a24ec41916762bcc35b81650a2e2b6c1518aa906aa1a3461c86d70db22ce4aa98b1c8783026c2cb8b5f01360f0422a859b051e2c140b28b1b16822bb455b82a306aa640222ac21301350f0604d859b0b2e084c01f8b1b170e2d7c5c18b41160a0594c2b97a711862dd49579203313e0d4c5769471156d0e4618f89e68137015c04d85d72dd5026e04d8b8885e74f24503423faf8a127204dc057047e026c26885a50bae0bcc24e827085e7015c11f809b09a216942eb83912f8a09c627884cb09ae55ec29783e3025e16ca04dc0570bae08fc265809b08aa1ea426884d709b20bcc24e83c116a22d045c38b1b0a7a422c868918713c6262c1da937704e225143638b7485e7015c2eb823f0136132c4578b5116822cbc5c3853d30c60bcc56987bb182512ce6f0925e88ab11545af409ba88a08fc02b84d709b236cc3ce809b0c420da41b14255a6ee09c449e423f88aa095411f42db9b661e7211fc23f00ae175c2d28895197a55ecb4893df168108fe22a82550bfa171c11f832b124a248c44188d7113a23144bc8b1b12fa2d445c18b4105b62e1c29e97a10caa194cbe990d3028212cc96f423f9682511419387990ece08fa457c0e5273d15f671f839a89a7301c457445580ae175c2e3857d086a1304269845521b246cc7ab814701a6066c40a87ef01425afc03f80c11f9d00060008a4893cf00046af49df800232ea4ecc0011a85270e0008a56937b0004c21432f80020cba4d2c00126351176000845c932b00045d848a1800222824c1c00113cd0b6600082d881570004055463b800218ea4b5c0012ed11236000848c92cf00047224947800259f24a2c0011b5d2096000882492830004525493f800228a249ec00113ed18ae000862a906b000441a4939800228c2498c00113f1243600089f491ef000468d48f3800227f2454c0011b2d2296000996689470004251489b800222a244bc0012d8922560008c0887d300041f4489180025e8a440c0012df921de0008a1a82c700040b1483f80024a0241bc0012e191dbe00096fa8e9b0004b83474980023482047c001011d0976000825c8e8f0004a7342f780020bda169c00105a51d0600095b88e770004a9247378002535238cc00129291bde00089448dd70004a9546af800254b2352c0012a511a7600094de812b000404a4689800248ba333c0010d5d191e000874c8b6707746f8457d8ae216921c8c4d909ae05d615983690c220e64184830b025e2ea202bc0570b2a05d459982550be216cc2d88b430cce05cc902857d06e21a5429e8b5a84ab16545af417580ae16540ba8255167e17c42d985b1165a2d3c99188bd114e199c0b9857d170a14f4a26812906e2221212ac17500ae16542f885b30b621a240b982550d4a1a749918da111821ad4493881106a64814b74955b06e20e4432346a5963a2cc459e84ed0ea2567435a96e916751a7658f869d165509562be8175971205d402b8255168217c43ad8b050d4a16bc59793231182249c27e8ab68d4b2c145c3859516a214f49c7425582ea015c2f88b410d4a2e0c963898316ea1aec375859504a91a9635a86a516a21baea2285af188e1a9e66e8b2e8d4b1ad4582875b02ca577c4609445124e311c3d8417582ea2e2231ccab723b22bb20bac057168217c43d5859502ea18e412a85af18021a9212ac0010d96171435384232e0e1b9c4c482552ae611744de89aa8c731d6c0d693ab247e1ad4452891d1b4249f4a30815f165e) (ReplayFast.packedGroup 6 0x175405c42d389a21b2cbd48891324503a64bb895112c225744a789490eb217f2053c01f2dea134403186750662015c2ac969700e24b1c169878d01d219a44a3839b2dc2049485f80a70619015e02b85f286635bd46ea8dd300ad018e47180633246007c33484d1004203ec2f1969d2f5103ee193803c80c7007c339867500c6374419885592d2e0e1c07d4331aac2018e00f878d0f1e238c01ec04b009a26fa00fc4d131b6245400f8bd500c6238c01e406380c601940338c80807b636c2688915003e2f542f985630ac200f40328c80807b636c268801f0be6158448a8bd50d96117c0748dd3040e5c941e2802726a9007e01e879d09a20cc400f403d89a21b2c38b98db0ac61584390829b00423204234973d0789007ec6d86cb0e2e1bbcb7a879d00ae08340338021003e32041968469007a0f12377c38f27311abe37987ce8d3f60b464a464f8dea1bbc91641c78c760aac0e345eb863a17b222ec45d2f55167681089468afb1e7c5ed409b8bb2175404d423d8d864ebc9d4823c8af70014509855e8af3012c975456b8b02259a2afc35d23c5145e046944489df0034a2244ed8dae2c4225fc17b0ad107fe25f83712a9652a4155831f2cea07fa247c31d0be511de52f9289267620fa1e1c31d0bd509660898c9683270234327418f88361b84059947304320d9c0b2859d031e217c430857b01b220e4446880f09de0964c6c9431032607b41f78a2c8667085c1e1424986ce2c120c8cdf11b921c720b0d55b02c2064412498ad16ad092690283330abd06460b081912a9a2c9a0c8c1612dd22ddc046803f16f209245ab8b4911722d8c23b8b6d083613b43ba855f046a06440b2990f0af22b9427b88bc88ef05844b093d90afa0c72124c46b16ee02345a498c116c612bc2a0891b234a2db4c5084da82c3157cb7482350bee15ac23b877302c2145c9028ae70d5214fc1248b4b16760d9c5df4249add2552c3788b29240a14fcc568b59091e1b140d4416188ee157c2b586b902c2481429f8281240a14fcb2b85f705be62b4124869f03522d4a34fc70706662cca124c3331641058623b86450dae15ac2af87a302c2145caa592050de214fc58f8ad90eae0a8c285850f11f505862b592050a7e0a04235808d08ee1ae41248d5102c109262b592050a7e0a04aa586932dd60dc423b86450abe5ba411a803f0e0e14540c893d90f8e19dc12485f3071a4492124c53f2ea2092223bc55f0ad617dc3d196e9007e2dfc35c85172a96481457486f10a7e0a8c1aa8b2b0d3e2d343bb8b3d0ec613a42fe89070c7a1e24416847724a51a7e01f954b0de22cac902869f0a7d15ae01f856b15651a7ec5681a916b517f62fb8777161e240a2b5d6e9156215ac2af457d8bb25baa2b5c7a30a2e5bacaa5920515421bc43ab82a3154e15ac55585b706662ab22b5c7730bee639c470890509d22aa22afc23515fa08d457981d515465ba457f803f1602552c90286930de214fc3e08af105021c1c0c88514891f00fc3d08b7f162a0594a9f8b3b15ce1d542759461054622f41b8945b256e2dda199c53f066615c40b9836702ca123a1e1c2a306aa0f0a2aec8c10fba22acaef85cd02f64a3a29fc53f15a5152e2ae800d0abe315229fc481158e14fcc3a8abf2dd22b34257854b0ad62b0c046857d09b646942408ac70a8200fc567457d8ad62b0c2a596e9159a14fcc3a8abf09022b1c2cc959727b22b3c48d8ac88ad762b429f454b8a7e61d455f8481158e5ba456684af2afa550449b8ad115823294ca88ac30a6e16dc6ce9403235608fc13d453fadd212045608ac5159a4cb42408ac72a82595c55f84e126da2b3c01f8ad089031204562995715a512062408acd2dd22b4a240cabb107a12041ac8a9e891f0dc483f4481907a1ad4240836515a65f3455f8cdd1581120641e848115862aecaa0848f123a144a247c4ed11b9120616f8ad2889f0e3c05a444396a21dd45c34441a3b24bcc5aa4413800a0cb4a2287970abe2832192c53f0f21071622784430ccd03ce07580f3063a05d62ab855b1b9103ce18e87ad05b603ac0e283250bc232bc2ab85d501e61654c9186e308260acc1b481752f0e497c5c69265276e041cca5802e8827648c34f87ad02e6152c707851f05fa18ec6ed4125873630f41b140f388ce1eb42d284f10b264edc079844102e903ce3d685a5112a04943d685a508ce13c42c988950f521c7c1b180ad0d5e0e5c07989de864b178423385570baa26246e094090b4a104c47f41c598260a5c19183251be24a240e2871f298e0c72209c6e712f6351c66c807327910bc63a8959084db60b458240eb81d65bac113c5d50639088e2409092838b0a5c944836f03ca09d2075c31d0bc2175416d81c501d612ccb2e85850b06281c259836918d64f2411190dd0c225e14130857c81d70b6c18e81c50bc2175411f80eb2cba281c111cc6b01224f249cf8dff06de51fccad85bc81d70b6c18e80eb038a31ac2f085d51c1e05444dc81330ad600a401184f90826242cc7886a126724fa448788e716522cac3228b26838b31ac2f085d50f5a16940e282232cba4994503826d27924e7c4db85fc84470da492f929b05c2088c05f41c58f5a169463585e10baa05cc7078151137204cc2b581c513da243c59741c5804609b43b680c10dea2322075c31d0bc2175416d87ad18d6)) (q (ReplayFast.packedGroup 6 0x5dc5d3906f031244541c2910f027644a407080431d6a49ec1c08c871a0a548c08591131fda44847a2911d168a0b1c4d180330632020c1fd8801225629443f9893b2d1a44640d0cc97046105de894912702ee001c852803d014a16049a4969f0b3e0d7c11a803f26e616fc664847882ef449c00390a5007a40dc4cb8f9d031a44541b4934882bb208431b414f8c62124ca7f41398ad61ef4b4f411b880e323431a8c3e8217122c251403d814a053401e936f223903a6006858e807b053405281a101d20e0488a803d20de03840c58f9c81d300f48378a4d1fda0654889810b11aa443c6c2880310ae03a2085c03d20de444c88a83350726523417c814d1d6a075444b9128807b02946ca80e11f3a00f488782fd05fe482c87f827304a214fa01ec14d014a34047a28d9501c250bc06b8d13149a3fb4893803d06d24d24894403d86260ba40198eb522525994085912121c224ec1fd803c8217279c64240e982820d4c18982c70726046c18b40c388220ca2060c817062a1eba053c1fd12dd0296053800721490216228969280df120c9f94007a24e06540608b9d02ee030481b819513222e7489481f11fda03dc6d589752226160406181c92e4644740858091027205ec02180e91d663abc037912b0e3e053c96f87e5252264bc3f88801000e0af416590e1041202140bc81c2810b0af40d684b10df61bf405280a1010a0d6c45f81cb28c2480c1b68d9880df030481b819513222e7489481f11fda03dc6d589752226030cb91911d03d60574890993f00de0af4165823121c105760ae85d50f265cda0f8c581097907ae061819501822e744c8903722525c8c88e8091027203a407b94e50ffa20540cd85c70b9244840ae87930c9a61f488d96812231053e0f882fb21fd030e0608195173a07240a7910f032a03044c88b9d039240dc8949723223a042c04881390092010c6d580e90b92448489396730b0225d47f680c32226268c40094eb25224384ae38a40839300c40bbd5231e89053e0609037225206545ce8991012204e4074819b102621cc8879723223a042c0218a1f21c2205c0248dab1d6a4b7c50a81e9148244ac0d8826f1b520bd40f38c8d08d6188c88d874707a20e74017410b87f60fbc1fa91212236446407dc4950a424fca060d129039203ec89080c10a56446c1f8804701d2042c83796071fda053c2e49127223a5c8c7ce8185222a0bf44ba910f22260b1c08d8033172e152451c414f81f64484060850d0a56446cb038fed006607241f88047009603a40ca814f0fce154c0bb8d908393036c06980cd223a3d14af08f9c829f03042938eb5029e443c52081fd127644ac17a873682ef0c74893414f9d6a24c417f800521fe07ac0f890e12256184cad5410b81f60304295911b0a4e143475a817f222a0bf408d810b1fda04fe31d91fa821705f47ce912107e2011c75a8113224e042c0cc85c9027e1e6a085d12107e2449c07c811301d23ad4b1f810b027f64fc063911c82370c1c520410b81b600cc1f896b6818f122c2eb8409094503060638eb5026601e4060911d0216122c25185d7224d042e07d9121018244740859675018e04cc0a7910f1fda00cc07482e91f3a03340be818520de44541838a412c86449c16389752225042e1fb83f12232446c1d094ce818359d40638133029e03ec89080e90b920fec08d8027005a03041748f9d030a44541838a410215030689083fb0b92036c0a7910f2cea3fb4019807100ee01e40748eb5017e03042358495223646f4023813f04d623cc08581fd127644ac17a860f0b3a19f209fd11b008e46f4122912107f601dc03c90ff14821f8c86088290df2075c6a4856d21c2288c33f86150c1e5114c13411b818e04cc038804b023644540bf818520de3e74048972b27926564017411b81f644841fd85c9018e04cc0a7967501d20c1c87f8a41008a042e06d8fed00664b7a063c0fb2242012c0ca810720de05f40bf8f9d222a031c245911d0b920bf424780ff00563ad439d8b350a2a64fc3b3969d0f39031e083906f02fa3e740ca80ff1fda042c08480f5004600ac07d912100963ad406080c700ea039488e85c907f6046c286963f224e64fc18e83c512be145208dc04b240a123c2e140fb81d23ad40a880fb023644a488a910f2cca591c291963d20de00a4011810901fe0c1c31d817d1fda29047ce813f018e48142e185d5224d04fe0198eb50916125488e911b14562004b2790e1038607244af8c668273032406d80c10916447208dc0fb05fa445207dc17f20de599489440e99d6a051c0a28139027e448488790371fda03fcb3a82f905aa147c32340a7a2521764893406381ee53ac164811a807b0b2443e40218dd237c4149871c803f067c0ce807c803b00f400e8021003e19a4b7a806315060b6c5c4403d803a008400f86730cd2134436596f5250e00f402b85d9060100f63728021003e19a46978a82803b0c9c00e8021003e19a401e85e315050076026804b0042007c33496f5003a00f41868a830ab20acc2ca8c93014d007626888f9003e4b1c3c985f30be2165400e85b112fd029e47c804d0096007c334863d09a21804b7a830d054203a2010c0a702ee03ea00ec78f003a008427d82f7260617120bbc0a7009a007401080490096018c00f8669258e1564b4b960d061a12ec159817705a6) (q (ReplayFast.packedGroup 6 0x14c9ec97db0a1631fc2ea8af10a7e1bd41ec412d825a0b7c5be412d8a6e24aa074c2df1681039624e98e481870f7c22f40bd8d461a6c0728094806b5b84478832706d20acc3d58035017a030c1cc82010de61e74b79970b09f61c544af81e51445030e077814d018635c420785e701d102f601a88f1064e0da48e983932e16080425e4035864e0da409680bd033e03b41c9803d064e0da409680bd01da0e4c1a988f1033e0b4cae396e10f56039c07080c90272053401f877905661e74b79895f182a10044db813102ba00d41a884bb0b4e26ac1d681ad0f3a18f407681a5000d00d6b038035052a290c71d91a9145e077a0d2c53f034a098a0aec5fb0be104c6193879d11e204e405e87ab05665bcc4af8c150c66078c1b492b7025a26dc200803f033e5b8407680e10b4204c44f8849b224614fc5948281154d04c62e089af026219fa05ec1392dc204b40a688f1064e1de415987ab1802581cae3815d277a4a6c0ed838d2daa3654689807d006a133c286933307d61e7465c895f0802269c18085af273e290c71d81e7017a077a0f3cfeb221a0c6c88f41dfa27e401c5cc923282bb23c41938c012b8e5b8409c812d029a0da415998ab0726057403d82051c6635c40068d130ace0d4470d85e30bba5434c278d8704d5057609c96e1025a0534478832706d20acc3d581df06a2107c35181e70cca05746b841df829a365468984cf26661e743cc895f080219946a9947a82730c9c1b496e1025a0acc0ef8d130a965bb499988f12e7a42fc1ea864d2dd2053401f8d95285e49ec14e80e10b1e0e4c29489cf28f60a4c09c85fb13c228d2149c4672b7a0eaa0efc35106960e34657412dadc223c41938369072a0e64100812d03be35c4006829318260a7441088a319950a4e0ef8369064e0e546b8800d025a5b844c988f12b8e00fc14983430baa0b6c93b8b88868747eca3e8a0114650a4e1b48327072a077c6b8800d11e20e6410096e123f20a7cb2e929a83bf04b41938369072a5b843d581df001a1bac099426b96de2b9c5588b3b1aae2c52131cab516e62e045d58aea83bf0c9c1b4839911e204b413596e1072a080401f82b30f565bcc02b895f08020a4c4d3829f2536098c0ef810726a60a5423086d3106e0cbc017848f24c90a562d0969f0bf50a4e3d582b3064e5bcc4af88f106d20e64096826b080221e431e96e113260e541a9803f052a14c402b834302a60a4a298c7ab05665bcc4af80572de60d4ca3e852d027229141a1c53f16c22b845578bab16c909ae14e8600825b23c41938369073208041ca96e1007e1eac03c807102a204bc810812d0f3a015c3b3867b2dd214c460996ed0e161c441a1971728f609ac4e185851a8119ee100829f03ca19ea379c1510c6d12f66b88327081e12f41ca46efaf2e597427c98f0824724b409146c180ce511204bc5650985005600a809688d300542344301802a0c020bac01502e9089e00a82268bd700542f54057802a015a00fc015003d15ee00a857a878700541e14021802a008204dc015013503ce00a80f28a9700542a54413802a104a215c01508551a3e00a868e847f005411f4271802a09c216dc01505b5064600a81908967005425940eb802a03aa18ec0150639002600a80088cff005461a4665802a199233ec01513c919ae00a866a822300540884611802a1842246c015091919d600a8de88ce700546414669802a27ca326c01511c5142600a85088c6f00543fc400b802a002a300c015141917f600a88768be30054704458f802a1c822c3c0151c0d0ef600a83bc8af30054700456d802a345202ac01500a915ae00a8df08aa700546f34549802a379227dc0151bbd13d600a858689cb00546ec44cf802a374a25ec0151b9912ee00a8dca893b00546e44493802a371a247c0151b71121e00a8db688e30054485402f802a00ba03ec01500f90b268b685c922cd091e00288350b4107462a087750ab906ae3a886b5247a248c462892511ae23942fb86d70c8a363449587732f6e60241ec82c90e02052420a973311d2208c12381ab03a10f6636b8645090e5634380434da9521d0c55e4315831a405a13ec5dd0bc646d2033c3e905dd019635e8314809b0854628404b88e25dea024c6cf307d005600a897702c225fa00ac97f002a5ba44b44015809625c447689610dae1eb40268049002a24dc1b986f304e609f449a827f043a23d4588401580ca23b437c8067009619fc4b889610c8a013402483710029012e476804b00ca0d321e9d3690f69088636c98f4812f476c0b6816b085a16d43d486e70d8e199c454809704420f642158e0d07a511e627887a912bd11a60868d6d02dd117ea359271040a1bb4c0a9499105607c427a855b17c110bea359271040a15e409789f309390f4610b835914ee0cda1e2cd910ffd0cd63b1982e866314e48d1431589d610649e7430d885a351c373888126410c062ec822685f32504b3a42f7828a03644e442d581c203b426786e700e601d466c83df13590b4e406975523d505d60ba855b0aae1c84c7185e125ad0b260fc81fd0e050a4e6a690bc811f42f468c907e80db023c036426b865e25aa11ac59d09c908264dd9445258e0fa20f8d279085d07ae3608dac8393185451d82d882ef289408c40a587f605243f1403dacda00348fc4007800e429401e9037014a) (ReplayFast.packedGroup 6 0x2d040748143024a2d041da86bd083203cc07487611332266c0968c4717d61ec407581ea825b04945d080e901e62d0409687a102e200fc5f441718d7a18f4325864117ca2f8c36486e329de4c244238b91175a129410c85b2825b18f40a18bd3025a0f845d6817528d605c4613417589e62f120b8c7650c7a51ac5f1863f17ca35e40068794828706fcab2412d977a50745f540eb924a248c97b8883113a517c21f96ff01d606f404183fd01ae4b8a092c60304260eaa079cb1b0ba62d02074c0e9189103ae27583b51936050c28040e98d7a313c1da8419138227142fa91cd0ba64f2cab288bf117a230431e81f707fe220c44e89270872521464d84a501ae050c3f0881f01d20f2c51e86d518ba211ca078c6081d3069c11681c081cb13ac10b82a32e8a0cea061c423115102b644487271175026e1bd8c22813305b42a940738a2a0f143f64065947a227c64d405f8ebe4e14280405380a61be4663806517ea017c5859657195602cc0398b3509b612bc7e19237223a0a045d14073998e017c16f8b0a80bf014c02f8b35198e14340328bf500e6553465540738df211ac05984af09b601ca02fc05f26c2331a02fccc700be3314029850d011a01945fa8cab01660264056949b1f9e026c7e640ad81d617ca04cccab00ca2fd405993771f9e175c7e640739f86526c46f93b7152d017e2868cc706e2084c632806517ea0d9c01f8cc700a6023495b805f2f9a2cd44a6917080bf330c0298cbf0c8a023437c8cab17b2630402f8b3480cb4814663405f89b612bc4a691a480a73304b748cc680330064371867d00e6064200cc6e309ae006201bc359042e08f2010c3df0b5e014c2178532802f03a42ac8537004200dc02f8baf170e2e0c5c480170d6a4d3c4958b7d00a602ba00bc05f006e00843d580e90ab214dc5c38b8312f225f45c48b1b0d6a4f74495892516fa220c46b805307d22cbc25480172fb64a0c20b843d076218f432a827f01aa02b42e3899f2006178c48090ce80bf00dc01087ab0ab6155c2ac98f9093a017c59785af09961424373898908ce12643b883ab055a269202fc03731f22e243cf855b0aae1274010805f269e637c268992316be12042c78caf0dc6106c0328b75156e03f4492857b0c710196336801f09a2637c365934f06d2497c07989192f2a05c202fd8f901d215645c387550ab6155c29b8b1b01322d7c02f858f094a01945ba86c725fe2fe4240405f81d263e404c8b5f09d600dc2d28b1b082e2e242ac8b870eaa156c2ab849d004214dc31e80c31a062dd46b4866d16fa007c2b585f70bde146c6b9828700be1d241618aec813363e458d80371712156c2ab849d004203a42ac81750b520264b3980e5024a19b400f856b01e617ba092c63d17122dd41718bfb06ea1972072c4f10ab6155c24e98f9006e00846b487490755030e39687731a062df46b48b74815b17842ed91b4813313c42d492290b261784233403784260086074855b0aae156401080372ace014c04c80ad09022e1c5828b83165e2adc06185970b362d7c4b28b1a8187643c9ec8aed16ea192c38740af97122cbc6d08b5e81330084ab3805301d202645828b2f16362adc5c48c8f269e34f2056c4e5237a0dbca3f95210a3a0f7439f8745043e17f204cc0212ace014c04c8b2f01d24f7449288d7006e0f04010956717062adcbed85bb0c7a53bc29f40998042559c5c440538b5e030a01bc02103ba156c2ab849d00421b8cc9198f9163603a42ad8557093a00846b486e30ad6360438f863d31f22e2402980370ef62bea029c77b055100de1ac84248043156c2ab855900a6127401086e9006e15ac66c403786de1ba40ed832304ea0e642f3871c80430084029855b0aae1274c7c80e90a1a00dc2c785e709b22d7c240861107360d4c04c4037806e0d4c240802101d2014c2ad8557093a63e42868b5f0133092458289790432063cbe48b2f13122c6a01bc0530ab6155c24e803707260e5c108801e806f014c2ad8557093a1be42ac85c7013216bc2658da51312142499080e50532328416a96a7070a0f2434b80af040a02fc0e383251e8e01fc8a68037228d02662ac855700a6156c24e8365090202641cd96a7033e007c2ee949b2c6e0ca4105896d12b20c9204cc02101d2014cc7c85570ab20b8c18f9203160a06945af8c4704322992010c0530ab6155c24e81750b524d3c27880990d8e1424336866b003e00842b584670b2602b454a409980a604b427885a902ea156c2ab849d0ab257ac1718073041602642f085e308ce164cb398124813313c42d481750ab6155c24e92292eca162cb39809908ce19d42f383630c4104b627885a902ea156c2ab849d0ab2639414785970b1a624c9ec97650b161cfcaf5955707c61ab404c82050a6a06e4083802e80a7014c09641df82c22e1a096c55905be2e1a029c05305be2e0a029c12d00a604c65bd816116f9014e0748559025a04c43aa85370bee1dcc32280530f0624449a781a502c254fc5af89e915d9014e32286d70ee603a42ac812d02621d5429b8783122e235c0ae86b71ad65f6c38084a5034a05840298b2f0902651410c8c5116bd069616f8b8880a7155c2ac816116ea2cbc02985af0dea5b0a0aecb190273058458d41318eaa14dc0ea8b0315fa1dcc32293a315462bbc3c186b91ad6245c57d88e511ae))))) (q (q (q (ReplayFast.packedGroup 6 0x34c1c790b283af071c88983f3006202dc64f86230c4e1904321846b220a520c0e4d62701963ea20e3c3f3006203540fd87e10fb2520c42188730776190405b41c1819a548c7d441bd890e60aa0dcd12f03de07f4882866f22b906be02382e92c52452a0d5c2b105d90416307847a82030fc41fb914b0742452207fc0ff03560e3c89740ff85ea081c76c80ff02020414b51826104be06d20d5c313004600ac33995c683532e4ca6841a7873e0fb41db41a5808e0fc417b4193841a1024078803a832307244ac417584c25c5a0b8c9831a665d4424584530815059e0159632815f02bc5c7884d02e205d429f80af15f21534957892902ce605c5b285130eb62cd20bad20516d505c60b8981716ca2dac04680b1288a14520b8c0af0162225412b40b1955e02bc57c821715c2059cc0b8b650d6a18b45b580af15f248141b3853e815f00d428a40578322064c02b86b7015e2d0202bc19100ae064c5c4405783262d040c886f900ae10d405884db187502c602b817127ba1b644928417111a02c427880170b5211d429640b18df2064c21a897d12f205c402b8b5102ea1e7c20b86d90d6e4f740d291b51e2246a449288e90bbe176c441888d11ae26d486b91b1087a02c438281470a7607ec114828a832706440c984350b4e0c04b7541a58d6e0d3c9ee419382e2015c8d492050a7e4ddcc8c419182c2006e01f8b87003605c402b84350df2064c0c8817582ea0c048d541918f92643c8f08213032207520c9c7ad02e2105c36c805702ce064c46d88cd168236442e541938f5a059c0c7cb752fd22d0200dc16100361dac0028171082e1b6435b819306be063c0ea4193807e2e1a00dc01b022b00fc0ef401b807e015c21a86f9022a136c0b08193003646946c88b40822b04543df84350df20c040d280572355069669c8d4f0639064e3d681670ff6318a08ac03f02e21b6402b816106be0d849ec8b8703222a8c56a811515f5064620b86d90d6e063e3d18ab715da2dd410b85f50fd62d520bac4db1a7203920b8cb2f02e20584596417182e22cac3d68057086a1be40c884db164650cc49387dd02ea63a42e785cb031e065429b85a3148906460b88b2b0ea205d459785b10b5a2c7c9be8b2082e32cbc21a86f902e2136c591885b1aed05c616f817100ae10d437c808d03221f3434981930bd217b4077843b09be186c59293ad1639064e16d85e5235506460b88057086a1be4abf41718f5a015c21a86f902e2063c2868b2f0b5a023426d8b230b4e0cc458e418f963e16dc59741719642507458e4057886a12943c584a902e21eb4597818f0b5a16c4590808d163e4dfc59580570bb2064c57881732aa1063e2548175add62cba0b8c4a902d32cb40b08b2e81871b3c0614167971e2da20a1c45d0912336a096cf351e56060479f412596ea00745af40f381e62d2cb748b5081e70494079853e824b48145a841158eae192c0df860881e703cc5a7816116a103ce57a8b5112b607fc56e40e986ce106c0b281a90e621c94395873319ad03962f2831c803b03cc01c8b4101ca180c2b88115003a00fc5c48c470b421aec074411581e62c1457680391682039455b821706aa2e1c1518a09165e17d499185d1117e22f497b884928ce1df434040f384262e2435d8b4115da00e430189dd01ca04543518ab701e60e8c6a2411597121eac275874d2b3a2cba079c2130ae216841098b890d7600e45a080e50c061974074ca6b0d4d00e6075803901d200fc5768115160a55f45c18b890cba03cc31c411581d203ac01a8ba081d32e0c5a08aed007203a408a8dc518865d5c5f441158c9604546228d45172104565c486db0c961e8427586b30c0627746d1940f24ae64e452e892512460a1414192f711ae227442488c5057e1c0424f899b2d76215432e872f022a13fc3bf82ce822b366c671872281e74ea44d440e981d6021e1098b04807300e4109857104da03ac65180e500721b443d28aed0c0615c45d081bf01d231dc21186f50cce30dc01f8ca70c960dbc043867702e641aa043d4ef2ef2021c93c97df32fe1a2409940e981d62d04576803919462e8407488bf2f7103a697b8b55007e329a01ccaed01d600e46518ca91742351431e863f24b500e607980e915da2d0494d815f007204545d6403982be1aec1ad91d91a8a00e4492863d08364bdc693862917b90456bdc88c1124e18e2079c0e915da2d046e18d2b17d64a6c0af89b72f7236fc45f92f70c5103a601a86f515da2d04079811518a603a45c4864b0f4212d423194111a8a2f8c5e285af035503a65f48dc501d2351208acbe51b862dfc6a28641022903ce52d80f31b862dfc3f4811598a636ea079c6030ae2314c33b85a1236e192c07440eb96822bb41998ab681d3337c6de40e581e603a43b085f50f4204945a084eb01d627bc4f58ba518de1afc0df82a306aa085c09681692652369c12181fb0286039405081150fe20b445278827109621140b392f723ea206c3069545075e1f5c0d7824b02e105a61aa82a3037e13ac3b0882d105e212427b8925059a1df48ec8ce7007e33a20a1c21706aa0a8c0df86bf09d61d843f287f1028605a4121882d109213dc166877d10b105c631281d682d303940504143842e0d5415181bf0d7e1d845278e1502d20282096c4eb07fe0fe402f40e586aa020c21080e481d7) (ReplayFast.packedGroup 6 0x143476c805b0aaa1de402390b300a244bcc4c81f903de101c889910504d2046c4c0825b13b10146028915d014307ec1c7911280a3000c81f84070d623ea40c3818d20ea4514b569158809700ac8ab8003207e14448a5850d00c2620429e804b00a22d9a023c1950056455c001903f0a22452c8ad83b302f6060c24a9075228a011c9db404ba2b60c048ac402b814200ac859804b0b8e000c81f80611fee04dc0198043076605ec0c19075228a055400380cd25be00ac8598003207e05ec83a80c122a2456c1d983ef07ea452c07d9148805700ac05040cd83da07e488282fb225d0286001903f01b642cc8ad817b20ea0ecc050952322b25a7c2c080cd2406167c50892650f7259b4b06985b273d036e001903f1a0a3324070803f1f52456c0c391592d3e41d2050c0a11a1242ca050c0db014241d206dcd09018103667a4971122b1030600183b32e46456a030c061000640fc060907501b203840c38fa881b345640308c5b22b5011e694826f008e001a060d74d00c101be037914880c301848ad80030182036411385f32e460eca06cc0c12bd200148ad9159019b5a7c2c08a0a818341d485980a1800605ec81f4061a166000c81f967300b305ec83a404b81b6012c8a84051a7e647548e393e12b9259a2027c0d303823d22025c0d3019a012c7a48fa909823e02025ced901b2034c06691131e923ea47c095f9088e115c12e40038006456a023c1ed220900ae2f191588007000c027912f00b241d401585dd0a4633bcb238ff702825aac8a580472cc64544028804b1e92039c6ca4051a25e07bc0fc81fd03ea4414889915d01fe43a2025c06114d24522015c05900060534b1e8ed90056012c7a480cb01ae03547d4915122264cec24582670bbe05c41c385910f9e1702015c02b1e92012e001805122b100ae027912f22ae052402c907500060534050914b0a56012c4599675005603d47fb94cf22a203040d48437229206bc0639614818300c48979157029262040d79629018e5a447d487e1086a5c4a050c05920ea020c018804f225e455c0a48003029a58f476c804707e2030469892910fc61fc4400886b014210d407c813f1fee6204b27980d22b243a415e85d929720f1cae38d9122ba180c88286270cad03e6027912f22ae05241f88031008e0304948880100b241d4a6896071fed030602c90750106013c8978003029a07e40fe8101018e444c8ae800f09f6454202cd159020e16043d9934880a3039c6c9404f809e3ea400182fd228a0bfc88282510a7e0e3c139404f800603846c99158801f4524c408a54800742cc00780c1000645642e3800f009e16044d783710b7d013e85980030b8e013c99f91591db241d40be8fa902e20e6a027c0030b8e003c859814b1db20544b32907500a233bc09e8ff72c8e58f48a580290046011c0a3912f02fe013c8a290e9060e08e46668739148245741f988590ef25612028d0b32cca41d40be8fa8800742cc00780c101f2452c00790b3029644bc0a2810922ae012c0b384952c52263ca609675229262048a88f4900b20144001416781f2452c0849157009642cc007814b05d259d402c410981f204248a5413d880a58cc01596468213599483a8405001e42cc0be964702ce3ea207cd0b31db2011c07c81512cca41d409e8ff700660614897817d02fe591cb1e8fa9228a00a401181090c8e333400382f705ce0fcc993873922b9061607c8147acca069209ec00f2ce903e6007967522ae0fc48598047001e052c02c80c18f7641d40bf81c680b33fdc8ab805931020304063d12f03ea069a060d1571fee00cc40490b280b342cc019814725be44bc8598147033603043c0400fa166052c28685230a56455c8a58147008e0fc409e8ff70066061489780f91e92003c17b911322b2031c02c81c33101069e0dc90e8818f3fdc8ab83f11db210d40639881089a11642249151118e3ea412e890c818f051c269854e801f455c1f880472166051c76c85c7267e4564007817103923ea421a844d2d7e4524c4087f110da069a007d0b322ae456499f912f1fee051c76c8007001e07e44ce80c72e462004c4094d120e907268978ff70066455c38480f122ba62640fe87e3290621acc4098591226180c37c865881f3061409e85230a56452c85980f9267e57848ac8fa92e2205f483a40f99fee455c1f8850d22b203e4c40845b0387217418e851481f358fc07a80f9134241d20c2c52303864cfc0c281a5834a071e17e9144830b42cc17e9723228a06147d441c38a463b6449880050163456418e80b0834b42cc0bf907480b301643f3414b81b6034c06691511e9257847d4413d8a4e3b6409f410182963b640f781fd03ea44148ae90e905ea24e2025c3fb0202533c8a8400f9f520ba4859912f000e3b5c76c8ed3013a05f41d9915b20ea041cb239157027a4414529822f001e452c459852b00ee052c70b804b00f209a464b83e52d8220c4318860f0ccd012e01683a90c76070a007ca53046e08a4126803103f2051406c83f1034a275414687f724661504007990308e6012a09ed0b3030a0c1c8a240b7a406169a02ec13d0a2245248ae83f30062010c0e3911303ae0eec437886910ca21cc05b8c9f0c46189c324846b220a072402e41d7808645748a48511027a071c889853707e600c40eb8873115a1544c4c86510fb2)) (q (ReplayFast.packedGroup 6 0xb2485c40539286014a073c31d0be5039602e858a81b72c041ac8b8481b32cb45c2891b1701035e31e850b0a7d03460e88926819f03f429f40cd8a821572065c21706b2059490382a506762304394892709f9031e903891d24fa0a92060caed015b5ba4573816115d61ad4aa6805715ae02b456c92050a7e02cc06380af01962b7c0748ad5006a0302065d7c70b5a4edc7e740c795b22b9c56e8ca515b502b605696e915cd02b6902853f2cae2b6405980c7015e058457584af019616dc56f936d015a50c2065c7a70f9a1f448d58fcf0d260952063d65715b263e42d8977115ce14fc02b8ad7269e2b7c0b0927715d62b5435a80e881832ba457680c10c8a563c57240c195da2ba4a3b974706f21b541a9821315d62e5455040bd9632015c5c040b7833a067c007866b0e3d0286aaa98590e3d012e02592c72e7a00d4193803f06de01641b1944507d22732025c03f006a14fc05083630095016e1b1805a812b031437380948097012c050d2c7065a028400292fd09de091432f832d000a4b1c15582090b3a182a058c589065d028615586c0813303dc68f40938322325a044c7a9061902161c1844e80ff36c44b54051892e0142037c48f013101b641b806c80c70c04b4f40618d5602f202ec5e101c901661c9800f072901460718824807336c444d4019853a00641bf8039009700d401f805a80735cf49638005082608d200cd73d13ae0c9c0078395006a04d2007c38d001e0064076838f070e012c1a496d7061e57146438c9700a206d41308039064901461c7838d01da00646438c9700960e1cb6b8d0525a25714007805123c20c92028c1730b064d2429780732365012e0a68019151d002e00584fb0bd100e61c6929719f900660288019009600e40ce838d071e0e1c09380590a7e092457682c513a5014601c819d071e0e1c3d3876900a208041a482d70c55016e1928002803300e41c783870566016c1c691e30d360e1c159819d071e0a6c00c8c570611016ec55830880b3012c1c78387040e3212028c769256e332c548404f80525cd2025c38d071e0e1c6184039871a000c01c838d00960e1c91292050d15012e01c8291033a0e341c79203009500e614b838d070e0144901804f0b2e0c049c8803916e9013e027838d00a2496414b83872eb61f148f0873d0d5201649bc87ad0036057202cd1e124060754302803980722d7a028c38d009e474c192404f871a000a025c2eb024200a4ba781aa808f098491b40138026007a020c00d0f3100ae50585a08007000c007804f2165003e0018ed9001e3ea406880cb019e45447a4911322b6177c8ac845d0e1a050a007d52300063d2406b91511db2456c24585df24f6128a001c0470056010499f8003225e003c0258fa88007018401580513102011c8ab8539008245441fd8003207e3fdc07b80330626031c6594051800640fc0308ff701ee04dc08c802b22ae000c81f80590a22452c286804122a2456c1fd80611fee04dc01980431db220049488051225e018c0f781f903fa43a4882911322ba06c431a8c8d029e04148dd825b0ccd0146001903f008601847fb8033026e00ac8ab804122a20fec400929100b214448a5850d008e456c028933e80b3000c81f80611fee04ac001903f00c253947fb4041801e000c1d980592296100c02080470b8e03bc26e843500ba003c7d48003207e01847fb80f7026e04640c3880120ea1fccb5f80d880b3010400780470b8e00ac8ab8003207e01847fb80f7026e010c1f8805d2c2a016c0778059229200ac8ab8003207e14441f880611fee03dc09b92e92a2e05dc21a86512322457202ec4a50056455c0308ff7310213fc8ac844d016e2882020c00f1f5200ac8ab8003207e01847fb813708d601bc02e914b0a220ecc0c380ef20ea01fcc40840900b202140208f4880ff003c001802b22ae40fc02e914b0a2211ac0308ff700de0ecc07780f7026e010cb0a80592292327c43a87fd023101be015915707e2452c02ec48322b5003e007915a80b31024060400f808e171c01591571db2003c1f583fb02164542007c047005601648a5805d22a24cfc8ac800f012256ec2c0934924ca11a49de400f81c200ac8ab8003207e14440308ff7026e00cc83a800f08d6548c7a4806f00fe10348ae88510142031a03fc06f008e00ac8ab80611fee000c81f80c101ee04dc019804301065854058839d0111003e070802b22ae000c81f851100c23fdcc58949b2982009c03f8f49001e024c05880c183d2031c0ac807c816300ccb9396a881270914001903f00c23fdc07b81370066010c206915d0942444c1c780c71aa901760159157000640fc2e380611db2122ca60810b1e921024208988100b90166023802b000640fc04990b3267e5c8c02c4093808e12542e38ed901c25acc4cb98b12c763d24a4d9075012602c4201810a81633b648a8915900de193c33384592d2101be0158003207e01847fb81372292620421b81a880b7000c1d9404b800640fc0c683852289011e015915700c23fdc8ac8003207e03dc0238117057a012c05785d922b5012e01580b0808f01840238ff7000604ac81f40478056455c001903f00c23fdc07b8137008614348ad85112296012c08c8801008e5984b12806f22a1011e001903f00c23fdc07b81370096046440288b70056455c288914b22b6) (q (ReplayFast.packedGroup 6 0x1dcbe695891a1904a603b92b70ed25f34095853f16522ddc5a580b30eee0f347168519039a04a4443412baf9a01dc0958c0518ea0d9c8bc830122e904ae29f97cd0ed24adc03b86e1016604ac1b381651f6e4edc83f41b5992230946868367101504ae29f8afd025631d423e8c8881f70e643ce879908224ae2051c3271ae24b440e9830b05ae081467540778ed20234be685c703c256243e880a3011e02d407d87690f764adc03b895481471da404681e32b1204543e885df2f9a078495b87a702e6003c0da862b2b421cfc01480a307160c245a3899e8147016410180a2822b4adc3b4978705660454a3a41e386021f420f0c14d29360c720efc58100bd07768ec88111551076e0e593b706a1075e44a86f70b85074644a805a830f424c82d81871f9d027e1198083013d072e10e940c804300840f840d982ae18da00dc01b01b1016e00d805a81b7006c06d41c980361a2a05ec01b0179071e00d82468387006c32e41c180361a1a0dfc01b2f9506e600d8c288367006c5c241af80362f9a0d5c01b1b0506a600d8b5c834f006c55a41a580362c0a0c8c01b167d063e00d8b80830b006c5c44183803634420bbc01b06c505c600d85a682cf006c65b416180362dca088c01b0ee1035606a92e2805f12ec20f811106a210c421982bb005d057626a858118b1054e3ef960702a60b74a46815980360c920a9d14320e605fc85840638036018a0a7c2fd2cea325a029d88500a504360bf94868017006c96b9765021a002cc71877104e213642ad866a829b4ddca4d85f282971dcc4a5404d8d8a01320a3c165166e247491f87270e522f7c2ba4143816a4edc656413985460d5410b81392a89002e2f785e908ce24540ad800a82835e6c9a996d518d6039a086d5370b5204340b1413fb1c2633c0f08df880ab015448f858a827b00a4011874708e104e60c4833a826f12ec92f4135ae5e039a08fc31f05560dbcbf241159a262e32086c74b056a04342b6410b87da0e7c1dc40eb90f6436206ec5830c7502ae902853e80ef51f403b947a810f047c4ed83151ef501feb3a82dc80db081cb28827701561d0438984510989019628f863a80bf006c2d0403f80fe0d1c41b89d10ccd009e00b85ec803b0c4c12c401b807e084c00e816100ca009c00d8b0501822d0402f8b6b00da2d4422184e901d6021c55b86cd01ba2dd2075c73d0ed64de4092408782c2017c5b58b4104262c1403280c1054600743e187c1156e0d4c2cb821716be09b4b9f406d82c2017c5b58b4104262c1408a806501820a8c3ab87a3004e007400d994500422d7c5be841909d617dc3b986d7108263bc55b405f82c22d04109811500ca03043ab8027003a006c35b87a509625fa45468b7516fa1b343b5805f0a7e1adc2588a8d16fa5fa45ba8b050492612c5af897b16a263a4c1d88ca80bf1bb4036836f24f246f40f283db142e17f2013c161170601940b0801d042604540608b41004e04945ba8087302e364455b83b50d7a2c14151821706aa2a640df8a0311a6017c59791f509d20cecba080f2810f00741da86bd0bea084c0b08b0500ca030415187a30d92165c3e39893156e0d4c39e82171532223c9bc88d306262cbc8fa84171772345caa28b7d05ca14fa013c21302c22c1408a806501820a8c3d18b410d9252ac00e843527b220745be8ab70bee1dcc3628217004e01742cb928916be14fc20c84eb2ad1009e08a8161003a10d4109881d16fa1dcc2fb93d90ed62c1403280c105461e8c5a086c929561e94c0b859f1b22009c5a884e9066a206c44588990cf2140459783ad0dce10b4c248bf10366199a013cb05156e085c36285f70f4610d4278883302c633e430e82b7075a009c0b791db165e129c36e91f680cb05841478b8306c20b74032801d06c210d404387c90b3e021c366801d00ca02bc258803f02c2044c002811516822254221810a810f01940b080af003a063c08a406586c2058400e8213138e480c55b8b5f160a2d045ba821700c900760b08139003a021c2cd93d916e9021e00e8087026a03ac5a08361022a364427587550ae260b416e81130a0a226493e8574826b2d7cc508b74803b00740b08086825702cc63a401d82c204ac09c828f003a1b240608b5f0546382c2cc842706a633d455b815f042e0cec42f92f7105e474463683ad013a299a095c7ad02ba2e0c301812b16be619c00e412b956e109c2cc98710f4604543a985f5007e03041518b550256234c0af8591100e139c221881a82570a8c5aa821706aa567a032c06502260b72093c32700b104868ba824f1f99046e0078006823315642f541178b7e132c2e2410f863a4b5a085cd910c0d04060218033183103fe080831f01820c8c1c2838b02b203fc001805b2406049c0e5810a81ff000c191831f23c603fc418810b9ff60b2c8754101863e0e2c007815900060404109865c8203000c18f8323049214fc085832500060c7c0608323064e480c09397790cee040480582cb039643f2085c56b0dd2360402d40a384e6028c29f408f82a6023a045d34f0b5610b43d485950d9e56dc9b191f313fe130423297650116043c1df8719077a0e9c10d961282130b1c64b80c08207479c6c38b7e82031e24af38b7e81ff48649df8103069503ee9a580ae81f3570c45840f782ae003ca6c96071a1d03d600c839881d3) (ReplayFast.packedGroup 6 0xd743d580f500420dfc0078353006a2e1c0608185156e077436189250262038c02886930d36497c4c397172c5e2e0c8de806916f904c604781df085104ae07a8b05025603d40c240b5816a4e84656412b804203d41c4837f02ee00141558011156e279c0b180cb1b621a7c72a410d811e014602884b681eb5ba4086954d246e552c007802106fe01c407a80ae821b0dfc35740f580421e9c1bf800f0d261a8c35086f1121a02d4047971901ea61dc02f8a4501e229fc45040f5820e4dec099858109c62912038c0b52cca023a010c37f004200e60078223130e2872010c021007203d41bf800f1e320434b2e947d236a261403889b309c6287421184532e562202086c37f001e088a07ac0f500420dfc00780eb28fa088a07ac37f001e03d40a880ea81eb14541c4879d001e0dfc07a92d10ece288ccbf806a8043003c1bf822300420dfc00780390fa6287201cc37f001e03aa010c38906fe0434278800f143a024401082d700710436278837f001e164c8ed8433253e0b82080c18920b503ce13e949e81df45e47e7818d20b503b610582b881af03bc07680e1194102f6003876f011d028e2788d470112476c04886c7022200e204ec371064e028c1cc402d86e21e9c18f89e7013900a63568029005a5d9c30983ce8157017c8da409b86ee0452046c4c9329101ce0b895a3310a2d02033cfc90b923f0a008c01101e5008602380e304c2080401096308057004401580f2806f00440798037170e00aea2b802a806f06143a88ab7039200dc9d7853f124a239408f82ab063e0dbccaf8b7c803708fcb4d85bc8023006c55b81850392019c5c1805b00962e1c3a893af1246001400886c730762d02008c01b156e06140e480671706016c0258b870ea24ebc48e91f51246231415e803f042e1b0c00883370e6a0a9c5a097a1239e14f45e88d9a8023006c00880671706016c0c2804b170e092429f98df023e2c6c540827880cf006c55b8185007e019c6478b4080cf0044033805b000a006c55b892511ae4bf404680d680cf006c55b818503922e1c3a893af1246231401b853f0a1a110c37c897d12f200fc3d1806714c22df45e187850dae13b46c685450a8607bc28782890546590a033c11f00b5004600d850d015e01cc05580110886016c0c281c9170e2e0c2a08037153a14fc08f8a608023006c0c280bd007e02ac03980af00360d649d78923123a249c45391f50fba2e0c008809b06ca092429f96ef16fa1ddc08084850e6a019a080c0af021a2d0204dc01b007e0d6410b83d106721cbc5a084bf0135004600d803f00e602ac05e8b7517060d649d7892511ae239441c92f702562df400881010a7e53bc08f863d1a8a0302080c6c331660d9c08088ee80230d649d7892510720d941b7853f314a00443768b2e82571ddc31f812b0a160dbc29f412b8c52498c080cbc1018102f600d81850eb6006c5a040ab80362ada039c04b0a1a01cc00d8443015e00fc0c28ab703922e1c5a086c3191e0bc42749415124624741e98c991b3606640cb88a723ea0ff45be85690c9204e4080408d864e0dbc02c8177288a35bc4eb85610ac619c400f868e80cf0c9c02c8bcf02ed006e286803f0f4602ac046801b240a145c29f80c106ce0a8c09a84ad06e255349688191256e05a43a785070261006e09a80ab0a1a023401f85c7003605cc03380bd0a7e0d9c0a38b5b06e2150402f916a817b02ac286808d003600fc0b9806706e6171c286805f00e645ac844816502fe026c59940678b8e143404681b3037e150402f90888037171c28680ab011a1be401f813b03660dc42a0988902d202f400d806702560584098853f2eee5d7c08f873f2fd904ee90285c70156143404686f90f4e00fc29f836712b603040028371063e5b643449889026618ac271807301d215fc9a48694815702acaa6813b2dd22ca209dc03f016611ac1b382450a1a04ec1b88fb68277237c9db949b06e232b2095c46b048a35f446f93b729362212033c18f079a1b7405781b30a820c12015c005288a0c841558895001a019c0158f14807f2c1409a8b052a9a2c140d2803f160204ec095875b15e504ee0d286b50d762bfc2c38afa82572c142258af1007e2c040ea81a515e6308cca889250a6e235cc8d9234807f2bc458281a5007e2bbc70980aa807f2bc40d28751007e2bdc9b689fb15fd00fe0d2803f01e627ec0958afe807f109c0d28751160a1e9c2e381d52db616dcca3813d15e63644ca88aff0dca1b2c01f958a826b04a4057412b994a2bca034c8e511ae603cbdb81cd04fe01a201bcb41160a07240c28751275e1ae436d8281124a235c382882f0482248c46288a710722a9432a865309da00dc4be8215026a03cc09597a10276543c4118df70492094a09acb05039206143a893af124a20e414086db154a18f42768b7d314a24ca095d44d01e5036e2dc927480ef2e1c03b853e813b5424095407780ee027460080da813b2ba41ad81b280ef0dc495b81350db60a041b8807716ce1ae457481b317e6249441788d70482142c110870531e602742528077165662243c48b1700be234209ac37102570c7c155834d2db104a61b88115a40a01de981812900ee4adc3b497cd0256078cac48d61184a36241e680b30fa204d4a4d8115036904d60e983e70269074e7e090cb11be4edc634412b8252)))) (q (q (ReplayFast.packedGroup 6 0xb403180df0159018e0c7981900722fb2027c04700860dc4b4485b7112a62743ea93b70a7e063c06f8367119e312a021c04315fd011e0088043808e063c02192770b6e2d645948ab10d863682021cb4b0086171c0c78d910ef21594600875b0f3e13a43ba9277035a3bfc55880c10582513a023c36d031e010c3ad80db2d122d645588b4b01a2513a021c135170500ee2ca808b024500e60b2845506ae0a8c34286830676218cbc9400980120e6a006c371001900660388a1c8013008c02c400180020a5c14e8023001e00e400480110f5600640738071018a5c5c24a849124bd00660078023052e000401c800900221eac981829b04fe1c4c386856b022e02f405888ea80130c0400b80e1029a10a2000c02326060a5c14d829d001e008400c8395008e5d44047808500021eec01d85c0800300643d48983008e0084004870d0e26008c0078395052e023c042806301f220dcbdd80010326089405480728033006428a8021052e14fc011800f009e019c9438153098603a402f82491802010a033c06700be1ea4011800f02e21604365810c80cf013c00c8515001e2912027c2970032008c0078565008e148c027805f08de5c5c20e404f8a46008c14b800f0b6a050a023c023007101161a98b5116be4d9c58d403b80760f5c04685b50dce132425587f514c6478c246403b80760e52021c1c302b90026011800f00120e52019c559021d009624983010af1008e0198265246e010c666815501f60c1c10380f306fe000c0078023004a39cc74f8e551e323c340f780452ea2388c77e96750b9216bc0574025801e0e0c1bf80fb040e010c0198155199a099491b83030046038c012814f05de0b64a22812f2c7a011c4c1829e808f039c08e402581f600cc66680252e69008e01181512c8e5e5c15791db0aae02aa019c0f3001e00cc021837f00060e0cb0381091fc1011616398b680670dfc00180f3070600cc0898108806700cc0be80451fb240241b480fb06fe0e0c64b90070b0205e4b9a4045ac0e010a019c36f001e03ec7c68e05008e03cc02183071f2e07bc0a282e9040e0dfc001804f05f21bcc0228f5f1f863f0401982c70ae5013e0078f8d1c0a011c0f782e91f92040cb038f5e808f291c0368aca808b1494a8f807f009d010e07d820706de010c71e806701e6010c023903303de0114007902d01ea3cd4069803114e23dbc04087e125be1fbcb5f84350b8e343c50396af20b10206021836f01f60dfc1c1800f01264144b85905d01020ffc82a40818126414410380d90102325c41840939c7a0ff41fa905d2096024c11840819c7a081c078970b053e020482e870d038a0fe48254081940e38f4103829f0256414423f874080cf038c14f80bf012a0094691404781f642fc1c1836f0e86254cae382bd06d2003c1bf82dd008640b407a8f3501a600c40798a7100ce07f418b885310aa171c053904d008e0ba4503831915164152023c0e3008e12541794067a17e417404c865b10f1010e1b780fb01e6003c040804303fa019c3a190bf06d205ec04c815510f2196c84a4099ab8e00140d887cb140e343c7138105245606dc49f406781e6010c0f7800f1a1603cc02181ef06de07f48858e9f01f6081c071829f10ce0252021c00f01e629c407d809926ba0af418b88572e9e00941c1837f1c320204021836f01ea081c0c08067053e02fc07b810b148e04b47e48713006202944b14067801e032407180f110a6019c68740998102010c1b780f5001e03cc53880fb040e0dfc001812700d620ec14f82af019203c404c8181025a343c4b1809d006204c40cd8067ace6019a098ca71102e206450a96bb0f9618547dd41278d8e042e040804306de03d400780f314e20dfc00180990216291c0938853030204b404e803101ee590c7e4806707fe5c2c3e5412786fe000c15e836902b1042e14e815502f6395404a408186de03d400780f314e203ec1038e730102038c14f810b024e1b1c04a412781c6003c9ae90bf2e9e0af484f80250346213c18b410b83de049c85f909e8103003c79f80311ce603ec079837f00060e0c5238f8d010204c4867813303fa07bc86d909f0362571c3a190bf191a48ac0498c970c46254c301869d21964f8c33f90c5037a0e7c21b8691021625cc0b38cb50476255a099c00f1e7e00c45238131219e3e34040804301f603cc1bf800301323f8409990db02720fbc1fa90cb218a0e84a69413980621f84b2187ef057a5a3411890c48267003c8678f3f148e00c407983830c7a0ff491980f7276904c602180f306fe000c1c1800f2e16436c0fe80991fc203dc86993b507fe48ca095c3eb07f60ff41fa807d20aa1f2c8258157034101b6b85806c81eb003c07a97191a1d049e0fe81ef21b6427c32d8742823b261428a4103828a00cc163811d2c86151c42940fb86fe000c1b48d9f02b103d6132961281e70e0c00780f3207642b40e7817b02aa41c2079c38306fe000c1b49607192e056204ecd1d1fc10106a3e808e801b0104006811501e60c9c02c80210731019e0338f8c8083010400686af256e0272020c1150042049a006c00d2d9a049c193873f008100363e89877022a017c2918127022a02bc98192b7001a291419380fa801b00341c5927b285e21c402040e1899616bc2f740698e3e1e74081405181c21f6c05f40218256) (q (ReplayFast.packedGroup 6 0x24a401580f2804f15c4021402580b6011c0e08b5f1b422d0200fc5a90015006e1408ab680270c0400485f3002e00440098007003600140b6929f004601c200dd265060200242f98013000e59940118071012205d4234831080270c04004827f002617cc00b801104fe005c3464013933e018a004d7230bbe0c04214898d00260bf40044013a84a0cfc009400d801a002c2ec801b005e0e04012401b8016004e2d48010801b002c2ee85df0bb25d34b498001016e0284029400b80163004006802700162254689831f003e488a005c0130002003406c805b0036002c115805d016e044200dc00d004e344c02d80052dba0da407740138036004c00fc05b004e003418f83812e9a325a009c01b00b6003400980271a265b6200dc00d0026009c6898369013603fcae24013801a225409484f1269e016c11582b300260444007836904fa03fc2b783092d22571c072861f0d32162c02e806880272254030400d801a0464006889500b6009c0b5822b09e200140888013078615bc18e976525ae15b4014827a8027005c006c129002600340028027273e22bc1e1804b18d5004e002800d2982009c457939f00ea004c9b1859500920e94230401380ae2c6a006ca07004e59742f54005a6c2004c00d8005006603e4ba68031003e003400d8013000a03e40cf80331a26003cadd85ab007610b454d8a2713961bb401e809500da361a01ec0ff2dad007e00d8013000a03e40ce85ab085a0174027866923ba1d2c5e340138dea006c0068033085a16ac009807500f201ec26388c9139636d41e1800f1b0d004e37a80330b56004c8ee805509f2016c0b7811f0a05004e01985ab00ba0df405d836f0c22007c6898012803f0c74b2e80ea80370014019842d0b5622548ef85f900b601740b6816b0456044400d86f5115210ac30b976e8037016c1b4805d003656ec07f801f0376076416b401b863a03ac01e8a1c801b024c0698067006600142d58089001a1a6c0398065078656ec06b806f001e018c45a80512f320dac00d406f8b56019c032819d07850196002800d01a6019c2d580650c32056c2f74065812600cc002800d18d64f243d4806701a602442c1808900e6319c088806504ca16ac2f189b901d5019607083db08d2191a019c5ab004d00162d5802700c2001401992fc80c300d402d403380fa15842b185ab0106016c019805d00ca5d940374033885a0184019807d0f1a1ea42b1808300b6251c2d585ef0b061a941a280ea810716ac03e967300c21ea404180dd0bdd020e03e805d0a9247743a589b080fb018418e85ab0bd901962668669065203b2030c03500b622542d580271a2616ac013974d2a660e049274043808604a403280610a2a01f4041851500c213840c840838a2a05a403ec1650d6a1d449b68d0716390196599806100ca0b7c6c88371240a060c0d584af03720d9c059807d2a62458a03ed66d019203147d6406596420184599875505be3644ca8851480c30184023808300fa2e7c0b280650159020e5e6807da40a01da032c3591565018690280a280a30234045807c80630194043402780a20da402880312c0e009c032805a80a3018408a8027212602e402880c68063424c0809179004e0e040018187004e0e148a08027001e001c07d8149004e313484981f9020600c40418233013e035412283fb07e2526c9e191aa8207548c7ab40fb804e018413e91b28173016c01f8011112a60b2028d29b00a101961c082dc804f3c6403085eb004e0b8405c8065010f0da402d406582a200140328946804f03ec043806100ba009a07dc08700c2005c1e14087815603ec043805a81f7040c055805b00c20f0c1b4925d006a26e407d41038156016c4c780fb24bd02ae600801080c3018405540878f56497c1b4929b0d361a8c3ef89bd010d0186259805b112a004201ec151279251f4083852500c259fc0a8947d23ae005c01e40618d461ab4030940c81f71a8c35681cb043a0186030849881f316ac2f586ef18d60bca07bc02b00b5031e8bc818b1f9d02b60638d3a815302b458d40a380ee06ba00ec75106ba513c491889d118a141400e8786802b477c2da8015015205c2042c001010a02fa023c6f9008d0036051800c81af035c006400b80160032050c0a10019012e025800c816f02dc006403980720032044c0890019005600a800c81eb11dc006400180020032079c6f9065503c64e1800c81d332bc00640e58df22602071c71b0019038614c800c81bf1114006406b8df201aa06dc6f910750366326800c81a735ec00640d1914a0032064c6f9176502fec91800c817b47bc00640b1b0d20032056d8df001902a6616800c814f20fc00640a5add2003204eca7b001902666b4800c812b1be4bc840939a8e0032047d32100190236331800c8117198400640858dce0032040c6e3001901fe365800c80e71b1c006406d8df219da033c4cb0019018e38f800c808f481429f806306da019cc3a804680cf026c031800d015e019c00382811556069c5538ca51551019e010974680c7595c122809b06da1f3cc3b86a323c651d4010805f276e0484003404386e2010a027c4f901c9011e9b0937a808704549bd40398002636a016c6390309003659d8b83005a00345bf402d8f4e011c0218371009e00b41c880c1031e00e45ac402d809e011c021818f2726) (ReplayFast.packedGroup 5 0x45a081711b22002459780df0c7a002c00a81d080172e1c22182f10d862ada004c005000e2e1c5a08d910ea21e7c235800900222d44221856509d22adc00e944f0b8603046ba8922801300140038171084e2e1c5a08d910ea202bc00180010f3e13c40e880d1156e14fc361944f042a1b844928923124e239446287dd0b9612941598369041e04440588b7d0ee65fd40a5846d06265d0c3174005800a007c8ef80af165e2d043ad8031170e364400493f116350026002801f168200c45c38d910eb6477c59780af09e2000c03f8427100e24249d980090f3e000c0688ab70a7e1b0ca2780b3124a249c6fd8fc524221f7429085cb08da3ef2004c1d700b50016001800112fa25e45a88031170e110c55b87510d860014057854105e2513c31e8923124e23143ee87870b9a172c0ca8197033212941fe8a1501c6224c04b85c301e211ac03984b916ea47c45a04005806200445a88005165e002c0018b87168213a429e8009001a004c09b40098006000401c80bf0c7a02044978b7c800f0c040054003802e004402381850d6a2d4400480af006a30042218b870386150400183d3153a008437f80068013005c008836900460024007801b00d6036c0128059041a19a4157801901cd00960138023002e0044015835d01821d5c1a9801b00d609fc0078009000a011c0c2804509da13045be80e70dda4fa200dc0230035003e011800f0037006c0034023802e004401a80170022474c0048017002250fc0608005008e06145c38ab70eba110402280c316e9002600b8011004e00a4011800700360dac06080170022011c02b8185170e2cbc58d8ab7088200945ba800b09ea109c2ca86cf32ca050400484648037005c0088047003614fa011c0170022008c00782b3016a00bc0ed806b008100be0078023002e004494d93a100262872014c0170155009e00b80350021005e00b80f7006a005e014802f008e2adc0e18003004e03048ec892511ae005c29f836b124623145c382b3136e17fc5be4017804e1ad436d82810e0a001c08d84a50042005c073402f8af600a602d8037007e00a4b2b8042804f00a40d481852cae011c01f80f7004d00a6014802f030900c601a80f6805f011c0e8402b80ee2aca014c1d10052007c5a0802b23b602bc3ad8b2f32a23644019402b803e00a4015892511ae2d0497b802f006225ec5be8c21006700d45c340318a7e30bc597402f82d605b400f943f0182070c55b8003068200bc5be8c210c522e1c23c8b74805f007c057813f12f618f47248b2e805722540f940298d6a007cc4e804730ee626cc4b853f00b600fc1b281c702be0864150833d255e))) (q (ReplayFast.packedGroup 3 0x2d7c0018001001614fc10a800d165e019c04280e91636314449284fd0abe00fa006cab700122dd40188623150235140608b870ea200145af879f083621fc07e8b51124a13f42bd803e8017000c0188b870ea200145af80a9287e00fc0e4982d1a6d002655b85f7000a2d7c001800100e6002402d802d124a002c0478b2f083615f407a853e80170024016891d24fa24940e1805b000601cc0028b5f001614fc053821d06d61054159857706a1002e018800500be239455b86c3170e1dcc5af800300021b7c10a804d0f6e2c6c59780df26ca0272004cc01000f2adc0028b5f019600fa002c003009600140038b870006) (q (ReplayFast.packedGroup 2 0x2bc5c38b5f16a2110c0664001800600245be8081000a2d7c000879f017e026458d8b7508322adc0058c01018200b46a289250c7a018c0338b2f1aca033a005c00516be016c01f81c900164a4c29f400980622e1c0048b75001a02bc3f48b40801b2adc0048b750062188c5408d4501821b0c5c38751000a) (ReplayFast.packedGroup 1 0x1030a000c0524001800602940028031170e1d440048b7d0002001c55b944f123a249c93e800b18022d7c0018b41024a4c8c05e8b2e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35584 : (runProg 6 (evenMask 217) (s35584,get4 s35584 0) p35584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7161,(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),Z4537,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5261,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6094,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3674,(R (R Z7376 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1186,Z4703,Z1186,Z1186⟩,⟨Z2007,(R Z5549 u106 106),Z2007,Z2007⟩,⟨Z2718,Z6377,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z418 65),Z3831,(R (R Z7587 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),(R (R Z4823 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2157 u46 46),Z5721,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6674 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4122 u86 86),(R Z7805 u47 47),(R u15 Z710 15)⟩,⟨(R u96 Z1635 96),(R (R Z4899 u14 14) u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2325,Z5820,Z2325,Z2325⟩,⟨Z3072,Z6937,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,Z7194,(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R Z4577 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z5285,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2611,(R (R Z6166 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R Z250 u14 14),Z3713,Z7428,(R Z250 u14 14)⟩,⟨Z1235,(R (R (R Z4752 u14 14) u78 78) u86 86),Z1235,Z1235⟩,⟨Z2028,Z5582,Z2028,Z2028⟩,⟨(R u117 Z2744 117),Z6450,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3875,(R (R Z7681 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1424 91),(R (R Z4851 u14 14) u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2220,Z5745,Z2220,Z2220⟩,⟨(R Z2911 u128 128),Z6719,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4206,(R (R Z7832 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z5114 u63 63) u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5844,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6990,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3555,Z7260,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z4609,Z1100,Z1100⟩,⟨(R Z1950 u46 46),Z5310,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2668,Z6238,Z2668,Z2668⟩⟩,⟨⟨(R Z329 u79 79),Z3739,Z7462,(R Z329 u79 79)⟩,⟨Z1291,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1291,Z1291⟩,⟨Z2058,(R Z5668 u106 106),Z2058,Z2058⟩,⟨(R u53 Z2761 53),Z6514,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3996 u14 14) u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1479,(R (R (R (R Z4867 u14 14) u63 63) u78 78) u106 106),Z1479,Z1479⟩,⟨Z2248,(R Z5771 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2939 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z885,(R Z4309 u63 63),Z885,Z885⟩,⟨(R Z1760 u106 106),(R Z5161 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2451 u79 79),Z5869,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R Z3205 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3595,Z7299,(R u68 Z160 68)⟩,⟨Z1161,(R Z4648 u63 63),Z1161,Z1161⟩,⟨Z1972,(R Z5417 u63 63),Z1972,Z1972⟩,⟨Z2698,Z6314,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z365 68),Z3786,(R (R Z7511 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1328,(R (R Z4792 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2080,(R Z5701 u63 63),Z2080,Z2080⟩,⟨(R u53 Z2822 53),Z6594,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4032 u14 14) u78 78),Z7777,(R u15 Z612 15)⟩,⟨(R u96 Z1539 96),(R (R Z4883 u14 14) u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2285,Z5792,Z2285,Z2285⟩,⟨(R u57 Z2955 57),Z6901,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z956,Z4489,Z956,Z956⟩,⟨Z1813,(R Z5184 u86 86),Z1813,Z1813⟩,⟨Z2491,Z6022,Z2491,Z2491⟩,⟨Z3351,(R (R Z7081 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),Z4545,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5268 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,Z6110,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3682,(R Z7388 u46 46),(R u65 Z202 65)⟩,⟨Z1198,(R Z4708 u63 63),Z1198,Z1198⟩,⟨Z2011,Z5555,Z2011,Z2011⟩,⟨(R u53 Z2729 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R (R Z4839 u14 14) u78 78) u106 106),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2161 u46 46),Z5726,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2891,Z6682,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z717 15),(R Z4134 u86 86),(R (R Z7811 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u96 Z1643 96),(R (R (R Z4903 u14 14) u63 63) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,⟨(R Z3077 u64 64),(R Z6942 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7199 u47 47),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z4585 u63 63) u106 106),Z1079,Z1079⟩,⟨(R u117 Z1907 117),Z5290,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2634,Z6178,Z2634,Z2634⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3721,(R Z7441 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1256 u27 27),(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2033,(R Z5586 u63 63),Z2033,Z2033⟩,⟨(R u117 Z2749 117),Z6474,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3879,(R (R (R Z7686 u47 47) u64 64) u128 128),Z493⟩,⟨(R u91 Z1429 91),(R (R Z4855 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2230,Z5750,Z2230,Z2230⟩,⟨(R u57 Z2918 57),(R Z6728 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4222,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R Z5142 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z5854,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3566,(R (R Z7264 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R Z4619 u63 63),Z1132,Z1132⟩,⟨Z1955,(R Z5362 u63 63),Z1955,Z1955⟩,⟨Z2675,Z6266,Z2675,Z2675⟩⟩,⟨⟨Z334,Z3759,(R Z7470 u46 46),Z334⟩,⟨Z1302,(R (R Z4778 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2062,Z5675,Z2062,Z2062⟩,⟨(R u117 Z2781 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4008 u14 14) u78 78),(R (R Z7747 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1495,(R (R Z4871 u14 14) u78 78),Z1495,Z1495⟩,⟨Z2254,(R Z5776 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2943 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z915 u86 86),Z4385,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1764 u106 106),(R Z5166 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2472,Z5958,Z2472,Z2472⟩,⟨Z3209,(R (R Z7030 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R (R Z7306 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1166,Z4677,Z1166,Z1166⟩,⟨Z1976,Z5524,Z1976,Z1976⟩,⟨Z2703,Z6330,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z372 68),Z3799,(R (R Z7530 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1334,(R (R Z4796 u14 14) u78 78),Z1334,Z1334⟩,⟨(R u57 Z2086 57),(R Z5707 u63 63),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2836 117),(R Z6638 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z619,(R (R Z4036 u14 14) u78 78),(R (R Z7786 u64 64) u128 128),Z619⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z4887 u14 14) u78 78),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2291 u106 106),Z5798,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2976 121),Z6910,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z970,Z4501,Z970,Z970⟩,⟨Z1817,(R (R Z5191 u63 63) u86 86),Z1817,Z1817⟩,⟨(R Z2501 u128 128),Z6038,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3357,Z7096,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7180,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z4554 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R Z5274 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2600,Z6130,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3690,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),(R Z4717 u63 63),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2018,Z5562,Z2018,Z2018⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z436,Z3859,(R Z7649 u47 47),Z436⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z4843 u14 14) u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨Z2898,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4166 u86 86),Z7818,(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1653 96),(R (R Z5072 u63 63) u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,Z5832,Z2346,Z2346⟩,⟨Z3094,(R (R Z6958 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3534,Z7220,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z4598,Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z5297 u63 63),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2645,Z6206,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z290 15),Z3727,(R Z7450 u47 47),(R u15 Z290 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z4764 u14 14) u78 78) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z5658,Z2044,Z2044⟩,⟨Z2753,(R (R Z6490 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z3978 u14 14) u78 78) u86 86),Z7700,(R u91 Z535 91)⟩,⟨(R u96 Z1439 96),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2239 u123 123),(R Z5758 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2926 57),Z6740,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4245,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1723,(R (R Z5149 u86 86) u106 106),Z1723,Z1723⟩,⟨Z2433,(R Z5859 u63 63),Z2433,Z2433⟩,⟨(R Z3180 u64 64),(R Z7005 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3582,(R (R Z7282 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1146,Z4633,Z1146,Z1146⟩,⟨Z1963,Z5390,Z1963,Z1963⟩,⟨Z2681,(R Z6284 u47 47),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z341 4),Z3763,(R Z7480 u47 47),(R u4 Z341 4)⟩,⟨Z1313,(R (R Z4782 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2070,Z5684,Z2070,Z2070⟩,⟨(R u117 Z2787 117),Z6562,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4016 u14 14) u78 78),(R (R Z7758 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1499,(R (R (R Z4875 u14 14) u63 63) u78 78),Z1499,Z1499⟩,⟨Z2266,(R (R Z5782 u63 63) u106 106),Z2266,Z2266⟩,⟨(R u57 Z2947 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4413,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1788,(R Z5174 u86 86),Z1788,Z1788⟩,⟨(R (R Z2479 u47 47) u64 64),Z5974,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R (R Z7352 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1175,Z4681,Z1175,Z1175⟩,⟨Z1990,(R Z5532 u106 106),Z1990,Z1990⟩,⟨Z2707,(R (R Z6346 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z379 68),Z3806,(R (R Z7545 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1338,(R (R Z4815 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u121 Z2121 121),(R Z5712 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),Z6654,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4040 u14 14) u78 78),(R (R Z7790 u64 64) u128 128),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z4891 u14 14) u78 78),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2295,Z5808,Z2295,Z2295⟩,⟨(R Z2998 u106 106),Z6917,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4512 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5223,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2505 u128 128),Z6062,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3375,(R Z7125 u47 47),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z7186,(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4570 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5281,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2606,Z6146,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z219 65),Z3707,Z7412,(R u65 Z219 65)⟩,⟨Z1218,(R Z4726 u63 63),Z1218,Z1218⟩,⟨Z2024,Z5568,Z2024,Z2024⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3866,(R (R Z7666 u64 64) u128 128),(R Z462 u14 14)⟩,⟨(R Z1418 u27 27),(R (R Z4847 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2215 u47 47),Z5735,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2907 u128 128),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4185 u63 63) u86 86),(R (R Z7826 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5082 u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2382,(R Z5837 u63 63),Z2382,Z2382⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z6979 u47 47),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,(R Z7245 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z4605,Z1093,Z1093⟩,⟨(R Z1945 u46 46),(R Z5306 u63 63),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2661 u123 123),(R Z6222 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z311,Z3733,(R Z7458 u47 47),Z311⟩,⟨(R u121 Z1279 121),(R (R Z4768 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2053,(R Z5662 u63 63),Z2053,Z2053⟩,⟨(R u53 Z2757 53),Z6498,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3985 u14 14) u78 78),(R Z7724 u47 47),(R u4 Z551 4)⟩,⟨Z1471,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1471,Z1471⟩,⟨Z2243,(R Z5765 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2931 121),Z6781,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z859,(R Z4275 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),Z859⟩,⟨Z1735,(R (R Z5153 u86 86) u106 106),Z1735,Z1735⟩,⟨Z2441,Z5864,Z2441,Z2441⟩,⟨Z3201,(R Z7013 u47 47),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3589,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1155,Z4643,Z1155,Z1155⟩,⟨Z1967,(R Z5407 u63 63),Z1967,Z1967⟩,⟨Z2692,Z6298,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z351 4),Z3780,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1322,(R (R Z4788 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2076,(R Z5692 u63 63),Z2076,Z2076⟩,⟨(R u53 Z2809 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4025 u14 14) u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1509,(R (R Z4879 u14 14) u78 78),Z1509,Z1509⟩,⟨Z2274,(R Z5786 u106 106),Z2274,Z2274⟩,⟨(R u57 Z2951 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4474 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1802,(R Z5180 u86 86),Z1802,Z1802⟩,⟨Z2484,Z6002,Z2484,Z2484⟩,⟨Z3325,(R (R Z7067 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3649,(R Z7366 u46 46),(R u68 Z172 68)⟩,⟨Z1179,(R Z4690 u63 63),Z1179,Z1179⟩,⟨(R Z2001 u47 47),(R Z5542 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2714,Z6358,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u91 Z1370 91),(R (R Z4819 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2128 121),(R (R Z5716 u63 63) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,(R (R Z6669 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4045 u14 14) u63 63) u78 78),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z651 u79 79)⟩,⟨Z1594,(R (R Z4895 u14 14) u78 78),Z1594,Z1594⟩,⟨(R Z2320 u46 46),Z5814,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3052,(R Z6928 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z987 4),Z4522,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5255,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6082,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R Z7142 u47 47),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R (R Z7162 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),Z4538,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5263,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,(R (R Z6098 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),Z3675,(R (R Z7382 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1189,(R Z4705 u63 63),Z1189,Z1189⟩,⟨Z2008,(R (R Z5550 u63 63) u106 106),Z2008,Z2008⟩,⟨(R u53 Z2724 53),Z6378,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3833,(R Z7594 u47 47),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),(R (R Z4824 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2158 u46 46),Z5723,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2881 u64 64),(R Z6677 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4125 u86 86),Z7806,(R u15 Z711 15)⟩,⟨(R u96 Z1637 96),(R (R (R Z4900 u14 14) u63 63) u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2328,Z5821,Z2328,Z2328⟩,⟨(R Z3073 u64 64),Z6938,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z7195,(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R Z4579 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5286,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2613,(R (R Z6168 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨Z251,Z3716,(R Z7431 u47 47),Z251⟩,⟨(R u57 Z1242 57),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2029,(R Z5583 u63 63),Z2029,Z2029⟩,⟨(R u117 Z2745 117),Z6462,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3876,(R (R Z7682 u46 46) u47 47),(R Z490 u106 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4852 u14 14) u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2222,(R Z5746 u63 63),Z2222,Z2222⟩,⟨(R u57 Z2914 57),Z6722,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z811,Z4209,(R Z7833 u46 46),Z811⟩,⟨(R u65 Z1692 65),(R (R Z5128 u86 86) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2398 u78 78),Z5847,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3560,(R Z7261 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z4613,Z1101,Z1101⟩,⟨Z1951,(R Z5311 u63 63),Z1951,Z1951⟩,⟨Z2670,Z6242,Z2670,Z2670⟩⟩,⟨⟨Z330,Z3741,(R Z7464 u46 46),Z330⟩,⟨Z1294,(R (R Z4775 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2059,(R Z5669 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2762 53),(R Z6518 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4001 u14 14) u78 78),(R Z7738 u47 47),(R u4 Z561 4)⟩,⟨Z1481,(R (R Z4868 u14 14) u78 78),Z1481,Z1481⟩,⟨Z2250,(R Z5772 u106 106),Z2250,Z2250⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4310 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1761,(R Z5162 u86 86),Z1761,Z1761⟩,⟨(R Z2452 u79 79),(R Z5871 u63 63),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3206 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,Z7302,(R u68 Z161 68)⟩,⟨Z1162,Z4658,Z1162,Z1162⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨Z2699,Z6318,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z366 68),Z3787,Z7513,(R u68 Z366 68)⟩,⟨Z1330,(R (R Z4793 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2081,(R Z5704 u63 63),Z2081,Z2081⟩,⟨(R u117 Z2833 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4033 u14 14) u78 78),Z7782,(R u15 Z614 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z4884 u14 14) u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2287,Z5794,Z2287,Z2287⟩,⟨(R u57 Z2956 57),Z6902,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4490,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,(R (R Z5186 u63 63) u86 86),Z1814,Z1814⟩,⟨Z2493,(R (R Z6026 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3352,Z7086,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3460,(R (R Z7172 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z4549 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R Z5269 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2584,Z6114,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z206 65),Z3683,(R Z7389 u47 47),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),Z4713,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2012,Z5557,Z2012,Z2012⟩,⟨(R u53 Z2731 53),Z6402,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3840,(R (R Z7632 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4840 u14 14) u78 78),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2162 u46 46),Z5727,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2892,(R (R Z6686 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z719 15),(R Z4145 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u15 Z719 15)⟩,⟨(R u96 Z1644 96),(R Z5057 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨(R Z3078 u64 64),(R Z6943 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7200,(R u65 Z32 65)⟩,⟨Z1081,(R (R Z4586 u63 63) u106 106),Z1081,Z1081⟩,⟨(R u117 Z1909 117),(R Z5291 u63 63),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2635,Z6182,Z2635,Z2635⟩⟩,⟨⟨(R Z277 u86 86),Z3722,Z7442,(R Z277 u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2034,(R Z5653 u106 106),Z2034,Z2034⟩,⟨(R u117 Z2750 117),(R Z6478 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3881,(R (R Z7687 u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R u96 Z1431 96),(R (R Z4856 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2233,(R Z5752 u63 63),Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4230,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z823 1)⟩,⟨Z1706,(R Z5144 u86 86),Z1706,Z1706⟩,⟨Z2429,Z5855,Z2429,Z2429⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7001,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3568,(R (R Z7271 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z4625,Z1134,Z1134⟩,⟨Z1959,Z5369,Z1959,Z1959⟩,⟨Z2677,Z6270,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3760,(R (R Z7473 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1305,(R (R Z4779 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2064,Z5677,Z2064,Z2064⟩,⟨(R u117 Z2782 117),Z6542,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R (R Z7753 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1496,(R (R Z4872 u14 14) u78 78),Z1496,Z1496⟩,⟨Z2255,(R Z5777 u106 106),Z2255,Z2255⟩,⟨(R u121 Z2944 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z916 u86 86),Z4397,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1765,(R Z5168 u86 86),Z1765,Z1765⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5962,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3257,(R (R Z7031 u46 46) u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3633,Z7318,(R u68 Z165 68)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨Z1977,Z5525,Z1977,Z1977⟩,⟨Z2704,(R Z6334 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R (R Z7538 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1335,(R (R Z4797 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u57 Z2089 57),(R Z5708 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2843 117),(R Z6642 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z644,(R (R Z4037 u14 14) u78 78),(R Z7787 u46 46),Z644⟩,⟨(R u96 Z1581 96),(R (R (R Z4888 u14 14) u63 63) u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2292 u106 106),(R Z5801 u63 63),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2977 121),(R Z6913 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4509 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R (R Z5192 u63 63) u86 86),Z1818,Z1818⟩,⟨Z2502,Z6042,Z2502,Z2502⟩,⟨Z3359,(R Z7114 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7183,(R u65 Z20 65)⟩,⟨Z1023,(R Z4557 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5275 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2601,Z6134,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3691,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1215,(R Z4719 u63 63),Z1215,Z1215⟩,⟨Z2020,Z5564,Z2020,Z2020⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z440,Z3860,(R (R Z7651 u64 64) u128 128),Z440⟩,⟨Z1394,(R (R Z4844 u14 14) u78 78),Z1394,Z1394⟩,⟨(R Z2210 u47 47),(R Z5731 u63 63),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2901,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4173 u86 86),Z7821,(R (R u15 Z731 15) u47 47)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5076 u86 86),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2347,Z5833,Z2347,Z2347⟩,⟨Z3098,Z6965,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3536,(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z4601,Z1090,Z1090⟩,⟨(R u117 Z1917 117),Z5301,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2646,Z6210,Z2646,Z2646⟩⟩,⟨⟨(R u15 Z301 15),Z3729,(R (R Z7452 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4765 u14 14) u78 78) u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2046,Z5659,Z2046,Z2046⟩,⟨(R u53 Z2754 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z3979 u14 14) u78 78) u86 86),(R Z7702 u47 47),(R Z541 u79 79)⟩,⟨Z1447,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1447,Z1447⟩,⟨(R Z2240 u123 123),(R Z5759 u106 106),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2927 57),Z6746,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4249 u63 63),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1726,(R (R Z5150 u86 86) u106 106),Z1726,Z1726⟩,⟨Z2435,Z5860,Z2435,Z2435⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7006 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3583,(R Z7284 u47 47),(R u4 Z152 4)⟩,⟨Z1151,Z4634,Z1151,Z1151⟩,⟨Z1964,Z5393,Z1964,Z1964⟩,⟨Z2683,(R (R Z6290 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z345 4),Z3775,(R (R Z7482 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1316,(R (R (R Z4783 u14 14) u63 63) u78 78),Z1316,Z1316⟩,⟨Z2071,(R Z5686 u63 63),Z2071,Z2071⟩,⟨(R Z2805 u86 86),(R (R Z6565 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4017 u14 14) u78 78),(R Z7759 u46 46),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z4876 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2267,(R Z5783 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2948 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z940,(R Z4417 u63 63),Z940,Z940⟩,⟨Z1789,(R (R Z5177 u63 63) u86 86),Z1789,Z1789⟩,⟨(R (R Z2480 u46 46) u64 64),Z5978,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3263 u123 123),Z7038,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R Z7359 u47 47),(R u68 Z169 68)⟩,⟨Z1176,Z4683,Z1176,Z1176⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2709,(R (R Z6348 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z384,Z3808,(R (R Z7556 u64 64) u128 128),Z384⟩,⟨Z1339,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R Z5713 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),(R Z6658 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4041 u14 14) u78 78),(R (R Z7791 u46 46) u47 47),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1588 96),(R (R Z4892 u14 14) u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5810 u63 63),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 Z3001 57),Z6923,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4513 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5247,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2506 u128 128),Z6074,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3376,(R (R Z7127 u64 64) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3477,(R (R Z7187 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z4573 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5282,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2607,Z6150,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3708,Z7416,Z225⟩,⟨(R u96 Z1226 96),(R Z4727 u63 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2025,Z5575,Z2025,Z2025⟩,⟨(R u117 Z2741 117),Z6442,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,Z3868,(R (R Z7672 u64 64) u128 128),Z464⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z4848 u14 14) u63 63) u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2216,(R Z5737 u63 63),Z2216,Z2216⟩,⟨Z2908,(R (R Z6710 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4187 u63 63) u86 86),(R (R Z7827 u46 46) u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5087 u63 63) u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2388,Z5838,Z2388,Z2388⟩,⟨(R Z3102 u123 123),Z6980,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3542,(R (R Z7247 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1096,Z4606,Z1096,Z1096⟩,⟨Z1947,Z5307,Z1947,Z1947⟩,⟨(R Z2665 u123 123),Z6226,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z317,Z3735,Z7459,Z317⟩,⟨(R u121 Z1280 121),(R (R Z4770 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5663 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2758 53),Z6506,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3986 u14 14) u78 78),(R (R Z7726 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1472,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1472,Z1472⟩,⟨Z2244,(R Z5766 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z864,Z4289,Z864,Z864⟩,⟨Z1736,(R (R Z5154 u86 86) u106 106),Z1736,Z1736⟩,⟨Z2444,(R Z5865 u63 63),Z2444,Z2444⟩,⟨Z3202,(R (R Z7015 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1156,(R Z4645 u63 63),Z1156,Z1156⟩,⟨Z1968,(R Z5411 u63 63),Z1968,Z1968⟩,⟨Z2693,Z6302,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z352 4),Z3782,(R (R Z7488 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1325,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1325,Z1325⟩,⟨Z2077,Z5698,Z2077,Z2077⟩,⟨(R u53 Z2810 53),Z6577,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4026 u14 14) u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1518,(R (R Z4880 u14 14) u78 78),Z1518,Z1518⟩,⟨Z2275,Z5789,Z2275,Z2275⟩,⟨(R u57 Z2952 57),(R Z6897 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4478,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1803,(R Z5181 u86 86),Z1803,Z1803⟩,⟨Z2485,Z6006,Z2485,Z2485⟩,⟨Z3331,Z7071,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3651,(R Z7367 u47 47),(R u68 Z173 68)⟩,⟨Z1180,(R Z4692 u63 63),Z1180,Z1180⟩,⟨(R Z2002 u47 47),(R Z5543 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2715,Z6362,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z395 1),Z3828,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u91 Z1372 91),(R (R Z4820 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2131 u106 106),Z5717,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2865,(R (R Z6670 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4046 u14 14) u63 63) u78 78),(R (R Z7796 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u91 Z1597 91),(R (R Z4896 u14 14) u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2321 u47 47),(R Z5816 u63 63),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3060,(R Z6929 u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z989 4),Z4529,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5257 u63 63),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6085 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R (R Z7144 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R Z7164 u47 47),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),Z4541,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5264,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2576,(R (R Z6100 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z181 1),Z3677,(R Z7384 u46 46),(R u1 Z181 1)⟩,⟨Z1192,(R Z4706 u63 63),Z1192,Z1192⟩,⟨Z2009,Z5551,Z2009,Z2009⟩,⟨(R u53 Z2725 53),Z6382,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3835,(R (R Z7596 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z4825 u14 14) u63 63) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2159 u46 46),(R Z5724 u63 63),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2883 u64 64),(R Z6678 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4126 u86 86),(R (R Z7807 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u96 Z1638 96),(R (R Z4901 u14 14) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2330,(R Z5822 u63 63),Z2330,Z2330⟩,⟨(R Z3074 u64 64),Z6940,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z7197,(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z4581 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1903 117),Z5288,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2622,Z6170,Z2622,Z2622⟩⟩,⟨⟨(R Z254 u14 14),Z3718,(R (R Z7433 u64 64) u128 128),(R Z254 u14 14)⟩,⟨(R u57 Z1253 57),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2030,Z5584,Z2030,Z2030⟩,⟨(R u117 Z2747 117),Z6466,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3877,(R Z7683 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z4853 u14 14) u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨(R u57 Z2916 57),Z6725,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4217,(R (R Z7836 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5137 u63 63) u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5849 u63 63),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6998 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3563,(R Z7262 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z4615,Z1129,Z1129⟩,⟨Z1952,(R Z5312 u63 63),Z1952,Z1952⟩,⟨Z2671,Z6250,Z2671,Z2671⟩⟩,⟨⟨(R Z332 u79 79),Z3756,(R (R Z7467 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1299,(R (R Z4776 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2060,(R Z5670 u106 106),Z2060,Z2060⟩,⟨(R u53 Z2763 53),(R Z6522 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4002 u14 14) u78 78),(R (R Z7740 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1485,(R (R Z4869 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2252,(R (R Z5773 u63 63) u106 106),Z2252,Z2252⟩,⟨(R u121 Z2941 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4311 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1762 u106 106),(R (R Z5164 u63 63) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2453 u79 79),(R Z5872 u63 63),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R Z3207 u128 128),(R Z7027 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R Z7303 u46 46),(R u68 Z162 68)⟩,⟨Z1163,Z4674,Z1163,Z1163⟩,⟨Z1974,(R Z5522 u106 106),Z1974,Z1974⟩,⟨Z2700,Z6322,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z367 68),Z3789,(R Z7518 u46 46),(R u68 Z367 68)⟩,⟨Z1332,(R (R Z4794 u14 14) u78 78),Z1332,Z1332⟩,⟨Z2082,Z5705,Z2082,Z2082⟩,⟨(R u117 Z2834 117),Z6630,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4034 u14 14) u78 78),(R Z7783 u46 46),(R u15 Z615 15)⟩,⟨Z1553,(R (R Z4885 u14 14) u78 78),Z1553,Z1553⟩,⟨(R Z2289 u106 106),(R Z5795 u63 63),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2973 121),Z6908,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z961 91),Z4494,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1815,(R (R Z5189 u63 63) u86 86),Z1815,Z1815⟩,⟨Z2495,Z6030,Z2495,Z2495⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,Z7173,(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z4550 u63 63),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R Z5270 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2585,Z6122,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R (R Z7391 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),Z4714,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2013,(R Z5558 u63 63),Z2013,Z2013⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R Z7639 u46 46),(R u65 Z430 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z4841 u14 14) u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2189,Z5728,Z2189,Z2189⟩,⟨Z2895,(R (R Z6688 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4151 u86 86) u106 106),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u96 Z1646 96),(R (R Z5063 u86 86) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,Z5830,Z2344,Z2344⟩,⟨Z3092,(R (R Z6945 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3530,(R (R Z7201 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1082,Z4589,Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5294,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2637,Z6186,Z2637,Z2637⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3725,(R (R Z7443 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R (R (R Z4760 u14 14) u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2035,Z5656,Z2035,Z2035⟩,⟨(R u117 Z2751 117),Z6486,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u91 Z522 91),(R Z3970 u63 63),Z7688,(R u91 Z522 91)⟩,⟨(R u96 Z1433 96),(R (R Z4857 u14 14) u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2236 u123 123),(R Z5753 u106 106),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2921 57),Z6733,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4237,(R (R Z7842 u64 64) u128 128),(R u1 Z825 1)⟩,⟨Z1712,(R (R Z5147 u63 63) u86 86),Z1712,Z1712⟩,⟨Z2430,(R Z5856 u63 63),Z2430,Z2430⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3569,(R (R Z7277 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z4626,Z1135,Z1135⟩,⟨Z1961,(R Z5378 u106 106),Z1961,Z1961⟩,⟨Z2678,Z6274,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z339 4),Z3761,(R Z7475 u46 46),(R u4 Z339 4)⟩,⟨Z1310,(R (R Z4780 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2065,(R Z5679 u63 63),Z2065,Z2065⟩,⟨(R u117 Z2784 117),Z6546,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R Z7755 u46 46),(R u68 Z577 68)⟩,⟨Z1497,(R (R Z4873 u14 14) u78 78),Z1497,Z1497⟩,⟨Z2258,(R Z5779 u106 106),Z2258,Z2258⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z6862 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z917,Z4398,Z917,Z917⟩,⟨Z1782,(R Z5169 u86 86),Z1782,Z1782⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5966,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3635,(R Z7340 u47 47),(R u68 Z166 68)⟩,⟨Z1169,Z4679,Z1169,Z1169⟩,⟨Z1978,Z5528,Z1978,Z1978⟩,⟨Z2705,(R Z6338 u47 47),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z377 68),Z3803,Z7540,(R u68 Z377 68)⟩,⟨Z1336,(R (R (R Z4798 u14 14) u63 63) u78 78),Z1336,Z1336⟩,⟨(R u57 Z2095 57),(R Z5709 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2844 117),Z6646,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z645,(R (R Z4038 u14 14) u78 78),(R Z7788 u47 47),Z645⟩,⟨(R u96 Z1583 96),(R (R Z4889 u14 14) u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2293,Z5802,Z2293,Z2293⟩,⟨(R u121 Z2979 121),(R Z6914 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4510 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5204,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2503 u128 128),Z6050,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3372,(R (R Z7117 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R Z7184 u46 46),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z4565 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R (R Z5276 u63 63) u106 106),Z1871,Z1871⟩,⟨Z2602,Z6142,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3692,(R (R Z7397 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),Z4721,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2021,(R Z5565 u63 63),Z2021,Z2021⟩,⟨(R u117 Z2738 117),Z6425,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z456,Z3861,(R (R Z7659 u64 64) u128 128),Z456⟩,⟨Z1409,(R (R Z4845 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2212 u47 47),Z5733,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2904,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z758,(R Z4175 u86 86),(R (R Z7822 u64 64) u128 128),Z758⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5077 u86 86),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2376,(R Z5834 u63 63),Z2376,Z2376⟩,⟨(R (R Z3099 u123 123) u128 128),Z6969,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,(R Z7235 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨Z2649,Z6214,Z2649,Z2649⟩⟩,⟨⟨Z304,Z3730,Z7456,Z304⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2050,Z5660,Z2050,Z2050⟩,⟨(R u53 Z2755 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,(R (R (R Z3980 u14 14) u78 78) u86 86),(R (R Z7704 u64 64) u128 128),Z546⟩,⟨Z1450,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1450,Z1450⟩,⟨(R Z2241 u123 123),(R (R Z5760 u63 63) u106 106),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2928 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4258,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1729,(R (R Z5151 u86 86) u106 106),Z1729,Z1729⟩,⟨Z2438,(R Z5861 u63 63),Z2438,Z2438⟩,⟨(R (R Z3182 u46 46) u64 64),Z7007,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3585,(R (R Z7286 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1152,Z4637,Z1152,Z1152⟩,⟨Z1965,(R Z5396 u63 63),Z1965,Z1965⟩,⟨Z2684,(R (R Z6292 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z346 4),Z3776,(R (R Z7483 u46 46) u47 47),(R u4 Z346 4)⟩,⟨Z1317,(R (R Z4785 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2072,Z5689,Z2072,Z2072⟩,⟨Z2806,(R (R Z6566 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4018 u14 14) u78 78),(R Z7760 u47 47),(R u68 Z586 68)⟩,⟨Z1505,(R (R Z4877 u14 14) u78 78),Z1505,Z1505⟩,⟨Z2268,(R Z5784 u106 106),Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4470,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1790,(R Z5178 u86 86),Z1790,Z1790⟩,⟨Z2481,Z5986,Z2481,Z2481⟩,⟨Z3317,Z7042,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R (R Z7361 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1177,Z4685,Z1177,Z1177⟩,⟨(R Z1998 u47 47),Z5538,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2710,Z6350,Z2710,Z2710⟩⟩,⟨⟨Z387,Z3823,(R (R Z7560 u64 64) u128 128),Z387⟩,⟨Z1340,(R (R Z4817 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z5714 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),(R Z6662 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4042 u14 14) u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z649 u78 78) u79 79)⟩,⟨(R u91 Z1590 91),(R (R (R Z4893 u14 14) u63 63) u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5812,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 Z3002 57),Z6924,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4514 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5248 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6077,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,Z7128,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7191,(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R Z4574 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),Z5283,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2608,(R Z6158 u47 47),Z2608,Z2608⟩⟩,⟨⟨Z228,Z3710,Z7421,Z228⟩,⟨(R u96 Z1228 96),(R Z4729 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2026,(R Z5576 u63 63),Z2026,Z2026⟩,⟨(R u117 Z2742 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3873,(R (R Z7677 u64 64) u128 128),(R Z466 u14 14)⟩,⟨(R Z1420 u32 32),(R (R (R Z4849 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2217,Z5739,Z2217,Z2217⟩,⟨(R Z2909 u128 128),Z6713,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4197,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u96 Z803 96)⟩,⟨Z1659,(R Z5109 u86 86),Z1659,Z1659⟩,⟨(R Z2395 u106 106),(R Z5842 u63 63),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3546,(R Z7254 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1098,Z4607,Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z5308,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2666,(R (R Z6232 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z323,Z3737,(R (R Z7460 u64 64) u128 128),Z323⟩,⟨Z1288,(R (R Z4772 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2056,(R Z5664 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z6509,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3988 u14 14) u78 78),(R Z7728 u46 46),(R u4 Z555 4)⟩,⟨Z1473,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1473,Z1473⟩,⟨Z2245,(R (R Z5767 u63 63) u106 106),Z2245,Z2245⟩,⟨(R u121 Z2933 121),(R Z6789 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z879,Z4291,Z879,Z879⟩,⟨Z1744,(R (R (R Z5156 u63 63) u86 86) u106 106),Z1744,Z1744⟩,⟨(R Z2449 u79 79),(R Z5867 u63 63),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3203,(R Z7018 u46 46),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,(R (R Z7292 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1158,(R Z4646 u63 63),Z1158,Z1158⟩,⟨Z1970,(R Z5414 u63 63),Z1970,Z1970⟩,⟨Z2694,Z6306,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z353 4),Z3783,(R (R Z7500 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1326,(R (R Z4790 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2078,Z5699,Z2078,Z2078⟩,⟨(R u53 Z2818 53),Z6578,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4028 u14 14) u78 78),(R (R Z7768 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1527 96),(R (R Z4881 u14 14) u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨(R u57 Z2953 57),Z6899,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4481,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1805,(R (R Z5182 u63 63) u86 86),Z1805,Z1805⟩,⟨Z2487,Z6010,Z2487,Z2487⟩,⟨Z3337,(R Z7078 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3671,Z7368,(R u68 Z174 68)⟩,⟨Z1181,Z4696,Z1181,Z1181⟩,⟨(R Z2003 u47 47),(R Z5547 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2716,Z6366,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z404 1),Z3829,(R (R Z7566 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R u91 Z1373 91),(R (R Z4821 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2138,Z5719,Z2138,Z2138⟩,⟨Z2871,(R (R Z6672 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4047 u14 14) u63 63) u78 78),(R Z7800 u47 47),(R u15 Z707 15)⟩,⟨(R u96 Z1633 96),(R (R (R Z4897 u14 14) u63 63) u78 78),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2322,Z5818,Z2322,Z2322⟩,⟨Z3061,(R (R Z6931 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z990 4),Z4530,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5258 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6086 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R (R Z7151 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),Z4542,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z5267 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,Z6106,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z182 1),Z3680,(R (R Z7387 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1195,(R Z4707 u63 63),Z1195,Z1195⟩,⟨Z2010,Z5552,Z2010,Z2010⟩,⟨(R u53 Z2728 53),Z6394,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R (R Z7604 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),(R (R Z4838 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2160,Z5725,Z2160,Z2160⟩,⟨(R Z2884 u64 64),(R Z6679 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4133 u86 86),(R Z7809 u47 47),(R u15 Z716 15)⟩,⟨(R u96 Z1640 96),(R (R (R Z4902 u14 14) u63 63) u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2334,Z5824,Z2334,Z2334⟩,⟨(R Z3075 u64 64),Z6941,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z7198 u46 46),(R u65 Z30 65)⟩,⟨Z1077,(R Z4583 u106 106),Z1077,Z1077⟩,⟨(R u117 Z1905 117),Z5289,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2623,Z6174,Z2623,Z2623⟩⟩,⟨⟨Z258,Z3719,(R Z7440 u46 46),Z258⟩,⟨(R u57 Z1254 57),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2032,(R Z5585 u63 63),Z2032,Z2032⟩,⟨(R u117 Z2748 117),Z6470,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3878,(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z4854 u14 14) u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2228,(R Z5749 u63 63),Z2228,Z2228⟩,⟨(R u57 Z2917 57),(R Z6727 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4221,(R (R Z7837 u46 46) u47 47),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R Z5138 u86 86) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5850,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6999,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3564,Z7263,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R Z4617 u63 63),Z1130,Z1130⟩,⟨Z1954,(R Z5339 u63 63),Z1954,Z1954⟩,⟨Z2672,Z6254,Z2672,Z2672⟩⟩,⟨⟨(R Z333 u79 79),Z3758,Z7468,(R Z333 u79 79)⟩,⟨Z1300,(R (R Z4777 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2061,(R (R Z5671 u63 63) u106 106),Z2061,Z2061⟩,⟨(R u117 Z2780 117),Z6526,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4004 u14 14) u78 78),(R Z7744 u46 46),(R u4 Z564 4)⟩,⟨Z1487,(R (R Z4870 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2253,(R Z5774 u106 106),Z2253,Z2253⟩,⟨(R u121 Z2942 121),(R Z6844 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z914,Z4373,Z914,Z914⟩,⟨(R Z1763 u106 106),(R Z5165 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2454,Z5954,Z2454,Z2454⟩,⟨(R Z3208 u128 128),(R Z7028 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R Z7304 u47 47),(R u68 Z163 68)⟩,⟨Z1165,Z4676,Z1165,Z1165⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨Z2701,Z6326,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z371 68),Z3791,Z7522,(R u68 Z371 68)⟩,⟨Z1333,(R (R Z4795 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2083,(R Z5706 u63 63),Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z6634,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z618,(R (R Z4035 u14 14) u78 78),(R Z7784 u47 47),Z618⟩,⟨(R u15 Z1567 15),(R (R Z4886 u14 14) u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2290 u106 106),Z5797,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2974 121),Z6909,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z966,Z4498,Z966,Z966⟩,⟨Z1816,(R Z5190 u86 86),Z1816,Z1816⟩,⟨Z2498,Z6034,Z2498,Z2498⟩,⟨Z3355,(R Z7091 u46 46),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,Z7179,(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),(R Z4551 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R Z5273 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2599,Z6126,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R (R Z7392 u46 46) u47 47),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),Z4715,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2014,Z5559,Z2014,Z2014⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R (R Z7642 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z4842 u14 14) u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2191,Z5729,Z2191,Z2191⟩,⟨Z2897,(R (R Z6690 u46 46) u47 47),Z2897,Z2897⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4165 u86 86),(R (R Z7817 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨(R u96 Z1649 96),(R Z5067 u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2345,(R Z5831 u63 63),Z2345,Z2345⟩,⟨Z3093,Z6957,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z7216,(R u65 Z34 65)⟩,⟨Z1087,Z4597,Z1087,Z1087⟩,⟨(R u117 Z1913 117),Z5295,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2639,Z6194,Z2639,Z2639⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3726,(R Z7449 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,Z5657,Z2038,Z2038⟩,⟨(R u117 Z2752 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R (R Z3977 u14 14) u78 78) u86 86),(R (R Z7696 u64 64) u128 128),(R u91 Z529 91)⟩,⟨(R u96 Z1438 96),(R (R (R Z4858 u14 14) u63 63) u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2238 u123 123),(R Z5757 u106 106),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2922 57),Z6734,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z833,Z4238,(R (R Z7843 u46 46) u47 47),Z833⟩,⟨Z1720,(R (R Z5148 u86 86) u106 106),Z1720,Z1720⟩,⟨Z2432,Z5858,Z2432,Z2432⟩,⟨(R (R Z3179 u46 46) u64 64),Z7004,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,(R Z7279 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z4630,Z1137,Z1137⟩,⟨Z1962,(R (R Z5381 u63 63) u106 106),Z1962,Z1962⟩,⟨Z2680,(R Z6282 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3762,(R (R Z7478 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1311,(R (R Z4781 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2066,Z5682,Z2066,Z2066⟩,⟨(R u117 Z2785 117),Z6550,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R Z7756 u47 47),(R u68 Z580 68)⟩,⟨Z1498,(R (R Z4874 u14 14) u78 78),Z1498,Z1498⟩,⟨Z2264,(R Z5780 u106 106),Z2264,Z2264⟩,⟨Z2946,(R Z6866 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z924,Z4406,Z924,Z924⟩,⟨Z1787,(R (R Z5171 u63 63) u86 86),Z1787,Z1787⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5970,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3637,(R (R Z7342 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1172,Z4680,Z1172,Z1172⟩,⟨Z1984,(R Z5531 u63 63),Z1984,Z1984⟩,⟨Z2706,Z6342,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z378 68),Z3805,(R Z7542 u46 46),(R u68 Z378 68)⟩,⟨Z1337,(R (R Z4814 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u57 Z2102 57),(R Z5710 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4039 u14 14) u78 78),Z7789,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z4890 u14 14) u78 78),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R Z2294 u106 106),Z5807,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2981 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4511 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5207 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2504 u128 128),Z6054,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3373,Z7119,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R Z7185 u47 47),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R Z4566 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5277,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2604,Z6145,Z2604,Z2604⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R (R Z7410 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),(R Z4725 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2023,Z5567,Z2023,Z2023⟩,⟨(R u117 Z2739 117),Z6426,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3862,(R Z7663 u46 46),(R Z461 u14 14)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4846 u14 14) u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2213,Z5734,Z2213,Z2213⟩,⟨(R Z2906 u128 128),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4177 u86 86),(R Z7823 u46 46),(R u15 Z765 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5078 u86 86) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2377,Z5835,Z2377,Z2377⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3539,(R (R Z7237 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1092,Z4604,Z1092,Z1092⟩,⟨Z1937,Z5304,Z1937,Z1937⟩,⟨(R Z2660 u123 123),(R Z6218 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z310,Z3732,(R Z7457 u46 46),Z310⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z4767 u14 14) u63 63) u78 78) u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2052,Z5661,Z2052,Z2052⟩,⟨(R u53 Z2756 53),Z6494,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3984 u14 14) u78 78),(R (R Z7711 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1469,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1469,Z1469⟩,⟨Z2242,(R Z5764 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2929 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4265,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1734,(R (R Z5152 u86 86) u106 106),Z1734,Z1734⟩,⟨Z2439,(R Z5862 u63 63),Z2439,Z2439⟩,⟨(R Z3183 u46 46),(R (R Z7008 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3586,(R (R Z7287 u46 46) u47 47),(R u4 Z154 4)⟩,⟨Z1153,Z4641,Z1153,Z1153⟩,⟨Z1966,Z5399,Z1966,Z1966⟩,⟨Z2690,Z6294,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1319,(R (R Z4787 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2073,Z5690,Z2073,Z2073⟩,⟨(R u53 Z2807 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4022 u14 14) u78 78),(R (R Z7762 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1507,(R (R Z4878 u14 14) u78 78),Z1507,Z1507⟩,⟨Z2273,(R (R Z5785 u63 63) u106 106),Z2273,Z2273⟩,⟨(R u57 Z2950 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4473 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1796,(R Z5179 u86 86),Z1796,Z1796⟩,⟨Z2482,Z5994,Z2482,Z2482⟩,⟨Z3321,(R (R Z7052 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3645,Z7365,(R u68 Z171 68)⟩,⟨Z1178,(R Z4689 u63 63),Z1178,Z1178⟩,⟨Z2000,(R Z5541 u63 63),Z2000,Z2000⟩,⟨Z2713,Z6354,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R Z7562 u46 46),(R u1 Z389 1)⟩,⟨(R u91 Z1368 91),(R (R Z4818 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2126 121),(R Z5715 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2857,Z6666,Z2857,Z2857⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4044 u14 14) u78 78),(R Z7794 u47 47),(R Z650 u78 78)⟩,⟨(R u91 Z1592 91),(R (R Z4894 u14 14) u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5813 u63 63),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 Z3013 57),Z6927,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4521,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5251,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R (R Z7136 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7193,(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R Z4575 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),(R Z5284 u63 63),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2609,Z6162,Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3712,(R (R Z7422 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R Z1231 u86 86),(R (R (R Z4751 u14 14) u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2027,(R Z5580 u63 63),Z2027,Z2027⟩,⟨(R u117 Z2743 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3874,(R Z7678 u46 46),(R Z487 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4850 u14 14) u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨(R Z2910 u128 128),Z6716,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4198,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u1 Z1663 1),(R Z5112 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5843,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6989 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3550,(R (R Z7256 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,Z4608,Z1099,Z1099⟩,⟨(R Z1949 u46 46),(R Z5309 u63 63),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2667,Z6234,Z2667,Z2667⟩⟩,⟨⟨(R Z328 u79 79),Z3738,Z7461,(R Z328 u79 79)⟩,⟨Z1290,(R (R Z4773 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2057,(R Z5667 u106 106),Z2057,Z2057⟩,⟨(R u53 Z2760 53),Z6510,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3993 u14 14) u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1476,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1476,Z1476⟩,⟨Z2246,(R Z5770 u106 106),Z2246,Z2246⟩,⟨(R u121 Z2934 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z882,Z4303,Z882,Z882⟩,⟨Z1750,(R Z5159 u86 86),Z1750,Z1750⟩,⟨(R Z2450 u79 79),(R Z5868 u63 63),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3204,(R Z7019 u47 47),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3594,Z7298,(R u68 Z159 68)⟩,⟨Z1160,(R Z4647 u63 63),Z1160,Z1160⟩,⟨Z1971,(R Z5416 u63 63),Z1971,Z1971⟩,⟨Z2697,Z6310,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z361 68),Z3784,(R Z7508 u46 46),(R u68 Z361 68)⟩,⟨Z1327,(R (R Z4791 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2079,Z5700,Z2079,Z2079⟩,⟨(R u53 Z2819 53),(R Z6590 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,(R (R Z4029 u14 14) u78 78),Z7776,Z599⟩,⟨(R u96 Z1530 96),(R (R (R Z4882 u14 14) u63 63) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2278,Z5791,Z2278,Z2278⟩,⟨(R u57 Z2954 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4482,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1808,(R Z5183 u86 86),Z1808,Z1808⟩,⟨Z2489,(R Z6018 u47 47),Z2489,Z2489⟩,⟨Z3341,(R Z7079 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z175,Z3672,(R (R Z7369 u64 64) u128 128),Z175⟩,⟨Z1182,Z4701,Z1182,Z1182⟩,⟨Z2005,(R Z5548 u106 106),Z2005,Z2005⟩,⟨Z2717,Z6370,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R (R Z7577 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),(R (R Z4822 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2151,Z5720,Z2151,Z2151⟩,⟨Z2878,(R Z6673 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4048 u14 14) u63 63) u78 78),(R (R Z7802 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u96 Z1634 96),(R (R Z4898 u14 14) u78 78),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2323,Z5819,Z2323,Z2323⟩,⟨Z3062,Z6934,Z3062,Z3062⟩⟩,⟨⟨(R u68 Z999 68),Z4534,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5259,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6090 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7159 u46 46),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35584 ok35584)
