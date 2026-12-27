import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s27265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 138552156323916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 1153030365788028942) (lf 14564270279) (lf 14564270279)) (lf 958515)) (node (node (lf 7379454317793767374980) (lf 14630821978) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 126450683084884) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 7231952429390097743908) (lf 14027432137) (lf 14027432137)) (lf 16712130745)) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1130507970409906202) (lf 101716973740181) (lf 101716973740181)) (lf 1794253) (lf 3162383)) (node (node (lf 12550627467) (lf 98962489638964) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 891816086956720188) (lf 16980091067) (lf 16980091067)) (lf 909355) (lf 3490115))) (node (node (node (lf 1597575) (lf 810742499986800684) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 16912449620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 7969714098252183502870) (lf 13893198019) (lf 13893198019)) (lf 2056371)) (node (node (lf 81000834017446539126980612) (lf 17046757502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 124807724097604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 7969930279830390702118) (lf 48933972254741) (lf 48933972254741)) (lf 1007675)) (node (node (lf 810731505810817156) (lf 136350985551916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 1130522264463933472) (lf 30239992635415) (lf 30239992635415)) (lf 6510223393) (lf 3326231)) (node (node (lf 1220749) (lf 14362001462) (lf 1220749) (lf 1220749)) (node (lf 1597507) (lf 1022431477776384068) (lf 1597507) (lf 1597507)) (lf 1663147) (lf 3211601))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (node (lf 1450153) (lf 15435874400) (lf 1450153) (lf 1450153)) (node (lf 130306155323533) (lf 1153022670011826202) (lf 130306155323533) (lf 130306155323533)) (lf 16980582645)) (node (node (lf 11745222795) (lf 119855693643860) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1022413881966198798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 7674737348549831868472) (lf 118211661586583) (lf 118211661586583)) (lf 8523800687)) (node (node (lf 2214797333) (lf 8043618181331607306286) (lf 2214797333) (lf 2214797333)) (node (lf 136351858458792) (lf 1022420480646676518) (lf 136351858458792) (lf 136351858458792)) (lf 15906676933) (lf 3162407)) (node (node (lf 104464343318670) (lf 138546787287094) (lf 104464343318670) (lf 104464343318670)) (node (lf 97926681115941660810297348) (lf 6051198665889813790732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980484269) (lf 3490145))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996598) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 113256140800078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416656582) (lf 7674692299359418548256) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7986798647)) (node (node (lf 10805715087) (lf 1026940570868416602) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 1022431474555158548) (lf 3959873587) (lf 3959873587)) (node (lf 103972048106303450790821912) (lf 1153040265822011472) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260675)) (node (node (lf 1269787) (lf 9150620984139798331438) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 140754334122032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076870067985174806694) (lf 3424567)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 1153040261258608652) (lf 118211393151171) (lf 118211393151171)) (lf 17114718415) (lf 3539307)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 119860592590926) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 6789122476433113088020) (lf 1646789) (lf 1646789)) (lf 111830139851395718072385586)) (node (node (lf 1812062219) (lf 786439) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 8412697199984778100822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1153024869706203172) (lf 5839167571) (lf 5839167571)) (lf 16712114393)) (node (node (lf 12013723795) (lf 9371756731943835041836) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1022435873004388378) (lf 101716973625493) (lf 101716973625493)) (lf 6510305367) (lf 3326223)) (node (node (lf 12684894363) (lf 9371927873127721943092) (lf 12684894363) (lf 12684894363)) (node (lf 16980091053) (lf 972880880249536572) (lf 16980091053) (lf 16980091053)) (lf 1941731) (lf 3260741))) (node (node (node (lf 1335443) (lf 94566926155820) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 125358687682646) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 6936804516513626652694) (lf 14698504331) (lf 14698504331)) (lf 9224480056518695862450)) (node (node (lf 11611021453) (lf 112156629106695) (lf 11611021453) (lf 11611021453)) (node (lf 97318524477583) (lf 1022408384273760268) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486509076) (lf 7969876242132420296752) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2056379)) (node (node (lf 84023517546404981246148614) (lf 8412679162496524402732) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 1022413883442593828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 827491) (lf 3277083)) (node (node (lf 10805797015) (lf 15435874358) (lf 10805797015) (lf 10805797015)) (node (lf 13624713411) (lf 1022431477910601798) (lf 13624713411) (lf 13624713411)) (lf 7315693645) (lf 3375445))) (node (node (node (lf 581639) (lf 927840488345157684) (lf 581639) (lf 581639)) (node (lf 3020251171) (lf 126459138850916) (lf 3020251171) (lf 3020251171)) (node (lf 5436465223) (lf 6789140497428692369440) (lf 5436465223) (lf 5436465223)) (lf 16980549813)) (node (node (lf 1187857) (lf 125353251864660) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1022425976594284558) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270019068054) (lf 1153040264211398712) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153061709118619886)) (node (node (lf 5972959257) (lf 11677630510) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424494424216) (lf 1022431475763118118) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 15369543845) (lf 3309863)) (node (node (lf 1297089471455625232) (lf 125351037239350) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 6789122472035066576908) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449927759) (lf 3424613))) (node (node (node (lf 1384583) (lf 139647037456438) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 963883576398102606) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416623758) (lf 7969849211738563002400) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712130775)) (node (node (lf 11879456909) (lf 125351037239301) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1022405086409916438) (lf 12550824099) (lf 12550824099)) (lf 136903762043033) (lf 3383707)) (node (node (lf 1270064576834265106) (lf 112162266251316) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227823600260169882) (lf 1130507972423172152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2040037) (lf 3277113)) (node (node (lf 1351717) (lf 9371909862027747311674) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 6789122473134578204686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958097) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 138552290541646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1153011674492731412) (lf 1663051) (lf 1663051)) (lf 2007251)) (node (node (lf 13624254603) (lf 15435874309) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1144034160576036954) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 6936804525309719674918) (lf 14698602707) (lf 14698602707)) (lf 17249018041)) (node (node (lf 46732801122323) (lf 112161729380396) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 1022413883174158368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523620439) (lf 3277077)) (node (node (lf 12684845197) (lf 981886979388424246) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705591) (lf 140752723607612) (lf 69823216705591) (lf 69823216705591)) (lf 1958115) (lf 3211591))) (node (node (node (lf 106501) (lf 1144008872278605868) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 139652339056726) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 1153024868766679062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8121131093)) (node (node (lf 1171471) (lf 1144026464464650316) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1022420478901846028) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401623) (lf 1153035865627951152) (lf 5973401623) (lf 5973401623)) (lf 1711436586065756220)) (node (node (lf 14429659287) (lf 927837185984872494) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136309) (lf 1022424878559035428) (lf 66524279136309) (lf 66524279136309)) (lf 1876195) (lf 3277089)) (node (node (lf 12819112087) (lf 1035940071326974006) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 1130522267685158992) (lf 14161633475) (lf 14161633475)) (lf 7315497005) (lf 3178841))) (node (node (node (lf 1630343) (lf 1026919680147488820) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 136354877866086) (lf 11611234467) (lf 11611234467)) (node (lf 5302181903) (lf 1153012774809681952) (lf 5302181903) (lf 5302181903)) (lf 8523817079)) (node (node (lf 5435957263) (lf 981902375571374166) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 1022405086275698708) (lf 11879702697) (lf 11879702697)) (node (lf 1777753) (lf 7969930291925018607676) (lf 1777753) (lf 1777753)) (lf 1148555360443678910)) (node (node (lf 12416393367) (lf 125356003328046) (lf 12416393367) (lf 12416393367)) (node (lf 33539064422427) (lf 1022418282294476848) (lf 33539064422427) (lf 33539064422427)) (lf 13208400242012121219110) (lf 3457327)) (node (node (lf 1297089471455625232) (lf 1144050653250650166) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649892996) (lf 1153012773467504652) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449731119) (lf 3408231))) (node (node (node (lf 1384581) (lf 963872583899070522) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 9371927887421373104206) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 7969930276531855818784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1144050661371723990)) (node (node (lf 14027202705) (lf 126452897726560) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 1130507970141470742) (lf 33538930286629) (lf 33538930286629)) (lf 1117012018962432152) (lf 3260681)) (node (node (lf 1794203) (lf 119858847760436) (lf 1794203) (lf 1794203)) (node (lf 68723570860077) (lf 1022435875017654328) (lf 68723570860077) (lf 68723570860077)) (lf 16711983273) (lf 3440955)) (node (node (lf 88253503491431971867082756) (lf 113263388508236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 1153012773601722382) (lf 4899528773) (lf 4899528773)) (lf 1941681) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 786516) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214411) (lf 7969822183543728963604) (lf 13893214411) (lf 13893214411)) (lf 2023635)) (node (node (lf 7453250302387237781643) (lf 16644104312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1144039658134208608) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 7010609516003201613862) (lf 14698569875) (lf 14698569875)) (lf 2056315)) (node (node (lf 83418980840614172431630340) (lf 119858310889516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 1022424878290599968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8523571279) (lf 3211543)) (node (node (lf 1319061) (lf 1144016568389681206) (lf 1319061) (lf 1319061)) (node (lf 140200551866543) (lf 1130517868430622782) (lf 140200551866543) (lf 140200551866543)) (lf 1859787) (lf 3375437))) (node (node (node (lf 1155205) (lf 11678048302) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 136354072559706) (lf 11879653541) (lf 11879653541)) (node (lf 14027432133) (lf 6789122479731647971354) (lf 14027432133) (lf 14027432133)) (lf 8389566517)) (node (node (lf 9961593105863934074886) (lf 113258758144078) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8781505959783715651750) (lf 1022431474018287628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748119) (lf 7674692312553558081592) (lf 119311441748119) (lf 119311441748119)) (lf 17249050869)) (node (node (lf 1677910037) (lf 1035923578652377134) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 140752723410980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1876069) (lf 3195173)) (node (node (lf 12819062927) (lf 1117005965339246646) (lf 12819062927) (lf 12819062927)) (node (lf 55531042054213) (lf 140752723837016) (lf 55531042054213) (lf 55531042054213)) (lf 1941677) (lf 3342681))) (node (node (node (lf 335889) (lf 1089590) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 139654620758136) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 6936804522011184791584) (lf 114912858267791) (lf 114912858267791)) (lf 8523800679)) (node (node (lf 3288604689) (lf 1135024762902249558) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 1022420479438716948) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287332425) (lf 1153040264614051902) (lf 53332287332425) (lf 53332287332425)) (lf 17249050873)) (node (node (lf 14563877013) (lf 1144009971320127534) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 1022431476434206768) (lf 105016045559987) (lf 105016045559987)) (lf 16577781959) (lf 3309873)) (node (node (lf 2617548835) (lf 117660227125306) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1153022669072302092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958063) (lf 3391851))) (node (node (node (lf 1646737) (lf 13691314252) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 9150621001731984375886) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 1153012775078117412) (lf 14027448525) (lf 14027448525)) (lf 13872496543863466033208)) (node (node (lf 3422724115) (lf 139646433230855) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337380) (lf 140754333909014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6107586587) (lf 3195149)) (node (node (lf 14698111115) (lf 136351522422836) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 1022421581634715708) (lf 12685107381) (lf 12685107381)) (lf 909421) (lf 3195197)) (node (node (lf 125906229436579) (lf 13690994764) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 7674674275065304383502) (lf 5973286981) (lf 5973286981)) (lf 1712305) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 139651667968076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 1153035863346249742) (lf 1646791) (lf 1646791)) (lf 974947)) (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 138546787385428) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 7969822192339821985828) (lf 14027432081) (lf 14027432081)) (lf 136905775325369)) (node (node (lf 12013707411) (lf 7527082324569524437036) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 1022424877887946778) (lf 103915996995749) (lf 103915996995749)) (lf 2072795) (lf 3211535)) (node (node (lf 14698111115) (lf 1026919677798547508) (lf 14698111115) (lf 14698111115)) (node (lf 12685058221) (lf 936852083230507068) (lf 12685058221) (lf 12685058221)) (lf 811051) (lf 3178821))) (node (node (node (lf 1204363) (lf 11543814188) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 17046683732) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 1153009475603660822) (lf 14698537163) (lf 14698537163)) (lf 1859795)) (node (node (lf 9887797121270329483268) (lf 112159112200268) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 17181925475) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623812) (lf 1153022671488221232) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072827)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 140752723378208) (lf 34638307581975) (lf 34638307581975)) (lf 53332287299617) (lf 3162395)) (node (node (lf 1548437) (lf 14630469686) (lf 1548437) (lf 1548437)) (node (lf 4765294659) (lf 1022435875822960708) (lf 4765294659) (lf 4765294659)) (lf 9224444023323630321834) (lf 3244369))) (node (node (node (lf 122887) (lf 12080021511) (lf 122887) (lf 122887)) (node (lf 1515689) (lf 16643981408) (lf 1515689) (lf 1515689)) (node (lf 13758931085) (lf 1153024869035114522) (lf 13758931085) (lf 13758931085)) (lf 16712114405)) (node (node (lf 13892706443) (lf 119855827861588) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 846754801915494414) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 1153030368606601272) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529086)) (node (node (lf 3825410069) (lf 837765194645454894) (lf 3825410069) (lf 3825410069)) (node (lf 136351858458776) (lf 1022421580158320678) (lf 136351858458776) (lf 136351858458776)) (lf 15906676901) (lf 3211559)) (node (node (lf 104463940632718) (lf 139646433132598) (lf 104463940632718) (lf 104463940632718)) (node (lf 97926681115943860034904068) (lf 1153003977374351372) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15906480301) (lf 3514795))) (node (node (node (lf 1106053) (lf 119855827861558) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1117005965339295822) (lf 1417261) (lf 1417261)) (node (lf 936862535504150670) (lf 7969840204539308245024) (lf 936862535504150670) (lf 936862535504150670)) (lf 7986667575)) (node (node (lf 11879456911) (lf 1035947770123173978) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 1022435872601735188) (lf 12550840499) (lf 12550840499)) (lf 103972048137830297584074776) (lf 3326211)) (node (node (lf 50031738707979) (lf 12080037940) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 846777891659677752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892581) (lf 3473719)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 1153002877996924942) (lf 127007486173379) (lf 127007486173379)) (lf 17114718383) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 13825212494) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 6936696429023057936404) (lf 14564335817) (lf 14564335817)) (lf 2023669)) (node (node (lf 9597722763) (lf 1106016) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 9371927891819419615318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1153025969217847332) (lf 6107603027) (lf 6107603027)) (lf 16712114361)) (node (node (lf 14161207443) (lf 11543167020) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 140752723329050) (lf 134702591025301) (lf 134702591025301)) (lf 6510305359) (lf 3178773)) (node (node (lf 1319067) (lf 1144013269855109172) (lf 1319067) (lf 1319067)) (node (lf 1135011022429913260) (lf 1022435875286089788) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 2056429) (lf 3293509))) (node (node (node (lf 1597587) (lf 981879285692973100) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 126458199326806) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1153022669743390742) (lf 1679437) (lf 1679437)) (lf 2007157)) (node (node (lf 13758505101) (lf 112159246516300) (lf 13758505101) (lf 13758505101)) (node (lf 131403519221927) (lf 1022413881831981068) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 1153029268558086192) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 10256777044238889312262) (lf 9371927868729675431980) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515577) (lf 1022418281489170468) (lf 1515577) (lf 1515577)) (lf 843875) (lf 3178785)) (node (node (lf 10805797007) (lf 16643981366) (lf 10805797007) (lf 10805797007)) (node (lf 14161584323) (lf 1022435875957178438) (lf 14161584323) (lf 14161584323)) (lf 7315693613) (lf 3391829))) (node (node (node (lf 1171591) (lf 98961684070407) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 136354743648356) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 6936714450018637217824) (lf 44535523106831) (lf 44535523106831)) (lf 16443547829)) (node (node (lf 1140973581) (lf 126452763508820) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842846736) (lf 1022431474152505358) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076770979996205891734) (lf 1153025970828460092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445881521099734106302)) (node (node (lf 5973155865) (lf 117659421818926) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 1130517866820010022) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 3457325)) (node (node (lf 158336117121048) (lf 138546787385398) (lf 158336117121048) (lf 158336117121048)) (node (lf 8412634141899923931268) (lf 1153009474932572172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927727) (lf 3457381))) (node (node (node (lf 1646727) (lf 12483338298) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 8412679181188222074958) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071970524325265550) (lf 1153025968949411872) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 17114783975)) (node (node (lf 14026940557) (lf 125353251864672) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1022413882503069718) (lf 12550824083) (lf 12550824083)) (lf 136354006221000) (lf 3178761)) (node (node (lf 1270064576834265098) (lf 113261777895476) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1548349) (lf 1022424879901212728) (lf 1548349) (lf 1548349)) (lf 1876169) (lf 3309881)) (node (node (lf 29140078338083) (lf 9298140900131284402234) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 7969714093854136991758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958065) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 139651802185806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 6789149498030877360148) (lf 5302231115) (lf 5302231115)) (lf 2007219)) (node (node (lf 10403045515) (lf 15436128358) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 9371972930014716657754) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 7010591501604692099110) (lf 14430134467) (lf 14430134467)) (lf 141303956054201)) (node (node (lf 46732801155093) (lf 113261241024556) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1022418281220735008) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523620431) (lf 3293461)) (node (node (lf 1269901) (lf 102261024309302) (lf 1269901) (lf 1269901)) (node (lf 69823216705583) (lf 140754334220348) (lf 69823216705583) (lf 69823216705583)) (lf 2056431) (lf 3227975))) (node (node (node (lf 172037) (lf 810743599498428462) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 14630518874) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1153025968278323222) (lf 114912724082885) (lf 114912724082885)) (lf 8121131061)) (node (node (lf 9961448974183116652550) (lf 113258758045774) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 1022424876948422668) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106488855) (lf 1153040263674527792) (lf 48934106488855) (lf 48934106488855)) (lf 1711436586065690684)) (node (node (lf 14429642899) (lf 95663149203502) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 1130511269615927332) (lf 66524279136297) (lf 66524279136297)) (lf 1892579) (lf 3293473)) (node (node (lf 12819112079) (lf 1117004865827602486) (lf 12819112079) (lf 12819112079)) (node (lf 8338874188302428700867) (lf 140752723771472) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941733) (lf 3211609))) (node (node (node (lf 204807) (lf 1135006071204577332) (lf 204807) (lf 204807)) (node (lf 12550774955) (lf 138553901154406) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300615) (lf 6789194540624220913696) (lf 114912858300615) (lf 114912858300615)) (lf 8121147495)) (node (node (lf 2214731789) (lf 117656804655190) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 1022407285298987028) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 1153035866433257532) (lf 53332287348821) (lf 53332287348821)) (lf 141304359002361)) (node (node (lf 14563877015) (lf 136351119769646) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 846773493613166640) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108203214782563297027211302) (lf 3178801)) (node (node (lf 1319065) (lf 112162668904506) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1153018271025725452) (lf 1630279) (lf 1630279)) (lf 1958119) (lf 3424615))) (node (node (node (lf 1646725) (lf 102263641866298) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 1026933971449806926) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1153035864554209312) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2039929)) (node (node (lf 1204243) (lf 138547391594592) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1022424877619511318) (lf 33538930286613) (lf 33538930286613)) (lf 1117012018962432152) (lf 3293449)) (node (node (lf 12550627475) (lf 12080382004) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 140752723574840) (lf 68723570810925) (lf 68723570810925)) (lf 2040009) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 13690896460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416071) (lf 1153018271159943182) (lf 5436416071) (lf 5436416071)) (lf 15906513073) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 8926167047) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 15301640276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1153022669609173012) (lf 13758980291) (lf 13758980291)) (lf 2023603)) (node (node (lf 1155085) (lf 16912523388) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 9372081021903331885156) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 7969840207837843128358) (lf 981902380672499858) (lf 981902380672499858)) (lf 1024123)) (node (node (lf 10182981059645284720644) (lf 11543511084) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 1022431475360464928) (lf 34638441930791) (lf 34638441930791)) (lf 8523538511) (lf 3227927)) (node (node (lf 12684894349) (lf 13690830902) (lf 12684894349) (lf 12684894349)) (node (lf 17114325179) (lf 140750239850558) (lf 17114325179) (lf 17114325179)) (lf 1859755) (lf 3457357))) (node (node (node (lf 1220741) (lf 963865986829303854) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 138553095848026) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 7969714100451206758426) (lf 130306155323589) (lf 130306155323589)) (lf 7852564565)) (node (node (lf 9961593105863866925062) (lf 1117005966346223694) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781442908838841073806) (lf 1022435872064864268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 7969840217733447778360) (lf 135804250415303) (lf 135804250415303)) (lf 17249050813)) (node (node (lf 2214797335) (lf 102266258800686) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280873) (lf 140754334023716) (lf 136901614280873) (lf 136901614280873)) (lf 13134604257418382426180) (lf 3227941)) (node (node (lf 12819030159) (lf 1135020364117164086) (lf 12819030159) (lf 12819030159)) (node (lf 55531042086981) (lf 140754334449752) (lf 55531042086981) (lf 55531042086981)) (lf 16980484325) (lf 3359067))) (node (node (node (lf 598033) (lf 1105974) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 139654889193596) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 7674674284960909033504) (lf 131405666967695) (lf 131405666967695)) (lf 8523800663)) (node (node (lf 5436088337) (lf 1144031962157006934) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1130507970007253012) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 7969930296323065118788) (lf 66526963769429) (lf 66526963769429)) (lf 141304291885304)) (node (node (lf 12416458905) (lf 9298140893534214635566) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 140749300326448) (lf 105016045559979) (lf 105016045559979)) (lf 16577781927) (lf 3424565)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1153024868095590412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114718439) (lf 3441003))) (node (node (node (lf 1384601) (lf 13825531982) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 9372081009808703979598) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858316945) (lf 6789194542823244169252) (lf 114912858316945) (lf 114912858316945)) (lf 13872496543863466033208)) (node (node (lf 5570207763) (lf 139647037456480) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 1022405086678351898) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12765696388194831515674) (lf 3244301)) (node (node (lf 14698373275) (lf 138550545711156) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 1130507972691607612) (lf 139100906021045) (lf 139100906021045)) (lf 893027) (lf 3309885)) (node (node (lf 99517413531813) (lf 125358016593996) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 1153022669206519822) (lf 5973352521) (lf 5973352521)) (lf 17248690353) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 13825114190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 1153040261392826382) (lf 14027399365) (lf 14027399365)) (lf 974899)) (node (node (lf 1006739467) (lf 786437) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 1135033558256894036) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 1153022670682914852) (lf 941365585509941392) (lf 941365585509941392)) (lf 141303956283609)) (node (node (lf 14161191059) (lf 8043591158634331406380) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 1022431474957811738) (lf 99517816152213) (lf 99517816152213)) (lf 2072781) (lf 3244303)) (node (node (lf 14698373275) (lf 1116991671688134708) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971885) (lf 1022431477239513148) (lf 139100905971885) (lf 139100905971885)) (lf 109412288176133264657432618) (lf 3195205))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 119861129461846) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 6936723451720333836310) (lf 13893197963) (lf 13893197963)) (lf 1859763)) (node (node (lf 11610988683) (lf 981896877879017548) (lf 11610988683) (lf 11610988683)) (node (lf 97318524510351) (lf 1022405085738827788) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544308436063486623764) (lf 1153024870511509552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2089211)) (node (node (lf 10256632912558071889926) (lf 139649520484396) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 140754333990944) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1585320401054597152) (lf 3195163)) (node (node (lf 1548429) (lf 786486) (lf 1548429) (lf 1548429)) (node (lf 97322144410151951708749891) (lf 140752723673156) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1941613) (lf 3260753))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1153025968546758682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712114357)) (node (node (lf 13892968591) (lf 8926265428) (lf 13892968591) (lf 13892968591)) (node (lf 26941189365801) (lf 1022420479036063758) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108004270019068102) (lf 7969930289725995352120) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304358953151)) (node (node (lf 5972893717) (lf 112161863598126) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424494424216) (lf 1022424878693253158) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16443547845) (lf 3227943)) (node (node (lf 1318945) (lf 1117010363385823286) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1153006176397639692) (lf 125907571876035) (lf 125907571876035)) (lf 1957999) (lf 3375461))) (node (node (node (lf 1187975) (lf 125353251864630) (lf 1187975) (lf 1187975)) (node (lf 33538393350181) (lf 1135020364117213262) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 1153024869437767712) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114800375)) (node (node (lf 14026940559) (lf 1135026961791287386) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 140752723279892) (lf 12148170915) (lf 12148170915)) (lf 103972048137830297449857048) (lf 3416479)) (node (node (lf 1270046982567772170) (lf 1135006070465806388) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150619963546) (lf 1022420481854636088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16711999717) (lf 3178809)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1153003977508569102) (lf 127008023109831) (lf 127008023109831)) (lf 16040714415) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 30239724199971) (lf 125358150811726) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712329) (lf 6493992585651732906004) (lf 1712329) (lf 1712329)) (lf 2056437)) (node (node (lf 10403029131) (lf 15301910628) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 1144031961552781398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 1153029267752779812) (lf 5704933395) (lf 5704933395)) (lf 136905641107641)) (node (node (lf 7748434236364146507923) (lf 918828887084285996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 140754333941786) (lf 103915996881045) (lf 103915996881045)) (lf 8523620443) (lf 3195157)) (node (node (lf 10403094669) (lf 9371972909123995729972) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 1130522266342981692) (lf 1564735) (lf 1564735)) (lf 1941707) (lf 3342661))) (node (node (node (lf 1597603) (lf 94564442800135) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 136353804124246) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 7010609507207108591638) (lf 44535388872717) (lf 44535388872717)) (lf 8389599349)) (node (node (lf 13758734477) (lf 1026932874152804428) (lf 13758734477) (lf 13758734477)) (node (lf 105015240155279) (lf 1022418279878557708) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973401671) (lf 1153030368069730352) (lf 5973401671) (lf 5973401671)) (lf 1711436586065756268)) (node (node (lf 10256777044238822162438) (lf 98967723868206) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772813353) (lf 846766896543399972) (lf 31339772813353) (lf 31339772813353)) (lf 811075) (lf 3211553)) (node (node (lf 12819112091) (lf 16912449590) (lf 12819112091) (lf 12819112091)) (node (lf 13624729795) (lf 140754334302278) (lf 13624729795) (lf 13624729795)) (lf 8389501005) (lf 3424597))) (node (node (node (lf 1237127) (lf 98962489376775) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 138553766936676) (lf 3959808043) (lf 3959808043)) (node (lf 7449747535) (lf 6789149504627947126816) (lf 7449747535) (lf 7449747535)) (lf 1135043461982748852)) (node (node (lf 2214731791) (lf 139646903238740) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227708629008) (lf 140752723230734) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1108004270018969750) (lf 1153029269363392572) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1153061709118619838)) (node (node (lf 10268893333) (lf 119858445107246) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 140752723427366) (lf 34638710399003) (lf 34638710399003)) (lf 1892455) (lf 3408175)) (node (node (lf 158336117121040) (lf 139646433230902) (lf 158336117121040) (lf 158336117121040)) (node (lf 1026930679425286276) (lf 6789140486433576091660) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735119) (lf 3506533))) (node (node (node (lf 1187973) (lf 12483354682) (lf 1187973) (lf 1187973)) (node (lf 59927477723173) (lf 9371909873022863589454) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412365) (lf 7674728328156437577760) (lf 53331750412365) (lf 53331750412365)) (lf 17114783959)) (node (node (lf 11879587985) (lf 125351037239303) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 846759199962005526) (lf 837768498751226002) (lf 837768498751226002)) (lf 119311374549144) (lf 3211529)) (node (node (lf 1269907) (lf 12080283700) (lf 1269907) (lf 1269907)) (node (lf 33539064504365) (lf 1022431476971077688) (lf 33539064504365) (lf 33539064504365)) (lf 1876137) (lf 3359035)) (node (node (lf 29140078370853) (lf 9371927876426256826426) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093574) (lf 1153009475066789902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040730801) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 14362001492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 7010510426915794632724) (lf 6107537483) (lf 6107537483)) (lf 2056439)) (node (node (lf 11476787339) (lf 15436144742) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 9298194960918998990938) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7231952430489609371686) (lf 14430134419) (lf 14430134419)) (lf 16711884985)) (node (node (lf 10182836929063844724740) (lf 11543412780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 846764697520144416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6107619407) (lf 3326229)) (node (node (lf 1548443) (lf 1026922976333217846) (lf 1548443) (lf 1548443)) (node (lf 69823216672815) (lf 1022424880303865918) (lf 69823216672815) (lf 69823216672815)) (lf 1958091) (lf 3260743))) (node (node (node (lf 303109) (lf 95666571755566) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 125358956118106) (lf 12416524455) (lf 12416524455)) (node (lf 14027432139) (lf 7969930271034297679894) (lf 14027432139) (lf 14027432139)) (lf 8389566565)) (node (node (lf 9961593089371192508422) (lf 963883579015348302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 1130511268005314572) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839052823) (lf 7010609525898806263864) (lf 5839052823) (lf 5839052823)) (lf 14020088513050675347516)) (node (node (lf 963853893275631750) (lf 981880382318624814) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1022431475628900388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1859779) (lf 3326241)) (node (node (lf 10403111055) (lf 1144026463994478646) (lf 10403111055) (lf 10403111055)) (node (lf 1613893) (lf 140754334384208) (lf 1613893) (lf 1613893)) (lf 2072813) (lf 3227993))) (node (node (node (lf 598023) (lf 1144013270325116980) (lf 598023) (lf 598023)) (node (lf 11611234443) (lf 139653412798566) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 7969786161343779700768) (lf 114912858300559) (lf 114912858300559)) (lf 8121147479)) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 1022418280415428628) (lf 11879686313) (lf 11879686313)) (node (lf 66526426882133) (lf 1153040264479834172) (lf 66526426882133) (lf 66526426882133)) (lf 17249067261)) (node (node (lf 10805780629) (lf 138550143057966) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 1022420481317765168) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16040911047) (lf 3211569)) (node (node (lf 1319057) (lf 113262180548666) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 6936804511016068513804) (lf 47834058006599) (lf 47834058006599)) (lf 2089199) (lf 3457383))) (node (node (node (lf 1253521) (lf 1026922978548154426) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 1144027563506270286) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 1153040262600785952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1693419988264583256)) (node (node (lf 1543675923) (lf 138546787385351) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1130517865746268182) (lf 31339638464533) (lf 31339638464533)) (lf 136354006106264) (lf 3326217)) (node (node (lf 14698111123) (lf 125356405981236) (lf 14698111123) (lf 14698111123)) (node (lf 1423171021246464044) (lf 140754334187576) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 2039977) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 117661435084876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 6936804512115580141582) (lf 5973286983) (lf 5973286983)) (lf 2105553) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 810742499852582956) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 15435874388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 1153024868632461332) (lf 14698520779) (lf 14698520779)) (lf 2056419)) (node (node (lf 9887652990688889487364) (lf 16912539772) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 9372081023002843512934) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 1153024869840420902) (lf 48933972369429) (lf 48933972369429)) (lf 1040507)) (node (node (lf 12147925139) (lf 125355869110316) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 1130517866417356832) (lf 34638441930775) (lf 34638441930775)) (lf 6510288977) (lf 3277079)) (node (node (lf 1319053) (lf 13825065014) (lf 1319053) (lf 1319053)) (node (lf 17114325167) (lf 140754334236734) (lf 17114325167) (lf 17114325167)) (lf 2056395) (lf 3490125))) (node (node (node (lf 1351813) (lf 95666572099630) (lf 1351813) (lf 1351813)) (node (lf 1384613) (lf 139652607492186) (lf 1384613) (lf 1384613)) (node (lf 114912724033677) (lf 1153018271965249562) (lf 114912724033677) (lf 114912724033677)) (lf 7852564533)) (node (node (lf 11745239183) (lf 1144027564110495822) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 140752723214348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 1153024871048380472) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345131196)) (node (node (lf 3825410071) (lf 7600896323561772761134) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280857) (lf 1022413883576811558) (lf 136901614280857) (lf 136901614280857)) (lf 13134604257418382426148) (lf 3260709)) (node (node (lf 87971266216078) (lf 1144027563506122806) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926090784102505085681668) (lf 6936615359831718608908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676941) (lf 3490139))) (node (node (node (lf 598041) (lf 112159112134710) (lf 598041) (lf 598041)) (node (lf 12550758563) (lf 9150512914241415659596) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 7969822190140798730272) (lf 113813078204559) (lf 113813078204559)) (lf 8523800631)) (node (node (lf 5436219409) (lf 119855827910746) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 1022424877485293588) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1153035867104346182) (lf 66526426865737) (lf 66526426865737)) (lf 3162371)) (node (node (lf 14563942553) (lf 1135002771931267118) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 140752723509296) (lf 105015911276715) (lf 105015911276715)) (lf 15503777959) (lf 3359031)) (node (node (lf 11476967587) (lf 12483035194) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 7969930265536739541004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911055) (lf 3457387))) (node (node (node (lf 1646745) (lf 1089620) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 117654187327572) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448521) (lf 6936768495413189017636) (lf 14027448521) (lf 14027448521)) (lf 141303956299993)) (node (node (lf 1812127763) (lf 1144052852743716988) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 846761398985261082) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14698569883) (lf 3260685)) (node (node (lf 12550627475) (lf 139650057355316) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 882808887701962812) (lf 12685107373) (lf 12685107373)) (lf 892971) (lf 3350935)) (node (node (lf 125906229502117) (lf 126457528238156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 1153024868229808142) (lf 13490512069) (lf 13490512069)) (lf 1153052362329948336) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 117661569302606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 6051252713483388846100) (lf 14564270277) (lf 14564270277)) (lf 811059)) (node (node (lf 1812045835) (lf 1089632) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884109) (lf 981902372954128470) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 7969840206738331500580) (lf 1728595) (lf 1728595)) (lf 141303956283577)) (node (node (lf 10403111059) (lf 810742497369554988) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 1130517866014703642) (lf 103916265447573) (lf 103916265447573)) (lf 16913219788) (lf 3260687)) (node (node (lf 10805797013) (lf 1144013269855010868) (lf 10805797013) (lf 10805797013)) (node (lf 16980091061) (lf 1130517868296405052) (lf 16980091061) (lf 16980091061)) (lf 1958125) (lf 3227973))) (node (node (node (lf 1597579) (lf 927836090164428844) (lf 1597579) (lf 1597579)) (node (lf 3288670247) (lf 14362083414) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 1153018271696814102) (lf 14698504387) (lf 14698504387)) (lf 1728691)) (node (node (lf 13758472331) (lf 112159112298572) (lf 13758472331) (lf 13758472331)) (node (lf 105015240155303) (lf 1022407284762116108) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308434414017740820) (lf 1153025970023153712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056411)) (node (node (lf 10256777027746147745798) (lf 9150503889449974857772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 1022408385884373028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1859683) (lf 3244315)) (node (node (lf 846764701211852940) (lf 15301640246) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13356277955) (lf 140754334285892) (lf 13356277955) (lf 13356277955)) (lf 8389501029) (lf 3342673))) (node (node (node (lf 319495) (lf 918833289090400308) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 17046683744) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 7969930273233320935450) (lf 1695823) (lf 1695823)) (lf 16980549861)) (node (node (lf 7600842263877932630150) (lf 6443139079) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 1022424877082640398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 972895731106496662) (lf 1153035866164822072) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304358887615)) (node (node (lf 3825475609) (lf 113261375242286) (lf 3825475609) (lf 3825475609)) (node (lf 136351858360472) (lf 1022425978204897318) (lf 136351858360472) (lf 136351858360472)) (lf 16443547813) (lf 3260711)) (node (node (lf 158331889188880) (lf 1135026961187029046) (lf 158331889188880) (lf 158331889188880)) (node (lf 125907840311491) (lf 6051252709085342334988) (lf 125907840311491) (lf 125907840311491)) (lf 8523735143) (lf 3391845))) (node (node (node (lf 1253511) (lf 139646903238710) (lf 1253511) (lf 1253511)) (node (lf 26941055082509) (lf 8043744299713359953998) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656526) (lf 7674701306558673305632) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712130791)) (node (node (lf 10805715085) (lf 1144034161180262490) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 140754333892628) (lf 12148170899) (lf 12148170899)) (lf 136903762043081) (lf 3514795)) (node (node (lf 1270064574753816586) (lf 102266661453876) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224218816401005428890) (lf 855785090914435128) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2040039) (lf 3227961)) (node (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1153006176531857422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2105583) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 136353267253326) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777865) (lf 7969732111551181389844) (lf 1777865) (lf 1777865)) (lf 2007267)) (node (node (lf 11476770955) (lf 15301927012) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1026940568519573594) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1153018272770555942) (lf 6107619411) (lf 6107619411)) (lf 17249018073)) (node (node (lf 1220629) (lf 102266124582956) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1022407286104293408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510272591) (lf 3227925)) (node (node (lf 1269909) (lf 12482723894) (lf 1269909) (lf 1269909)) (node (lf 34638576148527) (lf 140750105632828) (lf 34638576148527) (lf 34638576148527)) (lf 1941675) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 1026915281966759980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 138552827412566) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 7969840199041750106134) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8121131109)) (node (node (lf 7527046280383705464964) (lf 1117004866700378188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 846753702403866636) (lf 131403519221903) (lf 131403519221903)) (node (lf 7986683991) (lf 7969930285327948841008) (lf 7986683991) (lf 7986683991)) (lf 14020088513050675347516)) (node (node (lf 118207768879251) (lf 11677384750) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1022420480512458788) (lf 31339772813337) (lf 31339772813337)) (lf 811043) (lf 3244321)) (node (node (lf 10805764239) (lf 17046683702) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 1022435876628267088) (lf 14161600707) (lf 14161600707)) (lf 8389500973) (lf 3490133))) (node (node (node (lf 1368199) (lf 98965106982964) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 139653278580836) (lf 11745468587) (lf 11745468587)) (node (lf 5436465167) (lf 7969741125347505913888) (lf 5436465167) (lf 5436465167)) (lf 2023543)) (node (node (lf 3288473615) (lf 139647037456468) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 140754333843470) (lf 11879702701) (lf 11879702701)) (node (lf 1108003719927611542) (lf 1153030368875036732) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153061709118554302)) (node (node (lf 10805780631) (lf 11677728814) (lf 10805780631) (lf 10805780631)) (node (lf 33539064487963) (lf 140754334040102) (lf 33539064487963) (lf 33539064487963)) (lf 13208400242012121219142) (lf 3440943)) (node (node (lf 1297089471455625232) (lf 1144039658134208566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878448541828) (lf 1153011673955860492) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523735087) (lf 3359079))) (node (node (node (lf 1253509) (lf 102263507550266) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 981897974907617358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523155985) (lf 7969876233336327274528) (lf 44535523155985) (lf 44535523155985)) (lf 16577781975)) (node (node (lf 14027071633) (lf 125353386082400) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1022420479572934678) (lf 1482805) (lf 1482805)) (lf 136354006220952) (lf 3227913)) (node (node (lf 1532059) (lf 117659824472116) (lf 1532059) (lf 1532059)) (node (lf 68723570860085) (lf 1130517868027969592) (lf 68723570860085) (lf 68723570860085)) (lf 16711983305) (lf 3391803)) (node (node (lf 55528894341157) (lf 1144016568389992506) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1153011674090078222) (lf 1646665) (lf 1646665)) (lf 2105581) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 14630469716) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107553867) (lf 1153018271562596372) (lf 6107553867) (lf 6107553867)) (lf 2023651)) (node (node (lf 13624270987) (lf 16644087928) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 9372081016405773746266) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1153022670817132582) (lf 14698569923) (lf 14698569923)) (lf 9445854497302812229816)) (node (node (lf 10182981044251920580612) (lf 117659287601196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 1022420480244023328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523571287) (lf 3162391)) (node (node (lf 10805747853) (lf 1035930175722176566) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 1022431477373730878) (lf 12819325103) (lf 12819325103)) (lf 1958059) (lf 3342663))) (node (node (node (lf 565253) (lf 11678031918) (lf 565253) (lf 565253)) (node (lf 1384615) (lf 126458467762266) (lf 1384615) (lf 1384615)) (node (lf 114912724082829) (lf 1153040261929697302) (lf 114912724082829) (lf 114912724082829)) (lf 8389566549)) (node (node (lf 81605370723237347941498886) (lf 981897977524863054) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 1022425976460066828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748167) (lf 7231970454783723536440) (lf 119311441748167) (lf 119311441748167)) (lf 1711436585663037500)) (node (node (lf 1253401) (lf 95663954509870) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1022435873675477028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1859747) (lf 3178789)) (node (node (lf 12819062935) (lf 1035941170838618166) (lf 12819062935) (lf 12819062935)) (node (lf 46734412161093) (lf 140751984681048) (lf 46734412161093) (lf 46734412161093)) (lf 1941709) (lf 3277145))) (node (node (node (lf 204817) (lf 1144013270459334708) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 138555109113976) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 1153018272367902752) (lf 131405666967751) (lf 131405666967751)) (lf 8121147447)) (node (node (lf 5435957261) (lf 1117010364392734806) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 846758100450377748) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 7969930293024530235454) (lf 66526963769431) (lf 66526963769431)) (lf 17249067257)) (node (node (lf 12416393365) (lf 139649654702126) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1022424879364341808) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040911015) (lf 3260721)) (node (node (lf 1335331) (lf 12482936890) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 7969822179145682452492) (lf 56630687948871) (lf 56630687948871)) (lf 1958095) (lf 3359083))) (node (node (node (lf 1384593) (lf 13691297868) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 9371972923417646891086) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632368042000) (lf 7010510435711887654948) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1693419988264583224)) (node (node (lf 1812111379) (lf 138547525812320) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1022435872735952918) (lf 33538661720085) (lf 33538661720085)) (lf 1794139) (lf 3178765)) (node (node (lf 12550627467) (lf 126455917625396) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665325) (lf 855787289937690684) (lf 103916399665325) (lf 103916399665325)) (lf 1117019166727536808) (lf 3522875)) (node (node (lf 99517413499043) (lf 119860458373196) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 7305739393590442262542) (lf 5436416069) (lf 5436416069)) (lf 2105521) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 810742494416699399) (lf 1335431) (lf 1335431)) (node (lf 1035923583082487942) (lf 16643981396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 1153040261795479572) (lf 13758980235) (lf 13758980235)) (lf 2056403)) (node (node (lf 9887797105876965343236) (lf 17046741118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 138001326563388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 1153025969352065062) (lf 46734814781461) (lf 46734814781461)) (lf 1007707)) (node (node (lf 12147957909) (lf 126455380754476) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 1022435873407041568) (lf 31339772698647) (lf 31339772698647)) (lf 6510288929) (lf 3293463)) (node (node (lf 1548449) (lf 688182) (lf 1548449) (lf 1548449)) (node (lf 139650796044462) (lf 1022425980218163268) (lf 139650796044462) (lf 139650796044462)) (lf 2056363) (lf 3178833))) (node (node (node (lf 1613957) (lf 98965106638900) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 15301640288) (lf 12416589993) (lf 12416589993)) (node (lf 14027432077) (lf 7969822186842263846938) (lf 14027432077) (lf 14027432077)) (lf 7852433461)) (node (node (lf 13892722831) (lf 117656804573268) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959783715618958) (lf 140754333827084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415255) (lf 1153025970560024632) (lf 135804250415255) (lf 135804250415255)) (lf 2089087)) (node (node (lf 5972893719) (lf 7896044228741662457902) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 846767996055027750) (lf 101716906541208) (lf 101716906541208)) (lf 107598678076771388835266596) (lf 3309861)) (node (node (lf 104464343318678) (lf 117653516222518) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926681079912863791333380) (lf 1152999579327774732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676909) (lf 3318163))) (node (node (node (lf 598057) (lf 113258623778870) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 112156629172300) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1153022670414479392) (lf 131405532684431) (lf 131405532684431)) (lf 7986798679)) (node (node (lf 9731956877) (lf 1026940570734198874) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 1130511268542185492) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 1153040265150922822) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195139)) (node (node (lf 14564139161) (lf 1144009971320225838) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 140749300523056) (lf 105015911211163) (lf 105015911211163)) (lf 131407143297191) (lf 3408183)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1153035863212032012) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040911023) (lf 3506539))) (node (node (node (lf 1646761) (lf 1106004) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 1135024762163740756) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448465) (lf 1153018272636338212) (lf 14027448465) (lf 14027448465)) (lf 16712130777)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1022420479841370138) (lf 101716973740197) (lf 101716973740197)) (lf 1126020317460381850) (lf 3326221)) (node (node (lf 14698111123) (lf 9371864822732938641460) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1022424880169648188) (lf 139100906021037) (lf 139100906021037)) (lf 909411) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 136353133035596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 1153029266276384782) (lf 14027399367) (lf 14027399367)) (lf 974965) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p27265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eec5928abf159e0524018808500861ab440487e50f9614f429d822b04ce0fe4030809d150f2a8c37641d18e5e0742536c6a71b9a1a542fc85750d4e141c23c8a6d0b26012c2cf804f057601345ba8b6115f22b3c5a7831f053220d253ac0f5024d29b604084e90d4a2a1c534ca690a12142c2868a6c94d329a453a8515151929a628b851914d12a1e35386a515162a44537ca6f0a362a1a545c6a70d4a299c538ca8b0a1e29c2533c5110a26299a6e7c517144d3736241850682d705ac37c47618ff21d826e5c6a70d4a296c54cca9914751fae3fc87eb0c1137263f887b49b8f1cac6e2c7fd0e0136fe0e487b51a371fc43974aa38ffe1be254cc50d148929ce169839e94d7057446fc0ed010122b62b485730aea237c4568a99149a1aa45c98a6b05ae29ca54cc8df115a167c2c986a90bfa29345c98a6b01d60a3c539c9df06e22472535c88d111e0202474c0ef01012386054828e91bf22b431086150d5218342b48b9311be1a5c5ba815906262b9c179897491bf15a452685691a360dbc4ef48ad9b8a15cc2ba85690b26238453588df0bfa2ed445680db14e623a4477808101c62a64544c44f159d29ce2908bb491d71be43ff871891bf15cc2ba86a711d6141c241850d11bd23ae53988ea94d7238430686151546159c2b986970ad21a9c037806709d2054c0ac8af915ce00cc6df8a6b08f2141a535c6a707da2eb453584b5151136fe5da80db15322c3622383ed08922eb254ccbb50d4e16742838195085606945868abf088a021c1e6809f074e1be45d687ff07e61e8423948e18ad21a9452748df91c2237c0404a6b8a2e146453547a98f521292475c8eb11de0202547c7390dd929ce35386a508fe29cc54c8519151d2a8e34a85730ad22a8c6df4dc5833e2c926dfc5930bfa2eec50d81a315ce12845d3803f08720f42378c6f1022e1f8c3884aa38ad217e44568aa3149a0dac6df4dc38f6a1fc43d14dbf8d2a159c2b982430d32223c5248dbf1022200435886b30c7236d468d8dc185ae02026dfc6a5149e19642e386a7146a187c30a87cf0a9e0f4c28b84c5145122b65da859d007e00e42228ba7157e10b44564dbd80960b0239dc7f10e7536ee07280809b7306941464db782be02026daca4d0b5e24726d9c2cf0bb20af26d8c16f19e70df46794daf85d60ba420d4d959b2a1b2a6d6c0f1010136ae3bf87769b531d8c6acc7e50fa935562c28d590ee5203e35083911aa91b0e407876d0d3a1b0c30283529b4f34144004da58c4a168a6d1c23f0691368623c84649b3f102404047238ffa1c8a6cec7311a8f351c0304d9b8e5e1d9e3f887669b33103c040476b8f7e1daa6cbc55d0aed365630d83608fbb1f742c24d938baa1b226c8c5b9084635ea6b5c66d0d912616354862705d20bac6b584fe900718dc4c246e58dca200a6c7c2590b45363620c8d8b818a119a6c4c6a904b20e642f183610c361b423e0c5c30f81361e129837d0f8302b414747bb90221eea373c5d50d9d13be37387c089d713ac03e84ee9b0b1aa41cd86d09b0702fc16c4d8184820b626bfc6a9030a33b2266c3951aed131e2668619098d35f62e7869d0cba0e543614d7b8bae168a6bcc425084200ba6bbc69d0d5a357c6bac69d0cb2171c36145538a56154a35bc5ad0c6e1ada6b9c6d50d951f5e299853704351ba637487d70b0935c635a8d6f8b0a200440887d68f7b1b9c3de4d6d885235ae213802e8837107c20d802e8fa71f4c40a4d698a6a14dc017479b8fca1e6a6b3c5c31a5d359634e86c29a9f1aa46a74d63818a09641cb82bc9ac314c42df8d2e9abf35344074d5d8aa21d3c3e9c7f90fa5356e126829e86870d0c2c24d598fca1f726abc0ad0521355617083529aa7093417083569aa3057c1a44d4f82de0da26a6c81110011d463f287509a971d443f288169a9303fc0904769866e01843b48d478fc61bc22abc3a707d10aae02785570556086a6a2c03d0462076c1014319806e0514250811a861f0c3c30983189a87013c11982a7043135060a080f7022a072c69fc70d02d71ffc396416982d600240b44d3d81a6071a081c105020618a269dc2e306c134e601d8157010134862ae84031a41157e299855f0b4534de0ed82009a6b01441d6841907cd34ce1198231051534c60f082609a5f1aa412985a29a5b057c2078d289a57177420c85a29a43013c6904d29809e08d40404d27845e0cd2692c24f0b86348e20e85a29a43087401683ea9a3f014420180809a3b0d1c19f8645062d1ce63ff87389a2f013c68b4d198462346268dc33d0ad225d268cc04f03b6087268ac2a71a29345e10e8019010134560278233043d1e3e3fe878e9a271ba440086b49a231a8c2dd86470d79343e20680809a1b343435a88010dd21db43f383530b061822686c57b0afa18241a98d0b8fd61fe43b84d0980ea13b23efc79d0b0a1b9c3ef4d078bca11aa677c4910d4e33bc27f842707d13416408876c99c7338c27f4d0387c200ba67ac5290c7a16ac67a4d0185c60c5a67fc6a719dd33f631c85af06e61aba67dc81319f320143b74cf785be0d4a67ac1ef0a7d33ce129836499e3136c33c4cef884633b624884fe8fb31a742e782470d8616144098343900a1f621a0c34300f60d02675c62d0b5a1aba674c2e106a9339e1d383fd0c860f32672c811101d338e24b8499005d) (q (ReplayFast.packedGroup 6 0xf2601f83c8879f00fc1e743cd807e0f321e8c03f07a10d86354836086c71aa41b143658d520d921b3c6a906cd2cce34d8cfc8a9714c42a546bd8d461af2547c69b151d2a1e34d8a86915b00f4456481d8b7220723ebc04f0fad2be601f8ce695cf09a41328bce8dbb1b7400943af87d614d41d7862895bf18a40868452957f166c12f825d0c5212562498495005d114e2cd84529147051401b88a288a7166404c8d68875b114c1d683e8956b012c02782ba951f1a7c35089ea9513352c1514a878d3e1a7454b48f391e629b602884c691fb0b5c3bf48f38cd2131c26483af07d1239621280c3013123360a981510d2d232e0af833e9183175c20c8466915b01a400f82029063175c23c85fc8eff175c23f85fc8eef092c1c8880f0eee1dfc418476d8d361db22a8c52b0b9619842a848a78b4e18d41268393114d15461078550914f173c361c69b0d85229630884b90d2d209e29487c50a791f5631a85a70d5f1a6c357476f84a60a32031c89b0d3615a418c8063103a1dbc44688411046169c31a8859105221ac12583710faa1ad444f876d101d1ad633286b48fab0b8440e882306e2092c2b4888d0c6a169c34d838d11491dbe031881d113615a401e82ef111a208c1b981ef104e1dbc03782ef00e2018c2b4888d103a208c0f7833f10b201b401e80731916321418d8c790ace345a3b7c39700c51d2e3f2874a8d33322460e82f51979018e2b4803b007a0c6403188a70d32223441b886b108214a42e7824d072621642b3865d05c2224c10785510fa21f5440287e50ede1d8c407832506d60cac187482986f200ec01e86451a011a6601d803d1082191441440638ad2159c45686990d7e01bc1778071067e018c00c8219007600f41cf883710d621644498393041e230234cc699111923066498c1505ea31da34cc859106e224c107806300e2006410c803d0d32208c0f78c788d631a6c35848b1849a33da456c319114f227c3328d928d871abc6a686c2914b0d4c3b6cd130ed9228e2508dd290df12dc31448618d4209341c78352906320646ba4699807200f434c482b807600f4414c2e306f20c5a413c38b1911207601c803d059e093c14647cb8b2e17f23dacd0b0c110a862e58661041e3574150476983de2cba39aca8700c11c3615282ad06d11a6612986988e0301b403882d88d6b1754365469986fa0a4218cc319007200f445686a50b3e1c042fc828d0d3211e435a876910611ad63538769104e146441546998ace1a9c35287350d32239447e850d11e51a662d485290d4e1a9434c86a90c6a1ad43864769807200f43b4479f8fca1f2a3b4cb611676099c55f47359162229428688a68e030c6401c803f0b3a1114380470d90de20a445188cd119623041b8824b0b8e10546b846b58c6a169c01d8039007a00fc29486990c4218341dd853b156a2b7c59987c90ff2201c35a836b04d60bdc18b881c8e0300e401f8877176a2e9c2168abe8df3010c3fe870101691bbe3f886ef00c111de3d381c90efa1cd218cc3190c1a18542b985750b2629b42fe88ad1b9621846ee85670a721a643108673176a2c9423b86950df20204274815302b22b9c3cf8bad07e61ed40198af9008a2dd40a38bb501b6164c2fe876904c60b3c386802d03ae0f345448b3b045a0bd4545c061151e07c2544cba715f22dd45da859d1a8a09ec5a78abf088a0c7c216899a8f6b18d42d38529062a0c4c0f4836b0a7a1abc3d0c7c90ff2201a3b4c6a90ed11e7e573803301b61884354860d07d600b41d38ba707ee1c341678201062a1da61c58dd917251c3657c804516ea051c10d8b4f063e08a43b446f996ea051c5da80db01d2038c55f8acf010a010c05a84e58e021ff43958d3c88ef2ed430686151bba2c9406d86730d2e2eec1fd81490a4611d43d1879f0f421fc43fe87ff0f6a1c0437c84e509c612ac23b83eb074e2e9c01b83bb09422b9c69c81a101c62afc5678085013d11de5d6804909662be40a8808101d2038c55f8acf010a02d218cc60d0c2a15cc2ba859314da17f44308ddd0ace19cc2238bb5164a036c544869717760fec0a4852306320fb46ed8bad01c601240408d3902a22b9c5458af886332ed45dd83fb088e187c30a84ab09c61ed43d987f10ffe1e8c38684770632376c26580e3161b0544040431988560fa42ab8027174e10b455f80e9015e069413d81a117262cec57382f706312a265da8b0d09d202040718a88961b2c345da4ddd94d6218c34b4a8b81ea12cc271812711bf1ec438bc7fd0e2d218e0ad88de90c3164c2ce804b00a21194430869510c6376c54547e9900a1fa43044ddb976a2eb42258ace9517187c02680510c2a132c45a8bbb09662eb2431c04d15f121862ce804b0b260144232804d0d4e1a944308af910c60c7c5ba4863809e2d3a430c86310c214644344a6d8ae62a2c5364dd99bb2243c1b789009bb30dc41b989669bab23fc1b8893a94db18543068a6d0d2e17e42ba8bbb1baa020469c813702b605445738b251bb22be2378c6f100c137660228b6101b212c428f8a751baf072468dcd1b0e3537565dd8b610c3e18542cf8593009a012c027805115f22b3c5a782bb175a132c14c84b31075374e54681171ba31ecc6e6c7ff0e192a2e2b988ad1b9629b42fc80c901d603bc0728a8a951b0fe42724a8b8c6a169c294869916c2) (ReplayFast.packedGroup 6 0x1a9436a86c50b460d04325895d10220ebc17f854a92bb39a404a82b30682192c02883d30832392c19584c91c9e121c73381dd0ca6152c1da895d0c5a19dc3fd87f51ab21b942a785790d59257651086530c6219dc3fd87f51ab21eac2a784a30b96136c4ae4e6982a20d1a733c09506821a9420c8e4b071a18442438627092a2afc0ee80bf1a720c5c1b589ab13c6295c50f82e10c6e19843fe4e659ad61ac2727c495099119c620c84670a6201447258341068e192c0a881570ce20f84727861b0c4e1322727ce4f0c2a18642d1809505660e7c0dc825d1cc704340174e4f8992187c2d182b3157e0e7a338c3410c962044338854b05fe393c36d4e6180ea0d1a72fc07d068d20461fe88109cbb0f342224e5b8f7e205272cc201062d395e3488e509cab07640f84e5384f60802728c5050db5393e35180510d720eba726c2ad01c60b626bbc6351aed24a62d385af1251392e01f80390889369635482590bca36941b34e498b5e1aca723c4890949391608a8e439b9a1c62720c64906f60b8c35e858f06cd385e12c8e169c7f18b43584e3d8c6e34da71dc5a91c3538e612c83689c6f10542184e358b5a1aca719c25306fa0d82718c1ef0c7a14f2717c2dd0fd538b62d386ac9c570dbc3f64e298c6e1ac26fac6490d791fde6fa87f70d79389e32086969c4b194c3f54e23849e0a3a710c24f0b45387e06980a29c3b178c1cc86d09c370eec29f4e1983fa0c5a70bc37916e938561bc8e049c270b8c55f8b749c2335e42d14d3b8c9634ea707cabf06cd376e2ee8dda9c1b16bc3564e0b8cce1582704c20f053d1f4e3e985509b53198410785511b520c92703c52b0cc21faa702c2e306c5380e12f83649c031bd44004d9d9b3a071a6ffc07f00f613d26fec20f193d37ee3168cf69bf3039c2224df7846a087a3fbc5870b1e1fda6fac60b0c261b2c2cb83609be7056c1a34df185c60c4a6aec37d1ab937be6e686ea9bdb07f42df854a9bd701d427a4de98bca168a6f3c25306c1379617186289bc7169c31a86ac9bc3094c5ba4ddf83ee0a2a6eec15b0101376e1f284609ba70eac1e44dcb8cd6176c3644db389a219d26d8cd5f0d5d36561d383e69b2708dc10c4d8782ae0cfa6b9c63719ed35c61de877d00c135ae37287f49ac718bc33b4d5d84a60d9a6abc37906cd354e15e82bf04ae08726a6c25906c1352e0f787fe9a931bb43ac82ca916316a44584d3b83fa0c4269bc5af0d5d34861dd84d3091218ec2514d178dbe1c0a689c7170dc5343633286c89a1714ec67ec4a30f5e1f3267bc5ad0d5933ce2f08c1499df08e41034ced8c6233a626d867499c71bb43ac82cc94eb16b46bb48b1877614ea452c4d70ce9218e2f086c8904f091c3e444638b2a118a408c3a707d5201626a86748fff18f441347fd8d3634323fcc6a719c50a8629582a08fef1a946ca47f180a233ba3f7c61911491c36354870c8fdb1a8445847e7808a29d23f2c23f10c51f8e0a8833e8fc3170c6ab47dd8d4a35ca3edc38f1aa514ee294853a822b00cc08a454f8a56153a0f9c03503e507d601a81f483e300d40f843bf806e0efa1dec03707790f0601b83c0814300c4050409d8062027204fc031013d028e01880a2825301140944127808a049a096c045025904ae022812a824b0114092411980660462059c043016502de02180b6816b010c05a40bb808602ea05cc0430171084e0238212842b011c10a4211808e084208dc03302350f0e01b83c2822f00cc08b47cf8d4233a21edc04907b50f7602483dc87b301241ec43df80920f7a3d5c8050f551f1e40287c68deb204437a47c390221f3a3aec8110eb91b863f186e08f131f8c3c447478fc61d1a39ec7e30e791bf63f186fc8eaf1f8c3ab47078fc61c1a3d2c7e30f491e563f187948f0f1fc43c347458fe21d1238dc7f10e351c3e3f8870e8f271fc43c943a58f860e923d7c7c30f5d1e763e1879c8f931f943ee47bf8ff21fda3adc7f90eb51eb63fc87ac8f1b1fe43e4477d8efa1e323dcc77d0f711e9e3be87a68f2f1df43cb477b8f7e1dea3acc7bf0eb11d263df87488e7f1efc39f46df8ffe1b7a3c2c7ff0f091de63ff87788e4b1ffc39246dd8ffa1b723a0c7fd0e8118263f786088f031fb430446f58fce18222c2c7e10b091bce3ed8584874b1e041d240618dea0182376c6f300c11bae37680608dc71bac03040138dc6004a370c6e100251b7e36f801286a71a841a943578d420d5a1aac6a106a91ab634d86ac8d671a6c3594ceb8d3633aa27dc69f09f514f6294853c8a7f14a429f43ad80a20eb247ec5b911f91ad635286b4918311e446048318b6e20c2673c5c31b0d0c66351831899271aa46794c8b8d5236c263cc24f1b651b9e35286e698ef1a946c94c158d4a35aa155c23305552f3e01d8d488aaf01442ab4bad8bca358a5d3c6a719d92dd63548d3a969f08c469b4b3b846e348210cc04f0431086e027821a843b013c10e4221809e08821f5c05107d50fa602883e887cf01441f343ed80a20fb2366c6a50d991b2e35286ca8d9f1a9436746c98d4a1b22368c6a50da1087e027821e840300f410043698d520da227fc6a709fd079e29b81e6876714d41d940c78096031a2b0c5330ac104d60268134815f00e40574121807604820ffc03d03fd081e01e8206840700f41014205807a08121e5c03f0795))) (q (q (ReplayFast.packedGroup 6 0x3004791805317fe151479240539b2e2f8c791804918023c5425e8c0509562b340238bf10942206c029884b00aa3c8429c8d4517de0bd45fd868b06890156026851f0a3a2fb4601814f01de0204694823117f60bd45f74053894212ac003800500a60154177864902321c4438a87890f720ef426f842b0a3e14745f68c030a0e03bc2428f27831633fa6cbcf2300923004566804717e22f3c322864b046e365a792c3a707993c8e024840318013c86003805300aa137c1e087890f6d3c7e2ae821c9e3b108c2334f198982130c3144acd808e2fc40248c01159e2b3478a84c1098618a40f18f191e3708dc10e4f1980923004023855d17e13c5e0e7872d1b9a045278ac04717e2012459d8c009e2708d410e4f1181fe053409a4bcf829a2f3a787c1db03fd0d86174825d06c1364e6c985609e1b08f42a54f0b9afe04d21e3c5bd078e152a784c0e901e211126fcc0ef1bf13c1e2f985ed0b453c16026804b03853c0e0c28985030a3c041b449858c4e2612780c5a104ba097c3fc4eff87763b5235cc24302b61ae277ec41908f2376a77dc23b040d3be62da8ef786f637d277ac5e11b093bce32a84d71de31ab4777cd6b0ce91b2e2e286ca9ddb00a410c47c38f8620024c2c4ff08522612775c49109893ba61f2866f09893b9e37781d09dcb35fc0c285a106d134ae2998d2a903336ac40c8d649dc710745d34ee1830a28a276fc6d50d793b7611c82d89db70354163809d15461d5276ccd650b020d4a24ec75b0f7e1fac17d849d0cf13b5e3e487809cb7396c6b24dd39ba60f241d384c49dab14ec2178ed38f3a1f32768c23d040d3b3e16e86f49d9b092c1a94ecb83fa16fc1454ec98f8e1fd2763cce51ac93b16173811d062507de149828f03ee09540174ec38c720dbc3574e138d52384a760c6370d591a262ba806301010426084810b0cff1a2433f8628825f00a4011812f1c9d3afe06681c69d7b04d475dc10b021218a2710c4190bca388275cc3d91d6f1e5c3844eb589423ace07a81188b0f161c2ca844488ef036c23b4eb185d209741b34eaf822a0cd4756c76b0e253aae1f883a3022e3a4c1de4d99848636621a2c151046a0d12754c7170249150601880d70dc510ee2a0843b07953a9e0698031008a03d43784d99803e00640af8d989d4b0c240904ea38d2a103c2bb854b0d2a16cc2bb4ea18c96152a74fc7970e4111a625083a30779118e23184689d3b176c36846ed8dda1d641644e9b877a1bfe3be86fe9d3301ec2794e8d9d1a317a74bc125001e084274ac5e3073a1b3a710c5c31c413a4e3be87149d23066460b4e8f81ee3342746c51f19913a2e11c82909d1316342d0828a9d0f10dc22085a29d0b11640634e839ab21e021f1c0df07c53a062a483cc9cff03d408b4e5981ea396273ec547040539ee11882189cf30454004809c9cef12f409a4e71895613b2736c0f7022d397621c83c89cb31f9c72bc7191ca3373408b4e4b8012027a716c31f03b208526ecc3a7102215941e64cfb810a33ea6dacaa30e05367e08a8e43024d02de04280b699f702d467d87029a0703f40b381270e361c9a67dcaa3013d3346043809d02ce1c8c37b46078c06181c64dcd65185f33ec1a94a29884613fa4e5c4951c9e13140998d02932f08e4101492984760802343c13b1cce03f4382871b024d19c601f8d9e8ab31aa4351854d9bb225ec491836d13c90f8e04580ae85671a4473682b286bb03141cf432189221322159c5d708f2106423385b71cae168c15984610d22090c20183210aee0d742a6809507c620441f58445005a02b4130454d8d8a0e7a1f1c5d708f216dc20c846108ce1a441218e570b46025473480511c96393c26481dd03ca18441a085d708f216dc20c846108ce1a4412184031cae168c190857706ba0acc122854d073e0e3436a832b068e055c18b836b14a2294c31686b1100e20043df8d050cee181432b8353132d0d7602884191c960d741a086710c961b1455f83ae8643175c23c841908ce16dc72b85a308c2100c121869100a2392c1f283e30ab215742b18e5d01be347c69c85010d0e0c841598095125218ac1a080ad04c200a4172849b0c5124a65258a290656195433b87f50dca0e7c36a80ad149a36d435643218a52056c04a82b31cd20cac4948e510daa0d0454780ad034a098417281dd062e18ac7168e710caa19dc3fa86e50d6239dc3f4832119a22a0a190c4d51cb2326c6178321139539c650f8e59148538b67168e7112420dc44f14e2d8caa19dc3fa86e51c5a39c65478e711cef123c51d4e5989a6318a668c4d718c51a1e697839b06b609741ae83410d0e3962494ca2d048a0e341958e510daa02b40d2892913b228bc1b88916925327645138c631252136c53f4c6399a214846314e758af23592739c7b50fd939c651789ad14ae29144f28a4d0caa0b8426b85290c5e19e437a87f29cdf0b843fe49c98f4214ea494c62d1392135c49486af100e20043df8d050cee18141a949c98c5a289c32a86770fea33e437283530faa0b844e44e6d8d461a9436d4e6b81fa0492733c089016932a61fd83f71951395e20c84790bae14cc2988691048615dc201846092bb055c18b454d88f210642eb854d08c111de23b84728d731a441a446878d721a1c36d454d80a2153420c85b708f2175c3488243080615dc29884671cae) (ReplayFast.packedGroup 6 0x40461fa9010a00b050c8025003880a400a474c04d11d13dee0a18f7a9f0b03447c24f8981a23e227bec13f1ef9028606880a09ebf08947af50178282045a67dc0cb19f511a61fa84689d6b04fc75a4dd9881237626b1c6531ac50e9629683a4a017054c80b50098806402a7c5c23d201110ee206843a88af100c22b4e7d847a39f217fc23b05fd232e12188ca9edb10247c54f1f846e3c7a72ac2251ca93cfe2c48f6c9d4b055c75240b7819602da729c2391ca51f9e09c87e698ef19b463b47dd8baa1f723edc6a10fb51d4e06782cb1e7e1d4a029c04300a53c961fe8f249e9b037c7a64e9d8cd63a726f6c64b1bd936561fe8d94875b0ffc1d643198b160c622abc3fd0aad2d3e01e8b4ea03f179406282c090330e4440c880ea03b092c1c883529fff0b9c7ff4173883636bc0b983669ba305146e84e23859e388a7fbcdab101a1ac26fac6651fed1f860ea81d301010f1e32581fd0fc20f1c12a8251005e0b9c08e8316870b0e146fa457d8af215f464d4db7847e36da80dc3cb004e02ba80cc23903fd405e25f8134a02b1fa43af83248dff12e409a43c381ae10b41e186ff0145404e25980fd02514046256844907b1403e022813f0ddd07ce0ec81f2a01b017c02c80a30dfe0efa805c55d07d140262a48202a00f00dc3c386ef000e0ef20b5c16b1a79401617a811a8df31cac00486f88e671cfc3995003807e03ac21e808100420f2a3abc7570e61400633484ce9fcb03940634d0f81d63f922aac2411a1d115e2aa845707d13ffe172802e9cf7076c73d4ffd81ca12127fdc5d7083216dc2d14ff98b5a105421748e9829e23a27fbc6d718ed37963548de49a5f3574697817782ee05cc6b44ff5882610ba7f9c6110c321a5a3f7c4c70cd21fbc2624ff18a6a14cc3118617098a0ffc1f44fef819a074215fcdc50e2e02d40048124856f0afc2cb82b69fdb059c391870a9caf03d472b4feb87ee0e8c2248f9a9cff04e473f4fe987923eec1d484609fcf2a8c7d84fe5887a02ba7f1c0850196027a7dcc42b1f7109d613a85a29fc30e8c7d64fdf88923eb27eec1d90421342601b83f71a8d340e2558d088d0f0224066813b0d0e340c2858faa802f007400b8159081602027edc40101013e160448f849f2b04ec7ca4fd988563ec279dcf3b013d3f5e215809e8d0b1cc40e4467d8d0a19f475d4fd5810e3eca7e9c42b07913f4617a83388527057427a42898512163c1494fcf881e13d21dbc08500b62a8c6e6809f076e045a7e6c43f1e293f2e74f83dc9f9300ac7404fc78a46073a7e2c15d1f053f0e0af83469f8310241e64fbf88060faa7dec15f0d2a103c2784f399e72071a7cfcf9f02293eee1d383fd07913ee62238f929f6f10f42424fb5880e13b27d9c0d7085a027a7d8c087013d3ebe3368f809f5b0fcc1ec4fab8276375c0934fa9848602027d3c3371ec71dac38f4e578272395c7b14fa5846a0cfa7d1c0cb085a113c67d4fa1810a032c05a4d9b838e366c19b4f9f9b9a3e7639681c68d6b1b5c35a4f9b896a0f627ccc23d1a3d3e5e20584f285db077c1764015802a006c0404e79954639e27cac0451b393e4e20580ef09093e461d483ca9f1f1fa43e885529f1b01241d18d7085ff0bfc1014e6d848615da185c12106020c2c3144091828239b2047c08f0122168a7c5c54907953e2622780b49d0310247404f87853a02ca787c2311e1d3e1622580b48de300cc37840a1810a10b40504f838072039c040445b88aa116c2d14f818bc21b4222fc62d0d5d117622e845f0b453dfe15282af0b453df625981269ef703dc17a81149ec308a47b045478a8e35127bcc02d04053dde09d80fd1bae04926e8c1171ba2137a7bac6bb0db5342603c8d089cb304e472c4d3f839234fc08b4d0f81e2343a7b9c03707f2351a72ec4051cb92aee04480b295732ae42918aba8127024c6b44f71819a1a1a584cb090a462c127b6c59b1ed92b564ee839113492b4e5698b2b16ca0bdc56a4acb819a2b2a7b7c6d90d793db61488997051d3dae5688145163d3d761c485c10c1e1af436c8f5c9ed310b406b80a29ecf0bcc0a181149ecb04e47b1c0f502493d762e0860f07121af42fb8f5c9ec30c6c19a4f5f85ee39527aec5310b82183c1c4859b0c4a14cc147828b03423cb411e83131cbf397c2bb4ae3829205045714d339a6608727adc03d00720a427acc0d31eaf021c04e49978a6214dc4cb4f5582b213d2569cf5515b20bc45694f5585e60bd45974f53970a148c5c5495d868225741a34a8b83b22a2a7a8c0d301b62ae273ccdcd1cf13d3e1848d969e9b022c0634f4b9e922c7c28e8b1a9e93148428f8bae9e8f2b8c2918ae09e8b1c740934f4381ee228a7a0c12711be137a4bac96d12ea0eec4b44f3f9b8a02ca79ec0d3010e027479dc16b03913ce6754872a9e6f14c429982430aee01f41a44d978a6214dc6cb4f3596da2dac2168aac9e6704ec0934f318c2e188c2644f2f817e119a796c5310a6e08f41014d0b8b520eec6854f2b974a12845dc4f299632128458f4f238a6214d41e646ed85321bb2790cbb91766148c591481b8076206a78ac0eb090939de0c1817f1ad1365e11d820294df1afc5348a6e959b090c19f481b820202346b445458daa31da0bac17902ea00ba029c04500a62f921a2c1531ced01560a984bd080213c2029cacd0092)) (q (ReplayFast.packedGroup 6 0x1fde1c087f68f5328cc3d48a471c262d9c6e74e138f52291c1048351134a0e544a78259070240d25b3ca3304120d4454486730f52291c1048351134a195c44588870c623fdc520866f1c2625cc1a0833116ce40cc3fa902495130e0416d816f06c508267728ecf148e145c513851914160d444ee85610916269417086a10cae18c42da820914823bf44fc85630ba728fc2948385a08222c2104c39105c21a847038771041225cc32483850d7a246c1b5901c84131a841708e070ee214ac32b83311d9a405448d8209041e253c127901e8ac32694523839105c2195c7fb8a410a32282c6e785d30cde0f942b085f504122a2423150d78c6222c2772cee51465431e2c083569dcb140c1a84ecf86a21b543734b9b846e087a3d4c6d506a3222c44383511e060d443d48a47134a28cc28c8a0b17360e544a78259018a05bc1b28e33833e07025cdc7a9148e28cc2458a4506a219cc36d89a50cae18c45cd8e1902de385416e8972988b06144c28ee486a329143d48a470ce61b6c4d286570c62277417083911736431c1a88a33091638621a8ca4517361a6c0b8850119fe2e9c62289f9141610442d68cf70b9a36c440483510f91386634d87e90fd6204c4038e748f5329144d2863121ae289c24487a913ba42e474e861b148214ac34d8e332122246c4b98b331d9e20023d4d0d7144e1224522869b134a195c31882e121723a7430d8a410a56381c3d48807021e430c6f186b1123628fc1b5836f1c3225ca86bc66d2171384e324837b1c25326e1c985cf049a326a3d4c6310912135437a87a8a1ab03142f287630b420af2869c69d0a56171c76b50d19a0a1f12867c649070e1af2866c5031465432e2e884130dd141ce20b9072a193346c0954e759cea1ab2863c67309d61b6c51384d519b105e60bc842909fd36ce6d98ee88aa7171c2a94a89816203144a783930b9e09345448d64a18b1efc40250c386e238f23f6c36f0fd943060bd8d5ca117083c2e5908a9e2b16fc12785d9059e17f4147856b1e2942f660a8171217942fe127902ea17b16545d345c98a5617246b741f9a09a07e2181c3030c5142ee0ca84fea17317543684d7f82f6355c2d08d7ea16f05ec67f4d938cda1b422eec3e50cde17746c950b587ca364a859c3690c361b421e2c3c50bea3fa2858c3e50bea118a857c0c5056d42b62e78d64a157173c763cec7100142a637286b09a4b1a9c2ec8d24a14f1dc440a8ed89fef35d482a88128c0f160c30342a381620a8a3f6cff70fd9363e2ec8d8ea14b335466684a11839409e2ec9026a147101c27a50a18806131a0fec52b082e07f2156c831055a230284fc19f1725127624e8806a08b0e6c0c29044a13b19b46c2509b8706425a6c6c5d508f236326a6c2e306f2353284cc4790832111284bc2cf049e1f02722c0f5027239126f3c39d1f010dfe1bf8de69a9b0e646a64ecf8cae3b3a84ac40707a11f7e3ef8ff4a12719b4846504d807e00f42a541f983f24132848c39b2105423e33684c4a11b178c1ce86d0a1170f5c7c750898f42386a843c17b04b2355a712c52b1c49421602884951e320432054c5f70151420e0b78e14a10335b483fc5990c511ff617086370ff941f6334864505c62afc6ab4d6d85ca35b283dcfff0c5141e6244865e8ffb12243fe4d5785c6355a83bc39706c941d620987c8a0e717443e447fd8cc61ff23a3c7470e6141c602780510ac141be2d0828ca0db0844835c7470e391cce39981f49cdf195c737506980fe086a833c65705ba1272832c1db0435418e05a90619b8e072279dc08701a63cea722ce450249417e07b81149e2f03dc0a08f168cbf14ac32f505d88461d8a71bced31c6d182625187af0c1134ee248862883fb172437440a9870637b40fe8e191a76090c2048289015234e2402c631100941563189054a0b7179421185a2900b1954402465f8cbe1faa82cc123099d415e6f683a9078e09447dd8d92a0ab14ac3299032893b18c424e5053880e0f221d4c3c70a6216fc6f683a9209d414601e8039051141368268ea0a09f37b4826c409079138663258e189c2f0e5c70b4d238b6e348a717c6571c5d412e07480aea09316c43e44de1847e0b621bbc3771bc1398603b8e60a08f3c044c28366a08b0da42cb85a10da2410e30c84fe9c730e6471c44fb8916105427d50418dea1f121d4c3a90b4540de11f834683f307e40174d8b9b1640dc1e4503f87520f22818c397206140f603087a708e140ee0ac8120a073165427f43b18762126a81bc4091b1540d60b78364a0671a7c24587e89e1b0d1c18a4d8b8a963c340ff47638bca362a192c259072e0da214fc325053e1d443b14ddf84a2377a818c25916e940be16785b9051607a4815502d8b023592815c5a70c6a14f26b6c62705ce35b427f495d92ba0c42814c16f05c635723eec5b50fba182c35e5027849e16e42d14db19b623592761cec31b4e38aa766c2df06da3b32812c3310cae19da7c7c52b1f1d1a262b986889c1f1aa470743b782820eda7c6c3f11f190c2e0ab830a9a7f050469f4eaf82863aba55fc6a9157d0ebe02883ae9033197440c43c787060f1a1e1c3f707851a1e07e86869f5703f47d5502382760722097c06f025d3a9e09d8ea6a043051c75f4ea384863a8a303c57f0c0d35060198d40a03b0b8480e46ff82a61bfa809c13f2025) (ReplayFast.packedGroup 6 0x28242868a0a8a83140c29ec3910cae0a846b285791dee0e14170867b0c6214f43cc85410ac20dbc76b8919129a25c4127909b0b720b3c4fb828b1d9633dc0f4908914691e6654c853d8a7a19ec31883910cae044c3c0c4db0ee219d229ec3910cae0a846b285cd142235d4529867307ca14f233dc799110e0e4432b82a11aca17342bc82e10f0218b433d478185420e4432b8d650b9a1e02443ca990ac2246c2868918910b143451d4781950629945b3878088633b24218479987220a846ba8a850cae35942e685791dee0e14170867b0f32221451d88870f421ab233dca21140a108c33d4a858c5a18bc53fca530ac62932443ca3b129a42fc51a48858ac628da150c2a10cae205440cc7bf19da044a150c2a10ff7140c3d5ca170f33143450c42a190261b941c8865705c21e6431685610542245476b8cf71232140448842a18f3218b417086570722204c37287ab05421fec76b8de314351fee15088130dca1fec6f18a348ff71404150862d10261b942dfccf71bc627ea150c62d10261b9440a87bf0722195c170864b0b7e413433a87fb0f7a0a8476b887f078e27ca3fdc62d0a0233dc4fc84db13e51ef632585bf209a220c67b83c713ed1eae3cc854106de18b440986e50722195c170896d1dae33dc4b8850112d11ea612882188f331e640898a828f3320543df8799144114f6517853d14411e6632b8cec8f03144453f47758cae19d233dc57f090e1ab440084ff19ca341433d47718fea1fcc3728ce51ce91d5e3ab81c68cf735940b090c68c13175c7084607827e3d0227cc5ad20e90a8667b857f09f220046728d05054115861b8854089530eec2d4862f0cae0cc430386790ff61fd43cf87ab1c360bdc254453d8a2207aa218c62f0b5214f21c2c36b086215041c287710ac112362f2848c8ac315844bd438586d618242a08431070a19cc12588190b8e1734288850d14ca19ec51d477186d60e441708657214e1efc363c633204919ee5428a7f07cb0f94772460986d610c42a08a448b03093c2ec82cf057115861c189228a97176415d45418cae150208ccdef0231150631682ac891b031415d4431891a18cc218448d86d60e441708657214e10c43df902488630e1c4b6838586d618c432b839105c2429c3df8ce902250bee26d811285f30f9426742ad85c20e442be86af0b023c5213ec27104fa168a150d02d06ad08262958e830aa107b629483bb0c1105b60b68133037d07ae4d281138412044c1cd81ed02260e041508a330916291c34e81ed03d6044c32b82090c62344451f8529072e253c77b88151c5e3be44b942a18f5207b20fcc25305b107b60fc81ed148d07e652281130cae082431881f913f233dc4008ce51dee0e5c4a741f983d608240fc8501146507e61c685190a2e282c513883111823bf415682c301622904150894e83d7044c0f5838103f107ae0898209073607e40f58a33148e195c1048113072e253c77b88170b9e1a7c1c6850502de27e475884150a2e14645138a0b0bae1e64520852b1fee0b6c1b38d5d048a412448d41f98ce61b6c0f6c113073608220f5c1131116221c0bd904682c7192c0fc4113870a0dac24689dd05c22224442865704120e343188389070e246c4b983311d9a1dcc3b887750f361d6c3df87bd05f60be4088811303d207b40f781eb147e191c2dd854b0a0614141da8409146627e433d83c909f610542d884dd0742058c218842f0dba15021c2c385091a344451f852913ba0b8435086570c6214144fc85611466122c37a87c521ad0e1624686d507091586281848d8ac229141c289dd1116221c32b8209071a18c41ce894f091a28cc2458e6f06de0dc44b9891b0d8e28fc1e385068d8f291424589dd05c21a8432b86311c0112364ee82e10d4242f40b88a271b9612342448a412116282a2b0ca4513ba0b84104838d06a2246c1c286c50d8e1a94350888b110e195c318839d129e09342b08a33091638043f68a3f12e637b482b83c70bea15ac52089f91fd214ac2d68a0b20e61e022b0c39d129e09341c6835112361a8444588870a0205c44fc87ed0b5a33dc4b988011ada02a451f85291c02432c2438a2914150e164ee8209148e0e7c70c838506d6181c1c38972870b38642b08d11147e14a417086a10cae18c428289f90a0628cc24583848ac338642b090cc9c33291c170865704120e343188673148a1b6c1a8891b049e386451f85310b7e3b5c51986a720b6282c2e68f1506d63b1a78ac57d1b613b5e245857e9d8f16fc298824f0d4e416c84b8f149c330b841c683511236169c70c836b0faa36c42c0c8010b0234144074e19849e378c404879f205d357e1268cd08fb7357c6f147998cde42d22c2c01d20391236211904310c511be12682e10d4214a41dd85a91dae1bcc3748585091a1e343cc8dab1c763fd421887db08de0d4a668c76d06a511be237826b19a115fe70c857b0afe3b1c356501d80ce0482700c5291c02378a80ac3e107653bde1ca90ac8c0f0cc41c882e10ca21a84853860720cd073612588188397072c02b81cc9dcb19bc24884cf098a3b3e0988fce9c27054409a4b75881a12125b3c17119fd2a2612690ca86a3092c1b890c31b4e0d4a104c35104121ea627b90cc8ba70dec5ba858f1ded08263d48a3309161a7c1048351134a195c31883810a0a2a2468885d313f1)))) (q (q (ReplayFast.packedGroup 6 0x38dc5164ec99bc6201c3d688090f36122c1dd8ff90a3a128a763c3bb0b523b1a253c48b0776129a763c46d0fbd3a5e3cf8818901f0ca41e990588f6b1a7417087b5101d3a0e3228a389ceb19145074e318c8a290a717c6450c92295a692c645143d292e2698cb2932b03dc3c0c1411f3d192e322864b0f02292a4a8c65d05591e063c0864b14351e063c0864b12a238bc71881eb132a18ac7068d730c9614343078d24932b38c43288a8503d51e067178e3103d619444ca862b0f012656718838d07260e540f58e310a1a192c4ca8a35111e22347814db38c5618446d94e6f8bea376a71bcee91d9e0be2718ce370c9638c271bd0911c6d0d5e40388010f7e34141ab860519d917c62f885a29ccb0f842674d858baa361271dc6130c220de40bd83670b4213fa524c5b7149138c671889de9c6f192c5274d25923a28d469289fa9c63044c4d34e2f8c9619245264e1b8bc2118270cc40107d523862dc88e09c2310347d44def8cca1b4c4314deb8c3237a60b88a289b5f03142324d2b8cca1b42545c225151533c638d87451d2d2a0e04280b28de732cc60b84a1195504660a280f7023119be40c83bb1c6d17761078a548b77147465c41ed8fe6279c0b785dd14b61fcc4f386570a0a280c5118631148e136c0f68253124a16c412c82450a0628f42dd8deb149d16ee4ab8a03082a288c34f8a830ac6295429585cb0de507b644f88a10a0628f42458a4707023ac434f86a906ce0b6c31282eb03da16ec2858609142517763f989e70bba28f40bd88a1113e19bc1bc90468cdf19bc32b8d2b100e1efc3168a4719e2288a695cd2b1bf6280a6d2c25902de41da6b0c5b7064a18946d78a488bbb291c28585dc9a5717742808a3d0a16291a402c16f1ab9177631685dd140633dc40387bf0cae288c6768a468bbb284c3f989e70c5a10642ee8e0d1bc6249452785d71ac1177631687f313ce195c40488070f3e35643df86c70cee25f419583790bba163c2de8d57149e40ac0f4818f061d17763f989e70d8e25f41bc84190d52228444f85dd04b217946d281770b4517763f989e70d52255c2a88a551a5609742ee8a31100a288a6c7c2591bd1358e39a8f588f9310543e44d23924a07bc4be4a7f86de25f20fec69f03f929263548d8e91631a9c691412f80ce04ba443c63b1c75154e32c855290c316dc84c48198c7622c23eec5ab1c611bfe36a87dc85ff042c37f41df83be0bfa218c4311ac51fce08982a114451e662d48a9c8ebb182c2a2466f866225f22e4c40b090912a623c846085f708f418741138952122424582fb144a044c28089f50c62195c2e48a8519ed172617d84a90912122c51785bf8a062892254c6310952135432b85bf0af63bc2254c4a914fe16fe26a86310cae0b8435085be8953135425482fb0ce61b5427586310cae0b843508bb70b7f1fa43fa877489ab136c0f544a985420bec2548489146112a625482fb054228c450184d514b6044c28185798a1228f226ac2a105f628c4318832719ed12a626a82a105f612a41708505085618c432b86a114b638044438799064e430a26ac2a105f628c2254c4d514610ea631887e90cdd0c9e862880685f70b8432b857905f60c9c089863109b6221c1d485010ac612a440385be8953195c54143a98baa364c1c68351212618c4350850102e233fc5d384111b3e0ea4496897712d217244b543a982e22e9c21385a10822163467f86a707521d74254904f10491d7635089fb12a228342e4ccf70b5a09342e443a99126225448f83a9149115062dd904c88df01c401e803b00de0d1c187432788de15e417d866d092218c432b867305c217542a28d93022625ec1c684db066219e43f9875d064e048c26484cf080213d403a815d0a8111be2bc82fb0c62195c33685450a0228042ea8d93071a227427b909302e2255467f8ba71422163420885d108de12a452642fb9032218431882a114b625f417d8886903320642d9857905422284254481990c20a8432b8a5b149e378c40c8806953b0eec54e44a982e22e9c21384910a0205e4325904d1ada058c09984a89bd7435c7648cec9a0f01e46f54ce9818a341a3efc4130fbd2a762368ff490c3140c2bc47bd9b4e19ea2bcc631153a15e408984db110e218432b82e112e233a44a6838f06a224643de8a351b3f2a146f147bd8c622a143de4ce9a12615e254ec57910c228ec54dc6d518ed1f0e3e1855090c3044c54e86310cae2a6c4304a9d98ee1b54089886114ff14a42958a7e94cb0cc449648878cae0cc41b78e650cf115e61508579147a18c432b8113110e299454dc57b0d5a2a164038a838f7e33b2532c6310cae122c35082e11c02136c15090330fd61fd4403867919ee38341988798910f0a8443085290a562a6c2b18a9c90c3195c31882e1206619ba3ccc89f1142293c501897d078e249233dc2e110c115e608982a1147a0a8432b82e10a0a15e42b18a5520aa19be3fa8cec8af3122c26d86310542195c17086a103db293c0f68a028a8312440bc8b672126031c29ec171037912a608e810c870b03d46cf42f98cde0be2150c53d0b6a1e64150867b0226144426d850d0a82195c77b83911aea0e142bc8a37144a344435e8efd146a19244fb84a912e11e6615085410722195c6b285cd0ac119ee2a087aa8af314342888a37129a289406290b08ac3) (q (ReplayFast.packedGroup 6 0x3cac572465f8cbe201a3c6c78d100e2cca697c97d113e16442cc86250b1229fc1b989e71a5e2492827cb0f16260bc458b4aad96a22cac1338aac965308b41178b28a09b185c30785f50d2d412611780d9059937062988537007a08e46e08200a08b14cc29a84bd07d51da61b98768a08705dc1b34f539ea62c5a5d4c035045a3b9a55bcba9173e10b455b503985be1bd281ac1ef124940be0ce8444a05b2ce45ae8267157940ae59c8b7305ea2b92812c1a30621407630b86230c4a187430781b1035a2b7a754c5330a6a3aa213cc5310a6e09e47fcc2390401358e58c8ab31606034c0a08d628127041c0494ff7881a1b0a7fac0d31fd305040e34fdb882a105c4f84fa981da37826ddc40b1b753e7e0f58a42918b07ac4624f9989aa19e27a0c307067d3c562b9857501013376601845119b93c363368491101d38762118e1c9def019c0358df509e936862eb8051009610646d04ef38bb619ac8384d838ec6360a777c40108161182674c7631aee33a2774c03d1f31345e2008345097a00ac1f3480f809a014426747619a2e02d22a9c659041e35f41ca8817102a35643b0880f0aa53b960b88ba698cf14746334ee3830a411430d86271e8121f643e887f01013b660429062842b0c7c10a4ec780a23f6a73acba70b2a364a32fc48f0cbd38ee1b8824b0726173c2ff4e1d8bc211aa6bbc3ff07d535361ab86a70b3210a483d4d3b8d4e41fc27f4c2f86ae1a9c248866d21022e9a0b1c497093216340b142a3854611aa3b6c8010d650d563b683548d8714cc29885768c0339d440045ff8d8617fc3008c2e8bff35942ff86c299af197476c4a9d8b6a433a3e7c1610f9d29c611e820094c70ba412e836894bb0d5c18b8313047637ca49fc08d005d24e62d38d768fb71a9c69d477586ae00f401d83148cab11ec797464b82de355a324ca6914e119161ab8071007a00ec0378f0c82c710a420e81628a9f148466b43578c920d5c2a78a5d0c960c9c77b43e5822627521abc54f14ba192c31584d50c923bdc40387bf0eea192c52e854f03d6192477b88090f36367c49c83e50fb61914308860b1b0a1754368838d127e38dc4c7899d06ae1e6428581610caa3b8c4d1493f8c9629742a7864903d6367c4d4493d8a523b1a254c419095119263ed860b1b0a153c52e8649137d24e63ed90910a9e2974498c93913b10f962a78a5d07ca24c449cc113134124c61f287db0c16276470e894a87cb298c3ed893d21260f9232ac93f13610f96325854f14ba07ac77b88090f36367c2d386451a9a24e41f28931153a19526a6c54f14ba044c71d893a927b298c2a78a5d1a9a3b9449e89350226250249ec64b0a9e29740f58ef7100e1efc6cf86450c22142c49e89311c6e24e249ec54f14ba195c089893d13c13b9684987da9a9b1f6c545c5d52139298e32489550fb6153c52e86491a9a26fe4f28113135924ce0238a8a8cab140449f4357849a0d5a29dc3b90a75153e77489d714c6192c52e8eef1bc620242d3869b0fb614a432286110a9e194c32a8ee48a9f298c3258a5d1432169c3158ef314c6192c52e8de3100e1efc4048d590fb618ac3088f150cea13442a78551142a424c4a4454f937e424c499908f07a6153a78aca630c963bbc6f188090b4e1a6c3ed85290c8a1844772ca15143a424c71b89491dca2812777cee913ae29745318eef0c96169c2948f15140a285c28089f31bf62a244004f41a0721b4278ac7db0c1642344a44eef942e18446f44da79b4e1f521afc35f1e013ba684887da914b19544524ecf86e22492754c40307d1153e2e5854e9d2f16a477488189c4716e47114a898d422a226cfc6531b3d3a0e0ee82609393169c4e48de29c5f06942224e17834a21823edca5d0fb607b60f689ae9b67044c4cd493f93e624fc52e899b0226274a49fc7db14060e6c74e47db8fb618446f4893e8fb71f6c52e86510c96192431581eb09aa144c50885a71c5d2a661c98e82927f3b3c52e893f0542268a3b2cea90eca349a49fc7db14ba3a5c54c493d927a36cc49f4a9993b6385c54c894d1d9f29743ed8e978a1a07aa54cc7db14ba192c32481eb0a1a3a5c77b8a989d2f20046728d7d13453a0e1ca898e9ceb33946be4db1872a36c23edca631cea252432587db1afa267a73aca5d1cea0a844cf4e759c2e275a718c5d708c138be7778ec09a4b35cc74b880887c30f842304a638c92288252ece311cea14343088a5d1bd23a0a52ec645147219147178e310c9634943ea88090f3e169c2808a631d9e206452e4ecf90121e6c54e89fe94c738c473a86450a26298a692ce2f1c6239d432585a70c8a184478a8d251d8220046728f4112a6278c1c98d750a2614445288ecf141d3d0678a864513c638bc32585a71a4a3b04404879f06d619141b890bf12413c563228a1f06d638bc32585a71cea3b044008ce50c8a36944a98d7d13553bde2d38ec09dd33b4c54e4e4789a6391a73ac6451cea2962156c371055939d6774864b1c5e169c34d85290c8a182c77b8e75143e42344a98ec10ba2093440484f90a0227fa73ace751d053bde73a8645147219143088de9141d3ba677486451cea38ec51c4ee98c8a278a73ace750c8a142c5214ee5849a41ca73ac645143e122c73a86451c5e1a6c325862b0c22182c6f188071dea26ac4f182e11c02381c3318a511d9f) (ReplayFast.packedGroup 6 0xddc54c4aa98d6a40da165cb450eaa1c345ab822714aa2e8406e82ca94ab17d45d249cf844e1c345ab49b5895614cc29a84b1096a2e8c70c8b9e90cf06c40d78b95061a2b1a42bc0cd10ab06ec56347dda08a2e7a13cc6250c1e09e418989968f8f066458c47c383362dfa3bac19d15651c362fb8ba48ba7050408a448da0e6098c04e436d875e2e7a1a9c26b1ca90cbe114831f04210c362998537052a0a741108b44858f051c06c8757058d0ae606680d9158105de44687dd1045030611b8ff6802f05dc1868017071a16442cd895705720304025804f05810ae62c8859b0a6634644cb82b88183030418687c3135e005c2cd85310b1214cc29b836d06360d4c5978b411a660cba1a9c30d06a605dc4ab80c10b3616241c582cf1b710db6060830d0f860d4c0bb8017071a255c2468b6507160b3c42b4353802e0e342cd86251a9d05de4d78017071a166c312838f13ce228444f8176861b26bc00b838d091a166c3128775061a0e3c4f388a102ef05dc1b4430d92ae005c1c685910b3614cc1868d1905720b3c839430d891a18943079025062903064d78017071a12342c8859b0c4a14c429b860f1eba0c341a989e7071e03043ba88a1137a255c0908a7105720b0418a80e30105030629b8f5d0a620814060801686a714dc7ae8531002e0e3418685d3040a03064d7848d065e0302186c6d913790306595831b02422c9a041c6170c1e1a5c0ac8f14802f26bc4de801712ae03041b6808311420d4c2fb830c86a714c4527836d14b60304041836b13ce0b843ea88011a0a0d4c12582cf12490c362c48063061a219c30b860f091a1a5c31186250c3a1a24466815902ee1c340d28ade861b14cc29b8233043907a64da804f0b22166c1cb8dbd136903063e385910b36030409082ba8183020c3e38625091a07a442a897d061a166c2c88ab50a6e14d4060811d005d26d631289ce90ab1dd442a430d891a189430783150b36164455a86230c4a14cc29b85351a320c3415d82b9018206ec0dc8e6283d30db452d81e905de18e434d82dd01060dac298853314aa293c4f385a70faa0df44048807065e1e7c3ad89b51c0d215e2c8859b02420ae20f4c34b05de0db4041838b0d420b741b585270a6214cc52d8a55149e18e433085a70faa2024403879f0eb61fac42b81e9136b14fc17e849f1445215e2cd85891b71206e17087d1849633423e3c01712ad0db6041838706d91d4e0dd810c86db020c1c08f5d0a6225f44f38a4f20fe2492090c5330a6e3c6a041c0170242020c5bc432f92fa40d45274083891a2d941b686250c1e1d4c577832f0eea0c4c07f81b1037635a458b8ac50106051c06685dd01650cbe197897c8ea712345b285330a6e0c7c78d8b40865f12345b2836d0a6614dc196832f1682088415a8d151a322b145aa8b2f15a61d4c57f881b1562099c0428eda8ea702243a9432f891a2d94197831f15de06dc0d881bb15fe2c5c56280cd157617766e2872b038d0db6026804f1e81048624685310bba0db400e8067115a215c0908ad286db17743e18f5d113e25f4492836d10d2279a3e1cd2f14b5177600b848d0c4a14c429b860f06220c4c4ab8a711eba296c82c8e22802f14cc29b82950442005c1cf89b51685005e14a859b0c4a1f0c00b836704f214cc29b82210a62293c2ee8b2706f2357469147c39142227c0bb4017852a14cc4da889f114214cc29b829504422cf47d4836b091a185c2c886250a62162429a860f149e26f400b802f203e24943e185fd0d2e103c5388575164e07bc133897d15520c5407581590029005e7d4836b002e1f0e2998a55137a14c452786d914b61f0c3ea4017937a14cc52a8531149e14dc14a8221167a123430b85910c4a162430786970aa21f443e3901f124a29c43ee85fd0aea2c9c4be8267062a2aa40758016a03f18944024fa98b36189429b853506ce06040be88a1113e00ba7a0caef063e2d02795c07d00fe0d1a794c07d00fe0cfa789c1571e813aa60af8693068d3a5e29985371e25397e1f48b9e939f05dc19249c39e522b424dec1ed14b126d62ee895690d3166c31290428bbb17744d7448d891a291a433c5910b36162416982bb01ca17f2246c8671cbe1a4434a85330a6e090c10e848d0b22166c16082b90c2e188c312860f203e3aa42fc8f21035634ec2628648891b219c72f86950a6614dc121821d0c2e1644311859b0c4a183c2b988690bf20aec24681bb037223cc4da486990ce397c34886950c2e166431186250c1e3c843b181ad10d226d669d864892b3279c1c789ae90d3185c31181b10991219e5238e5f12b20cf434886950a6614dc121821d0a6216244ab8f2b1e422d3420685f92102273c4348867138602043bf8483137a3a5c4da4f2b9cbe0cf434885910b123ea42fe80ef219e3caa7d4ce5f067a1a442c48fa901da3d74795c8a10d11256629a85311f82397c34886950a6614dc121821d067e055c5a6908921023cac4ac50899cbe1a5434885350a623f0479589c2a10314cc2ee4e5f8a66090c2988e5ea0ff1f748688ecca0f7103c83a507784863fda83ac2410d8541ce29885371ff12a9e59a8aa7085a2cc2833cb1104ca2c5a831ca5b20b729fc4f35059914200ec2cd86250a6e14d440d836713ce0dc4492811d014a00ba82bc5910b121a442fe505595622dfc2168b849e57))) (q (q (ReplayFast.packedGroup 6 0x1cb41358aa31ead024e0078b03000a2b740d181a116fe2acc79e826304d609a4598907316ad01e626f84d509c5003e002818f15b90016002807916d6043c117822d16ae09e45984005816e01e45b58143000a2bcc07a8093156603e408a836d001d03e603c8b6b0a6214dc17782f505e62cc45bf82830409024e0028af301ea02dc5d0807916d6050c06b800f022a0bbc07d400f81ea01145d0807916d6050c01985330a6a1c2c38887171a8e0fbc1f98b9f07d612ac094831f0241001605b8ba100f22dac0a18033009a03e408d87110596001456380430dd61ce40498b3105ea3dec08a8b0301e6003c0f88335156609ac1bb43358a6e14d401c893e812702dc5d082cb01f201e45b58143000a2b1c08d8711021e1894307809305de0c4c08a80f7032a2c0a049c079021e09e45ab804316d6050c01985310a6e35141028b4504c61bb2002c11b0e22013403c8b6b02860014598803d01262c0c07b811505de3cb2002c11b0e220cd45ab80b717420b2c07c804d00f22dac0a1803305ea3dec08a8b03000a003c04986eb00721ce4559826703e10cd603c8b6b021e09e45988f7b036a2c0a08dc0b706da046a13fc23305521f5a08dc033016e2e8407c807916d6050c6a38047168a01e45b585310236351459882f51085046e08786250a66183c68c831481f30fbc1fd83f30fba2e8a05bc0f9160603dc03c8b6b0286046c17781150e261dac08786250c1e0c5405b85331d5e34645a28f61063e2e54579885501f22c0c07b807916d6046c177810f0c4a183c18a8143022a3734396827909b9046e07c8b0301ee01e45b58143023604546e6872d066a2c6413f84dd96ae03640e343358e1a0cd459880f9160603dc03c8b6b0286046c08a87110dfa2d5c26e8ab304ce064226ecb57066a2cc407c8b0301ee01e45b5814302360454388873d09ba09943e144dd9caa04860908b44866b03e458180f700f22dac0a1811b022a1c4c3b5810f0a6209e46a28b57168a349c18f831b15e606c45ca4191810e035404e411b80f22dac07dc2f51e5a2cc207cc0f903162c6207cc07916d6050c08780f901b2034c0668b5715662b1c13c80390322012c0498ad315e626d41c240f980f22dac0a180f9038d02de11780b681f301e45b58aa10a4e14ec5988f2d05de01e45b5810f0a4e2a8429d8b3104f22d5c117872f0ece1cb46e681430066045408d8339066a001407d80f90cae18c437787e909ba1fd433a453b8e5e1d9c39687391b9a050c019822d05ea401408a8339066a001400780fb01f2195c31886ef03e207d437a85ab0f8a14ea03cc079174912362d48ed480f317d403c4377832a2dfa164c085013909fe2fd8ba4816f17e45ab4079821e00cc31186250a6e14d405b8e97168a011c1b6827f16ae089c03c8b1902820b245ca848d05322b1c025877506ee00e40458753005d0dde3ba80791d2e2d1413f8b57044e011c05b803315660ddc6b1477584fe2d5c74b8b450066011c1b6822700f22c640a080b705922e54246829903722b1a246c0b71a910b261138047052e352203cc27f16ae01e41b68aa30eea0ddc7ab82c886ef14c429b826304ce24a4598427f80f21ce474b8b4506da2a8c3f18ac704fe2acc042848d16320274131907306ee2cc2246c7e3158e09fc559808500f23a5c5a2836d008e02dc5d08aa3006605042468b311fc60894377872f0e0a02d423681c884ff1f8c563823f1d2e2d141b68047016e00cc29885371ca603a4598822510ae09fc0c882d916060a54044819b1632050437787050165215e29b85311ca62cc403c8dcd16fe0bdc0c9819d16062c642e9c0f70ba51f8e03c836d1b9a012c42b8b310fc62c640a088670072022c6b480f3034a2dfc4e7c2f70229219e0198e97168a0db442b8b31044a02dc02387e316320504377872f1a7a2aca42bc04b047e01e455185310a6e00f46cb82011ca60bbc1318ab31cf23d5c09c8b0301262bca3f1c0790e723a5c5a28b31033a2acc1bbc19f16fe09ac7af436d97420b2e06b80db1566067458c40b787de02da03cce9700f10b260c58b0280f3043c0198b45008e01e45798139139e0b2437582cb1742035c1bb8ab2859701e457980f505961c6420583ff06da2e8a1bbc6250a6214dc06e80db16ae2c6411f8e530336056c68e42cb80f22bcc38c80f50c2e189430e85330c1e0b2c5d18f31075e0db67be8b9e85930fbc05b82cb05910c3625587e68597090c34a8ff685930fbc30b86250c3a14cc3078ba307ea3cc41b640b78a6214cc1bb8ba080f31c0c1658b95061a0b245ab80b700e601e40a89037009a3c523aac0cb150502de03c823f02a2013404081b1037600e458c8ac71566215c54140798a6614d403c80e301e203a45638ba1156602dc223844b1cbd0b261658b950592036442a42c9968a089c18682cb172a011c3aa80330fc62aa416488670dd50b261618151009a0fbc1218691010200f401c902d05912aa61658b95168a011c01985310a66219c37583ef1cd9219e0a0885583622c623f1c15100ee0d1c3488ba4861b0b2c5ca8b45061a2d5c14c885486ef0fec5d186951cd90c361658b950e0608fc3f182ef061a08fc6fa8e68861b005c43381bb036e2c645638b0310ae399c2898f16859705445a2838d05960c3414b8ac716ae038c5548017047e0a541c68de1067e) (ReplayFast.packedGroup 6 0x1a6c31c8837112e00e4446856310fa086c44988590ca600ec01f82dd066208241078c95093e304a01cc89700e201cc29c857706f621ac23785f70bde05dc01c803d0edd11be33b88590faa35ac363437b8cd6169c15688371d8617541c686d085fb0dec44d406386f6226c0e6889f0ad2223417e837b0dae018c2dc806f00da01c4039881d10f90bf61bd81cd113e21dc36b82fc82ef208c3c6817686f71274432849d08de0dea33bc8c9118915066528bd304d631fa24ec38706f70dec24e866b0a891276038849d0a8201cc2bb449d86f61b4c332864100e201bc19f869700e631dc276437b913e073624e889b0e0220a4037803b007200f403881cd06d60994134882f10ca2f04420834905e62f320e6c541111a20a433b806f00da01c403981cd0db2225c328885d10820d240f7888110d60e04554887c839b20a433b85cf10be2104417837b10d6073442c485f8a822234414803d03de322442f838110d5217e33b88810ca2196444b856711251c06414887506d6217c2a0882f10ca22bc13182ad00de00ec01e80710e0222341a481ef18f60bcc60648c9807600f417882f31821231601d803d190a0bdc60d48af90ea0dac42f882f108121d624e88751135220616f8c9a90eb21d4414854104c60ab401e8701108222340f78c7d0d7631fa43ac85f10bb0e1c417482b87022192414c49d10ba226c2da88291056208a414c6770726217424e8875113620bc2a0806f00da01c40398841111a225c16f85290c5e1944856881310fa40cc414487590ba127444d88658b6a19047b7485d893a217444d485f893a226a42ec389104520be2da83571ede11ba415cf5b04a621aa2ffc3710bfd12764c0849d10b120761cc8822902b0e4c715449d855a127441b4677855a20da24ec6771afa204c3728d73093a21dc01f85690c6e1aac01c841d0b6e111403185fb0d5a38a4417836b20a1127633b8815093a2a8240acd7d10261b946b9865d103a205428088ae903b35f440986e50ad23b042d3888c902b20543df863706623e6233bc6770cba18dc1568837110221041ca82dd1dad1d6e1ab882a8cef19dc1ab865d0c6e0ab401d803d106e21ac1ca90ad1a02204c1b590a88cef0b841c8865d0c6e3b5c440449d8542225a1ccc3bb0f410bf62db8062855b207424e82fd13020e64411885910ba1d6c44d86770cba0ab242ec63b0c6e22342a0889a8eb70bf424e86f58db22a7217ec49d1082207417e856911190bf641181ef05fa226c2828981093a00f401f887707761b6464642fd904607bc294898107320dcc3ea8809100e20043cf875b19ea216431f869d0cba0b7437a849f05f920a628188808f432ccc3d08cf48cef20a443546458c6a33da24ec9810c8a29bc1cc8897093a349442e8039007e218442f8513118912761cc889705422a0c53788970732194432285290d3a2aac4208b3306e60cc416e849c8c8b2acc40387bf14de225c31683990ca219dc5338841112e00f401f864510ca16cc7504865919221940898874956729bc55585af112e18b4357836b08de29bc5558b3310812aae40e882294df226c5378aaa8f6b19743da4aab8a0a21da554c06f007600f403984f509aa303c64382f3190529be44d8541111a29bc44b4aa190822a0e322886a94df2074411898100e201bc1a3803b007a29bc1c3830e94df0eec038806f068e210401e803f03de3204533c33110b11916171864494ab10b47f149c998920bdc62c43998732272444f49cf832a33fa4e4c39d0d690c863368320936b0f5c66f4399912e0e644c0886b022621624c0c07300de01c4036887c8733227c4c0819504b2178c1cc90b29303362444f482f8b4e16bc41747d18b5e1f4249fc085019607c454149298c76342a433c3bb19e91506323854090af013c02585a10b2a0b022afc3a300c21e5c73883d887d3031c0138025012a025c2af906907d1210e09d8f38906b16a477f476b84820202102c15d01f1024e10280930bf23d42303cfcb0fcd024e10280db00ae00141da85310a6614dc30780391ca6210c30381a5166a012c045827f170a35a45a480f303262c1441a80930376215c5708b970e260bdc3b58d411ec22db47518f48906b210c303804b0072022c41a8d6890af2e1401c8093139e2b8242ac4b1024d0ae602b805b0571210e2fc8204906b188c31287e285730ae409347f587460f623a9d06d02490ae638e879507b1081606c80db0c46189415c875316b2012c04580391ad2081409181930fc7068408647dd8122373439681ca840b2bac10286250c1e185c3118d3b087e0f8c7ae85068faf03dc69f436d87e6351a002c36d00091f1e39581c88f873f9c37546f181ee1bc23bac2430ce1024e026809289bf0fec2388dc309bd1d4e06c80d315551c360a4813b15ed1bb60248047168d19d67cf8a188c63051c5b8460781b62b2a29dca4303d62602293c0fd0c0d13761218d38870b188c31281af035604321bbc13907090db629885351f810cd638d8f7c8597299c53742798c6a2722102c04d020e0cd20f8cdb5013904860698faa82370c8c41a40fb95463e7207cc40b09d902de2058f54812703fc6b4400594aa0012007c5330a6a35da002c00f1742001456e85210f8d003e0028add0f8e2e840028add01b6003c5818093028e2dac7a78b31034606840e58b7f1566)) (q (ReplayFast.packedGroup 6 0x187c30a86a90d4627ac4ad89c7152a0d3c2a949918c3e18540a7815d09910be65da8d0b03562c1c0d781b3173216743b182f9069a067c5c349418d4a0e3c4ab42f9926a2bd435386a50c3e1aa44cc89e906460c7417c8b4b1bee2dba49ac6a70d5214341c9c39313220e544a0439387220e4c49a4d138a16144c51e4d0b8b3a164c2338bb5976a142c28986a50d4e28f25dac6a7176a14345044bb58d4a284a592cbb50a422c92680c5890b321112590c51d164133f62258f851d6e1fd2182c357060a18a2670c27b2095335e64b8227194533460ed8d4299373a1c0574c959d260cda5d4c14717512db60a98ac0914708b47e843df89663df474f83de8ef70aa411982188e27417c1a687130ef60dd2237ce03005d0046228846e80170a6c191800a8013228c250800900222db2646c3f3089211ba643cbf3089632b2642c44f08923002573c22d045e31fa01cc3f7007121f60cf88648a831504573887c990717841f04c8180960f8c045841b88360ecc0174c7d82b603bc33b45ff849617fa63dcd0519ca0b841c88cd686070d5c1814c538b5e38ea3e9c7d31af92b7e0258ade91bf0fcc7cd452783ba07fa24dc0fd07f6149c1d8c4d511bd0eae283849b076206841d58444989b112c7c28eb707b5312607584051f6d077e2a481df174218a2622c0e50096057c33b42ab83b60aac02784090a922d3c13e841b1f2130be07a8f329837057427649ed8052008c13045e58bca36ba0f1c1e3043927a64f4850913d93046071808095df152476849ef809e08dc04049cd83de30424c9c79907762bba4c6c63b0c7e26324afc5210a3e33824a1c1b5034d24de49b89ef139a0e3c4af4937926e250c1ca8992926f0e4c1c8893694d316ac6a5464994d21922548c07f00f613b2324c2cb0c922a42609c5d71e392b1631c836f12a1221e2138ac482fb0bac0be83628f3b0cc432b8678885f122c20a83bb110e30443e6851d0f3a10ba608c3bb19fa221a607c23d04860c52606c569149d2f360e081c303a604d25e0c37112152e9613282f112012e8e1338f58974310241e6c3ab07991ea612787a8973f08fc11d8288972f011480983f51a252e5618e81cf1a3621aa46fc13f09c6237c0394b7f81ae3ec25bcc3671d621894175860895332a64497839112752db67d9842d1d351d4e07e81668c8714c432186288017089c678870501660024005875296d705647da4b5781fa215205cc44f01712d2606590610ea92d1e0df835d03792d1611c831096870ffc22c8ffc967b0e042834b319bea290a118c23120c907c67d0808503e12c6623f8f2e961b023c0574b058ab63462232c4191e12038c40884648f931a7c3e44b03863e210a29fc035006e169c29f4af784760cfa579c38d1c55040e081903a95df3b4c67a453f8c6a14fa3b2c13d063a1d92575c9d306de25a2570c0fd02c91cd606a82270e6a0642041cf5f05ee1cf43888114803300640414adf803236ea0f4c01903d12b7600c901c90d300644344acb80323c52563c019185d2b1600c8d4c8fc300643f04ac180323b1a1afc01906bd2afe00c8d608c1300643044ab380323c0a555c019208d2aa600c8c44954300648424a9d803241f2541c0191ad923a600c88e882e700640b943c780320f1a537c0191ffd29ae00c8db694cf00647804175803205d24e5c0191ced07de00c81f6930b00644c249818032272a499c0191c1d232600c8e4e892b006424a48c580322afa457c01915bd114e00c8452913f006453547e580321f9244dc0191af1106e00c841a912f00646b447f980321fe2449c0191a51223600c8d2c9103006468f402f803200ba040c019010121f65ed8267191121de00c862105d60ba4129860890eb00642058dac90d704f4092485f8c763b221b6c04906d9018e1fd8062908703f4421485d806a24ca3f6c6350fd921663548d8e8cab106432a44a78c76129a337c5a90cdd045609c8114908303dc7b347f587e21fd241bc2251fb920be0668aba90530e6c771482386ae37c240ec3571bc9200e1ab8ec486230d5c188431786ae0c5a189c357062519361ab864c8c1b0d5c73e460b8c1a183c308860b06151fb634d8e008cb3196486944f98d3613e23e1c6390fd91e3601b8f8c8edf0064207824114d51dae7c4852120c1045607a8114807310b480386fb013e000c00680388a8f0d5c2a3436d81b60db23adc42d041111be09c80f5096a11bc7a240638a3a018a300c60119ed132e33484ca8e030144026849120010c561ab83148d8f36fc03c4677803238422aac4b51f55127e02a85711e49127601887c288df1c1c3ca80b5001a0f621bdc22b052e3f7219bc3a307e20f0211ac23502ae0c0419f430f87ee00dc06d81470dd50bf601880cb0dc50ab600c8ff30486377210dc62d0c72200a104c0d31f6104ae19b8f63025507360728e8482ef006430d8627101e40540174073827e049a038cbe9189a0a64629406f80321daa036c0190aa9018e0a284b100f2237c3f3403f80320134586403d81a2112c05c403b863a3d9201cc037085a0fdc6b8401980720064156883710d600ec031806f00e20d1a01dc85905fa00fc01d803d061e0dac6d3867a80c707346fa889e807f006401e803f00c63a8444640638b66223201cc75b003321040e6889f00e201bc0318349055a01b400c807305fa) (ReplayFast.packedGroup 6 0x3fec2b4856719de34540f38a23131a0b4c1da8b8d083e06f402684b9097a04cc20d42d38f42133c53d406f9bea07f40cf84e909ce2e340ca81c105a60134539806e85a707f40cf84e909ce2e340ca81bc85a30b4416980808eff143444142d585aa0b5c04041fd9bea07f4354877f09220614442c701130a19fa3bfc77f0f5607f41c0877f03fa24f44a88885134a282c4fc8a45175a18dc300894e910b07f43bf893d12a215845d688850c6e14344fb89a30c0225324a8c5870ac124f6223877f0a2634ba3bfca2303fa0e0452384d114b629dc51e45878d1e20c2267c50b152d0cee2c385fc85db0cec04041fd939a0bb42da838707121b642818567032a067c2828569099e1dfc5028a1713ae25b448a8a1d13e6286c1258a690b6207f23bfc69d1a5a14344ed8919146e27dc51a8a090496171c49e44cf89d2175c3bf85fd0aea2b2c56f804d03790bb64e682ed12a21eaa176c66909ce1a9c24881710e0242ec0d2888707162c942b387f1099e0bb433f495186d6273c52289dd0c6e25444d249cf86d6143451d89db0c6e25444d149cd89a2288c4e783870712140c4be89250a0a28f431f8a030ad2122c4e68a4e939f291c511836b09a2296c71488090f3629dc51e8501139e280c5098799181929de1b58e29100e1eb431b848b0a16128c50983b50ad2293c42f8e17140526262418aca9257169c48e47d582c20d5232cc48b0cb11e863ea898912561e8454947d58916128c3d688070a161f5453b4ad595aa291a6bcc4191c5d35de67f85069ae3124485d4d6d809a04cc0dd84529ad738bc2834d69a05625d2176c13305d9181e1f98606989b0fcc6264a5f948607ac52f4959974e33fc21480c68b172a644ac858a9ac702243b5430387460fc41ee42ed86060bb26b0c5210391273e4e785069a9f0824551859c9a9b1cac39687171546392c0934d4b81fa3cca6a4c4191c3521de31288769a8b03340e4403981ae00e23b5c0db0ed52b760d98adc9a63050469848a38286228a58cc5d7163102e606880b896af05245ab4d4181da3b7217ec04305f934e61128e2c856302541584d3382723aca094c1390251320e2108c8283e708940f944a98bae12a2563cf0d158d2a860148aa0823300cc08c449d81a61272698c0d31db105ce2d081729a5f291c696ca0b0a3228ca694c4511959349e6538c27063a328a689c5990b22119a5e3cd13178d348e38b872b1fd12f1e2b08a128ea702243a94b1d845e2c72158c2b11a612ef606680d3177909961328269178d337632086bc990b321466e4d1f81a203745f94d1b81a6027a68cc0d501ae32c246fc44911bd343e29385a29a1703340698bbe9983395c60b4c518c82065435e4c2398be308c18f8c50997f078410c4cb58b860a3a625c13b028e30aa3d4c7a91cf60a32614c323063e32fa608c91b06e625ca605c22f1b3930261f88d9c980f259c4b68963022625e2237c1a11a01107e20f809882fb0d840be846e937f26fc510410d8c4a188c0864bdf84a21fe25ddca6f06252ed65698974976301ac03384ec973f101c81f42e585ca0c5230fc1530c3d2e7620c84230a0d03ee07d809c973301fc74c4b8d84821d6a148c5890b360a425c3c2730502168a5bdc5890b360a3a5b7c37312212da64038e0714812d2e4b1837312150a166148cb50646324213ac28504e92c962c6906e964305046ce49c99392301c60482f118152c760a38d9a960f0c744214b0181121772086c10d112d1a1606d80450276342434242b9896a03f415c4af588a23302578ce9d0bc6354a56dc13b2192071a54acdcd0e5a3fa24e4c9c905e60bd462544e589ca3e824f5c0d70196300a4f4c0851f11250606d8940938f2d845ae862885932f7c1648c0293333da404e808517fd1d6e0258c10815f30f45e9875b1955005600a80ae9323013c040495b8096037c0404941819a300a49ac239047e0c52310c40501d618823b2c5df20e11d8e21e8f6c8de308ec18b412981ea04a22eec5dd0169188600a8d0e8c3f041c09a4615863e0364421459d8e5a3fd2187cdcd061d164e07e87648b172a644ab4007828202443788711000e1e241de42f98b160be459285210a3e1d8c5d8458b85f22c9458e8763164115660a984ec89e71a3c7e7430d8e2e0c34276434f82a613ca17cc61f069e0be435386a50b3a164c28e864908c218540288199033e162c0e98b8d07fa25042ac458b8d4e16742c586a3205e141a30fc34f05f21a9c352859d0b2614743248bbb0c2b074c77784ec869f24d484f86a30d4a1b6c1a789910c3e1854407859d0b161d8c26285671596155c6fc86a70d46141a2acc36b0d4a18842cf858b0d461b6c348857506263e0c1478558928303b41b586210fca020416a82390622156249ac1991322187c30a880f033a075449a80810c3e18542078403098924d61b586210b3e162c4a08313126a3a2c2ac494186d6188411d8b9f062e156249ac36b0b3e162c1478621062615623b1c6a50d461a3c36d455388563eea1a7c59d0b26187c30a8467035e06cc26484ab069e2e74578819f16f61a9435186db0d2606645b48adb05e60dda1a7c59d1bb6164c2338763035e06cc0d5834f0d4a154c4a089ae8aa71a9435489e6869f12ac286893515e22c040cf8b7b069e154c0cc8ada8aa71f9c38c83770e4a0dbc0b4434f8d4e))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c72981a69b7f00141da85990a621624717891c9b7b024c58d80dd16212eae5d580049b73064c22289749773001401b86eb1dce2a8c58d8afb1faa2a925a8cb1702922e2a595c625062e166c2c4828b0a992ca6436884506de227255ec00517162b647a18afe951b2af43398005006e351c77387b7163e270c5464ae996a22ca41158b2a8e1b1c3457446319b7218c458f4ac98092010c5644baf8a6214dc796838314e12b8e00283f707f22eba55ecae31ed500260d2800517720fe4339800517722ecc57280091579270e00283b5138536ee35d8d6a9b73052c0a48b1296a32ca45a84ae9963e04fc5744b278456089c593408f84ea023a6dbc27b1db936d62da8ede9b5b16442c48dac8d8701ac03486c29b5b41dc2fe4d538bb2354a172ce7b05ca08622cac41d0b2934ce75a8e9308d10f961f28a0e8be3390c69945eb8bd617c266bce8305ca09825efcbdf19ad327e207834e8c13009400d802304aa1822619c3ff1f9930a664f8c291865271626989c49b3708dc65f4bab87e20fe45d5418182fa060401746798ca2396c33c486f848621ba005c0cf00151906334864119ba01bc34b4d979b120af4285833a9933366c4b44c2d81b6342252bca5712f60cc44d64c25857a26f428685131b1233fc19d4285984a0a14616831f1931318e6318cb09a5f341c4af4c63995a2fcc6558cfd18791f2e2c787ca8b2b2dd42ca4c6188a2399a612c285063a0c6c61243258aba088215eca431b5a25ca143cc6118c504ae09e812a84ef09dc14385a283c70c9412c82b7057a078a638c02f092a3992464c4c700a22322532c92f14ca254a095c31d025521be098833e897712ec4374c6d9a5e31c41fc8c6c9a5f0fec1fb8c6e978f031c130845c8fe7275450787f3133911c61fd84711b86365a484c4e909ce0202483cbc71a5d241648489070a1a24126d9c251092936be1138d469b5b0cc44d24da793c60cc44c74d9b93fe0cc44cd433b8676283a6cbc3fb09c5318628f851d18c11ad61cd86b49a1f053c75e45bd9da208f42de8d0e9b23057c27645bb8b7632ea137c1ef0b5609ba503c4231dc2175c63a8a070c460d7c2d1437f87363bd430d837e8f3b18cc3ce4d8f8f862532533c0c518f128560c28a66940f012c028835a8fd3123c2458a148f9325b450f8331133d14663e4894485970b2c28c8517140d1f26501839513351d7e29585cb0f910ca610783950b8e14ac16e865b0fd23e3c3af84b5065136264b889a3066228e2680c65b1a0135ee2d68910924f392471f8e35124d35c60c28aaa9a03197468042bd8bbe0af2498ca15126228b250bc9a3142e044c51c4d6d8722267210bc257042d34b61ab8d2c9a6336cc4f94d2d85da1a5a68ac1511d79340632889c4937f26fc52b4cf58d420b7c31f8e7299df19448564abf8c6e18e44b64a4990c2204425448578c361a5a0f4c1e9072e292442b8abe99c70e3463ac18515673c145594c7399aa12c461841f984b207e2606c66305c21faa4e5cd3117b511ae311861708d50ba612e82e903cd11ae31289cb1a75003e2c8800f08d52f7e114822f191d2eb668580cb17d92c06018822f04d22c025bdc005076a3402144cb7b060a0a22457c8af1441257e4af8bac96030374671495f92be2c025d6c95f18e915ae2b6856b01012da60ee8ff8967b101481f4b25810e02245df468b881227ba340c68b0d0218a2580c51d18e52a5e07b8fed20bd2a4e670827b004a4062545c6a708462f7c30e48a7914e28c42878a12950f03a45c38b0c94f70c744354a7781b603646574a7395060c4a50ec4ad07ea138a50dcdc71ccd273e1e883cf00fe3de21aac63905be0d524e6c2f30f01262609d81c6930705ac70f45dd819a17724a8c6370c6a18e44c1493d880a0ffc1d9492b8b5e24aa047c5a3011e3a0a10bc2170575247651f8a19077627e2481c5290d420b7c8208cf48af314442bc48ef922a24741dd891089b723bc50a84db145923be26b84d3143d22be48a837113ad0bb619e82ec8903120c2408080914f144c2888a06910b0944017480f8d4e36423d0c0cd16011d5e52289dd06de25ca30ec5b91af516562c685950bf915864d287f313b9133e4de89db13460a8451c441f85ea099c481441b828e1d5c824435b8bae11aa19dc99d066225aa0fec5b7067501be03781fd0cd2188c40742d38b32272c5d341fd834a06540fe86bb033e068c03785910b1213a433484e706b615d4169435b8c46189430e860f038235b445741fd80de188c334880f00de16646b881fc85a72e3456f85fc83fb139c0378f230b3216242748507131235aa037c06f0a0637d40fe837d05a62864169806f1bea19a424881fd103a14042b48a4505ab246c4b989f9073228fa0fec4e709d207f416982d506b6286216ac36b059e0b5441e856911ee21b447d88a711dd0d6e169806f0cd20e2c1ab87db05b60d6c4ee891b15aa0d42037c06f07020b4c50c82d311160b4c51984e709d207f416a806f05a60de4545836b09160d6c31b8a87123625cc4d28e3d0ace0b745b4435b85a629121acc04b00a2118a169c2d3070201ba169c06f05a605ec24886a911090b4e0378a8b033e01bc0b781fd09d2139c1698b8d03810b4e169806f06b61aa459e8ffb0a261582169c06f06b60d6427384e903fa0de41be816f0d520dac2688b3d034a) (q (ReplayFast.packedGroup 6 0x142cd86250a62162429b85f5023221a411d828f16f629c418b82650c4a14dc298859b0b120a3c538831702e908ee08c86170c46166c31285310a6e183c0c98d3b047629c47ae87c10a0d08ee08c8531000a189418b823b0a0a09960078bb48477046431283170b361624145886901f617d40bac54d05222c5c2908b84823303ec2fa85990c4642ec48e40fb81f604642c4860f0012185c311859b0c4a41dc7fb8313047a0a2c59c89c717222e945b9411981f600242cc86230c4a41dc7fb8c0f047a42ec0d2859b0b120a342c886170d9240ac8168904812717dc35e403981e2102c535401d881e3d5200bc54d15fd003e7ae80090c4a14c429b8a71062e3cda004c0930d1e002400781990b22166c31285310b12183c00e80170d7a062c0ce836710da00e418988ad1e7e17e45698ab510a220fc429882110660b841c78635021b0dc43e84093821a17d4049410d8b3600240cf862503160d9c0ce81990126003c298810d062617dc4568f3f00821b642a6410d8d22024e30b860f0d2e00e6004859b0b12067c0cc819d003a17e41478625001e01a429b85310402019c68e400f801e1a3c01c80090332005c3128313033a3cfc43485890c1e1af41654039801200e407780170b361624307815b001e102c349808105da1f9435e823b10d2024a007c00900721644307818b033206740078add1fe234ac235864881270a2c1654039802e189401c800903320c4c0ce8b7b000a3cb413f40418c4a0c4c79f8b7b000a0ed45aa8ad9165e2ac482a841f16c900e6348801d8c2e183c00480170b121af431186250316067400ccb7b19b9003e30b85990b3614dc472889713020e140074017833e0026004868f002e046429885370072189400e83111ca6183c2fc8b7b062600642c486bd001216640c78bb1174e141a00ec0190012007481d8119132e00e42fc80190096344c00b8ad31092213c0498847000a0ed42cc8589088a01041324093823217e42368bb28033046401c8009081e005c00c862506260c440ac8dc08033046430780390bf2005c2c486bd001200141da859901263c2422280190d12054c05381930219024e08c89970c1e00e42fc80170b121af400485330a6e14d416984e902b2141c70c817501250b4e3078009081e005c2c486bd09da0b4c283439990d21532187cd770b91099e5c88ae505ee2ce208cc0090d1e005c01c859b0b12099c08c843f051e189429885370c1e1af453883110732063c18743998c4a0c442c4859b051e2b4c2a0890084cb064c132430f86ce0b2e2a68b9084cf0024347826684ff14c45da426784fe005c2c4860f0d7a002434a8266852314c44b98a45147e1da448d4267800a166c31285310b1214dc0c7836703420a3c53883110a9a2cbc5aa8ab104ce23ba13fc0170012001431285310d2a0c4c7968bb4802f068c004868f0b22343401c8baf0c4a0c540028531002e14146b44017801201bc0d28017000a0ed42cc86232176141c43082ca8127024c132c00516462ecc59c8ae516162dcc116830f1ef50466004868f01f716442c485fc80731a54004c009031e00e2004c009209a002407d862506263cb45698039000a0ed42cc85310b1236e207dc1950073002482680090c1e185c34b85f70071024e564827f0dd900e6571859b0c4a024c00486310a62162429b8dbd02323d4c01c828f157229c418880fb16362c4c8278b0f20ce2c4440f8b0081f72c24595808704d603ea01cc1a10071046600480931b7a2b8c01c8631000a0ed42cd86250a62162429b846f03420a3c538831115d22ee441688a9109a2ab455382f120a9024e0d180398012183c30b8697007217d4049860f0c2e00242fb869681272b8c004862506263cb45698dbd15d2024c08c884d1519024e58f8ad115f6270c04941199b7a3d1c4ca8b088073002482680388127212c08c40398c1e185c00486970d7606945d785f70012189418a8631000a166c2c48dbd051a2ba41328ab901262c6c4e18038812700141da80931e8e2c245958f35085a3dec5ac87110dfa2e8a132cdbd000a0ed42cc8589088a2b8c2988a8d118e20b447a88ed11520e64426409395d22b8c33980051e8e2c24595800709422dc47bd8ead11450026004818f0d22002455e81a11e9e068c148859b0c4a0d9c0ab85890c1e1af42fc8e9701262d7457f8b4d164e0994229811d0a9909960238005006e0134028870d1756367457d8aa504ca1cd2229c67701ca114a57fc005006e2e2c57f8b5115622cbc5aa8b4107f2099c0238734957b00240c78691157a2cd431285890c1e1af430b8005076a1664222862319b92cd60d1800896572cdc2918b34957b0684004c691157a16246288531001217e455e81930b36162429b8195051e29c45c8816f16552af66dd88651b76002430b86bb048610341c085030a8a2af423f803f168d2af67f88abc9b7700242fc86911b75024e0498b1101aa2a926ddc009081a090c6dd8501090620c401f8f31157b164455e4dbb8c2e183c311862519bb34ec2834abd9a1a1922004cf4b0011247600283b50b3216246dd4009801200141da85990a6216240c984451239002600486911e412ae655c8aa48013415c339859b0c4a14c429b80091b7e0d9c55e81a71ca60c5c36c87568013415c339859b0c4a14c42c4853700120d9c66e8abd0eae) (ReplayFast.packedGroup 6 0x349c56d4211995a090c05d81b518ae2fcc0a38451032613945e94119995a0124121822302322f4c018821118ae02ec613813d057e32c468c83f31a8e1b8c15c871d1b8a30f47c280fd17e629ec0d98ca6857f090c1088c570176309c09e811917a600c42158cad087232ac1f883a3057230f407e82bf01962fcc0d98ca714f61c643c283bd05fa066437942fd80f601fc2ba84f4857f0fc402482231a8e1c747be8127196612ac54842b9848602ec613813d0656088c0d581ad17e6349c06582fd08a20afa108c11917a600c42158cad0092090c111814701a60844658843919560fc424e8c3d031e2c8460b421181a600c4656804907e60c6c290903c823310ac21f8443196232ac08c8c57042208f463f4119995a0e8c12180bb184e04f418d81191a3e06ac15c8c3c863711246564211995a00dc1fb80490486088c03d807700fe051c06d86e30e8227bc64781d90232111c6438f4d052a084208cc04907ee00dc11186e30f1e1e3403d807f1fc240f408c8a4a8423090c111832f0422309c18d81bb194d090e1218ca290a7063461e41f39892175c0f948518a2a3e82427c0bb184e03f407a853318791e4660b83ef081610141ff8cb319561bcc65681450746114425683d91ca21e42426c6690d2e2be43f7484b85e6329205dc1b1035e2fcc0cc8c17029e013465381a9187a03dc044819f194a0d340b287270e521c3c3838841194602ec2278c7d196102ee0448e670176015c14e905f191e0bbc7d242d385a628f2424c4b90615211e0668a1b1a8920fe20689ee9067034c0668bd307c62fca416c1411ac520860c78c3c903f06745e94737833e3292299c187182d116e7f4830d861a1caa210c0db019a32c456f8bf284ef057c34a8fce84eb064c5e941f396c203ac21e8405103e07cc2108f6d034a3a220f9c43d080a07cc1e842218342305a0f9cb6101d610f4202881f0a66094413a8c7f04ee329422d844704c614e42b1856d0442323c0f987370e7a371438888210ce2256c0268bf3184e020c60b8197031a315c61e80cd1ccd20865b080eb087a101440f813716c209d463f8277194a068460b82f720be064c61e481f88f616cc80d481d8b720012407c24311010b264f582c913d626623fbca370a1228aa3f2c7e517ee11245fc47e5889e2bd21bec5210a3e33120b9c37d02e605bc75847db85e639122decd0d182a13ac4af417386fa05cc1298ce70d5216f23aec75d1b691f462da86d5219d1db62d689510d5d1da60748db68e6b016c0e4470d869a2b82092c0fd0646049217dc40f0102090c17d46ed99a6148463246c397e20c7c5f245f18be21f9a35ec04d14d91aee50c81eb16611ae61cd87f68d230e2443246898cd211b218ac1a306291a062488887174d19fe4fa85030a2e27da33ec9f90a1a27da2bec57d18f61db233cc5cf0cf118ee436889d06e220922cfce9d1f5e0faa0bbc5a10b3e0d840f28177130231c40a990a28bff17fc4a4463584aa2212318c1bd037e0e7406346298c5a3bc2312c9db06e22462311c5af1af5187676789e68c2f0d5c4ae460f980e0dbc4c743e191360f84017457f891215fa11dc23b1009182650b89da8bff24ec497811312a517ae32e899a885f19a424a842e8bbf274c69889fe800b001430445bd800a17aa2d1c0050b7912ee00284ba8b3700145e34277800a09da2ccc0051a1d16460028d148b130014543455f800a2a2a29dc0050d010c1600283048a6f00145c34535800a203a299c0050c39023e002808e84eb001413a4531800a326a155c0050555077e00281de88f700145864103800a040a237c00510b109f6002827c88db00143ed446b800a2a82232c0051c41117600288b088b700148134453800a3fea217c0051039109e002845a883f00147bf4403800a11721f2c0050cf90c2e002830a87bf001478343d7800a3c621d5c0051d75042600281088733001433f4395800a359a1c2c0050b450d86002862886ab0f944ce431387460f72169c94d072a268a165c027005a109c3fc418186c20602163c1570612368a148c61310ad0a3e1b78354851b18f4481427f82762e52138c6a9140d099e04d8bac83e3032c0f8426589ce428211dc5b910ed085e2ef821682eb10cc59e413f84e22da208cc0370abd041608283aa81f7052436340c188f61192049c6a916f1010609f8b96803b18ec2174019845e0b1a00bc0d91639003e1fa83de801316bc2ff4005800a002436140058b12183c002800f0346024c00785f9000a068400c400f800a0664007800500121624307801d03461af42fa8f4b0ce9003e0028199001e00642fa80168033189430786230c2e00140c78018802f003c2cd8589000a068c14785370a6229c40048869031e16443128dad0bfa0c4406080b7002d003e0d080058b12183c08c8005001e067c049400f8476001408c86170c46189430785f916f6062c66e4005823205d4020819d0b12183c35e8f5d000a1894298853714e2003c2fa831715a62dec4ba404182ea166c2c4823b051e046431285310a6e29c418b80fb0bea1ae41cc80408477067408c4175833e046608c8175001200141da86170b221664311853320f617e483a8f4b16f6100c52181eb1502297c2628461156e29f41eb8a6082eb04640d285310a6e394c3128317001241ec2fb85f91e96099c29d411981f6))) (q (q (ReplayFast.packedGroup 6 0x4ec066820d000e02c40088c5702ae07c46138d871946046410885d101fa0e3404480cd0ea6059420b824d052a004462b800716be2d6c4218b03191e356c65f8e7b0e9a31fc67c83430cf61694136836b05e20a2c48042118022315c0f88c2702761e82106c7251f3907c6058801118ae2d8407f81f10292051c6598ca32016212470941f1816203fc5b08bcf06ae068c0d08bd3041a3a941808e130a820f5c69481f0841b02c40d08bd303462f3c07f814d0022315c5b08ca320421e843968451154632b409a8f590982130c18285408163004462b80cd182e2a5460b801118ae05043d0801118ae305c0668fe9182e004462b814102c2417c058820d071a0702106c0110112305c07b872b0e46059c20b811902ca09343968aa30ba2111c62b8b5f16b620b42288cb1195a30cc5e982091eb216c46aa8ecc8417004462b80cd1fd106b62558447041608346a386e107de0f541d083e7195905ae0af8f2909d904ae13182831eb22f4a08cc01118ae20bc08c8c27027637143958ebe823304640088c57105e37143958b61025606b46518235042232cc0a4816a842303fc30582ff20160d820d6cdc50e5600448108c5682d7147c6a241578022058405881c08257004462b882f1b8a1cac066812a82470fd407d411b863e02ea08cc01118ae20bc6e2872b0246004462b80cd105e0464647811b18fe1c140b5873b035a055c1778e55034215020abc157000e0cfa0d6c0071e2505ae6e2872b002204ac62b411b8022315c4178dc50e56033408d812b9fd2305a08dc01118ae20bc6e2872b019a046c1848123a042328a08dc11b184e0c7c651815715ed046e0088c57029a2bdc6518147038d0466647801118ae20bc6e2872b019a071c0088c57105e1c1438d80bb184e1d1441b8c7f0282051c60b8ca306122f3a05dc13b1cd5004605d8c27000e0044659815d02322fcc02580e115be2b040408cb1195a101c25a8cab1fd61e5c39081228233004465980bb184e001c08c84b5195a014420087e0823302c408c80111966046c20584070802318a08dc0070fc2046405d8c27187a0144656845102361c74091c7e71d21046e38387951f423e143fa8bd3196207cc65541198a6606ac5f981191962113c68f80111966057405d8c27000e04e407a8c8d195a01442008ac11f8a2f4c7d087050e36340c0934119835a329c0d58bf3002232cc0ae80bb184e001c077840b1322020464782b7053a046a008c0bb184e004461e8119196203bc25880fd00e61c7438387190e4a08440ce842b17a60ae40d98bf31f420664223879109090466258851d0935004605d8c2703562fcc08c805900be048c0aa815b182e328c5ef801115ce32b40ed8f1e823302ec61384b10232328c0ad8123830e06b465381ab17e602ec61384b109a2001c60b80f500c632c407787910102264435e8c8f056e0a7441d4119835a329c05d8c27063a04ac26a81871981001e00380bb02d5001e0038c3d0246315c12182bf182e00cc659814b0232088c28f8889063606d45f980cd039e1cbc39886ef1ee60fec6558cb1074e10e42b683ce8637048c6598c570a3e0c6c121832b1a4e269218dc2bf182e090c0918cb30296001c61e81ad036e06e462b8c2717e612c428f80cd05fb375c61742bf800e20820c4c2ef0be1048e0038c3d024609d20b5cc27000e30f4121832b035a061c0c48d27182e1f6c6524123800e30f403d807f057e309c0c5818f18ae305c1868ff4800f090c003812318ae02ec61381990635048e091842b0486051c17e816b17a50bf6003824305fa309c0d0831b80f601fc60b84f5152212ac037884b06ed0bf600382bf823212f45484007824610ac12182231966052c15f8c270176315c17e800717a50bf605d8c5702d705ac1044007885610fc22181a1196232ac3798c1701b632a400342bf848632cc0a581230856088c02282bf18ae0c6c551820917a60bf40cd871c85fb090c07e82fc8637090c07e871905fb21ac18f8237191d0afe07e814b04221c6442a421195461c940ce8bd31fc62fcc0d982b8833710fc2218cb1185a32aa091c119048601dc03f819b18ae051c0918bd3057e2d0c65885211e7610b410842bf98ae021c5f9876b1962121422385dc8247090c0cd8c5702460afc61341238336315c0b081190446048c0de8b431962148434282119f7632aa0cdc2430176213c613821117e606cc6538a7b0e32373439282b917a6066c0cb8ca51082305a15ccca70176309c04383bc8423090c0ce8bd30176309c0cc8c170e6e022409e884105e61c2c1bb8a971b8a214208cc2b918ae207c1088c3d010e00c41218cad0572315c05d8c2701fa0bf438e87190e4a04f408c831b01962fcc0d98ca7077b1c3439b431b8092088c6a383f507e232cc655856d21290bf605d8c27027a12d409342b980d201dc03d8223048632b408c82b917a601242b582fd07ea0fc4659909519550bf60698031028e367215cc2b9184e090c1088c3d02320afe0a381a50342329460b82f3132a03344198bf304c606ec3898ca6857332b412181a50342329460b82f305fa0dda108c211023232b403d819317a60afc62b82b907ea0fc46598cab214615c484a42bf857e2f4a17ec4ab09662a4465942bf81a6309c25a82bf03722fcc2288fa10e0a1c6c617818f182d0afe1218c270656) (ReplayFast.packedGroup 6 0x2fc400f8069035a00545f781ff115a098c29c80b1177e16145f1854917fe0e8c0e58227201a001c057c42d015d072e0288c0117fe0fc40268be503362fec0918ea6816306b400a8bef00d2007c0ff804f17e202b413d8007044e03640e5804d17ca04ec0288c0100a600cc0588c0917fd02c6010806b079100560268be502760144600804f17e2019c0348035044a00545ff81d703422f8c04180b104c61c44310836d1805075e0278bf1035a01345f28bbf04d6020c2c28be2802b013c5f88225006a01345f2813b00a2300402983f1002a2efc685826b0dd6020c5518be31eb2063c5f34015802a072e0d08be2802b013c5f88225006a01345f2813b00a23004033806500d201ac04180b104c61c4400a836d087e300a0d6c04f17e201345f2806700ca01a403581ad17c6072c68580d91282001c0eb8bef0106098c21f801483af006c21f8ce083970bbc0268be5035a2f8c08a87110f121bf46e680330276066c5fd80511802008402981cb17de075c3758e8117fe076429c8123066d07660278bf1044e001c00f80690402394c1318bbf0bf20b220ebc051180200841f88e8117fd072e177804d17ca06b45f181150e221cf4019813b00a230040278bf100ce01a4029822503b20d4c0fa836d1a8e2efc29c8c0307e2400c5ff41ad85de01345f2813b03362fec0288c01009e2fc4010806b06122fbc0d681a1177e09ac1a9885d0e760fc437d8bff1fa6028a0d6c1a11a15066e027804d0d86216a0abc4ab0966301434a8f96825717e40034123894209dc60240b185ee0452057c5f91805027e1848f0e804b3ae473340118e421c5c3dc872b0e6a01e2003c01118ae027c5f980af184e001c659802517a6034c0588cb10a3e12c40918b43087232ac1fc80fa8247001c65980af184e12c40088c570a3e00945e980d3024632b2058c00719660fec0088c570a4600945e980d3015e309c25880fa804b02c40038cb30022315c0578c27027604ac38b872b004a027c5f9815702561c743ca80df03e62d0c6558cad0fea111c5ba415782561c843dc871d000e32cc0088c57015e309c09d80450336147c02f8078825702bc613801118ae1f9c6a58853182d02c60578c27000e12c465940259962036c7e340078162004462b80070a4232c2003c01118ae02bc613809f17e6001c56f815902be305c65180f5004a329c01d87190e2e37343958f671fea06b46524025982e027c5f9801118ae06e461e8025168610ac21f8d4f17a5009604f8bf301ca02bc613801118ae001c5b08cad096a1f9c1bb871f0e320bbc17982f50e922a8c6528c7f02563c3c10381ff0a4e323c01281d7065e0a542a18427018d02c60578c27013e2fcc0038b61016232c456f815902be305c651815700763d94653831f191e0ad40e587e7096a32b20e5c0e5168611642db83e882af02bc6138c1701ea328c0088c570e321c5c6e6872b1ece32940ab80d3035b06945e94157815e309c008902318ad02c60088c57015e309c09d80db0162305c17e80af184e02c460b80f50022315c06d809f17e6055c0dc8ca704fe328c0af813b096a32b40e484010619055e0578c270022315c06d8c3d0aaa3eac65684ab080236446518b031676323a058c82102b2004462b80af184e04ec0588bd302423cec255842d16d632aa058c0af184e027c5f9801118ae001c06f895b1582101c6568cab096a3fac74f8d4a815f027c5f9801118ae001c0da81bb015e305c0a680b115be32c42908ca7187a068c6528bcf069a38144ee40b1813e2fcc0da8c3d0022315c65981490a3e02c40ab8cb107f606b45e98f3b01f610ac21684ad19563eec65641ad815e08820abc0b1013e2fcc0088c570a3e02bc60b814d0096001c072808107de0ffc6568119895a03ea058c01118ae02bc60b80d303422f4a057c01118ae02bc05881191966147c0e541198022315c0038153084102c605780111fd2315a057c01118ae0504087809f17e606d461e872d0e5e37346e48091015e32cc379851f09aa28746568fbb0856110c79d8bd2815f027c5f981b5187a004462b8dcd01222a8c003815315be32c429081eb148602c403784ed080e069405740b18022315c04f8bf3036a30f400381530282417c177810f194a069c420895b1e52328a04fc0b1187a06540088c57016230f408c81b7184e04ec04f80cd031e064c60b8bd301ea02143b58cb10816055c0af845a82af32940088c57019a27346514119816230f40c780b1187a329c0b8801118ae033460b820b0e561cb46e28aa3032a064c5e980850eaa3e8404e8f87052a111c2a08c8f120e372c118409f8022315c6598149016230f428f8d450e56371404f89e904e9027e0088c571966052428f8d450e5e37243968aa30e5637140588c3d019a2d7c5ad8cb103262f4c042809f013a2d247d085b1048e111c2e884510fbe32b41fc83ff00f212ac1f681711b961922058c1f1184e004462b813b019a083400881f1184e315c09d80cd038e04640f88c2701fa02240b2824d0ea60844177801118ae04ec0ab838d01620334021872b0e5a1cbc3988dc50e2e1ce43b380b51a9602ec2e88663091e0b8410c86630ba2328c14f8309035a00d463f42198022315c09d8295000e2d7c5ad8b03191e356c10c8e7b0e9e075c63f8ae70fd607d431783388423004462b81f1184e)) (q (ReplayFast.packedGroup 6 0x2ec7c086191f5e023c5228a2f0a1237a451d40bb811e08046fa89bf011e080405d8df5000a05dc4e989e313ba37ec40387bf0cae33b445741779bea00141b889210226245205dc39d071a023c1008df5000a02ec4aa8953127623fc311862d103502ee6fa8177017619d20bbc08f040206b205dc08f040237d400280bb0cf636ac40685df1bf61adc50f40bb8176023c100817716ce27620bbc20113a637d44f180b19bf602c4403412d8c46117a05dc08f040237d400280bb025a249c4df412d840200144008d050cf627944e9856313be34944eb40bb951e02ec4f289d313c6278448789db0c4610546fd852b0b96091c6b740bb8cf61dcc6d58d59101a15445298e3f14a1023e36a85e10d9e0e6c6798df50a061aec49885090c11001600289ad011e1b5474a40a7918210642f086a50d9e20c467982411c9a14dc524408f9bea02ec327866d011e1b543ae85e10d9e0e341cd836b014e263c2ff89a11352267c295848919ea0e1c4b140bb800a15144d640a79b961b54047c9ad000b1aac002892f1bea26ac4d286ab073a363404782011342031463c898f178218b40628c79014e02a640387bf1149029e3168d3719d62432047c6ab000a424c4974005933e37d47cf81770bea00140bb808f1f5e19b46fa82010bc21a9464180a709aa26aa053c3590b4e3b04404879f0a7e201c3d6838d0a72193431b82950152029c0968419084a076405d836083b3121c25183bb133502a614a80a90a72169c1c6864d0c6e2e74096c3591c62119c25b84bb018602ee10c82db0c1e357c4c740a986b2169c76088070f5a14e431b80a9173a38c42338f25018606cc0dc81bb18422e9c26481d9090e083422985b710c20acc2528e831ad606844e48e4481532e74737408f852a00140bb8df50b4e18dc2f086a509d602a47cf8ec11012201c405879f0f5a13bc29f808f1d3a17d40538525173a14e42238e3108ce3c940d981b9037631bc6368c2118760eec07e80bb01ba11cc3d1871b025a3d9472340bb8bee3152053cb9d0a4214e471884671e4a06e40dd8cdb188e30d41dc83bb008a02ec09d87190e3a2a8c1048bdd014e16dc0c1c5b907c5029e1c285f71b3629dc6578daf1941023e00285a71bea3e7c76088070f5a023c23c820a811f0a5400281770b4e37d47cf8ec1100e1eb4054818303b237d42758201011e029c85c41d98c6e141c6f4848709460eec4d98d9f1361029e35284191492114c2db82b303b238bc05380ad0342335c2a68286811f37d427582010bc21a9430d86191bd2141c20c8a490b6e076471781a1011e0a1c18b860e8307062c0ce8a490a0e28a46098619036642e20bbc8630c3233cc6e58df50bc205da002cdf50bc200146e5886319e618640bbcf9f1bd2141c5248479033a16f2054c4d5138a290a002c201131e00146fa82010bc21a944d289ab0c12216c4d384230b660e14054838d0d8a1f0c60383570ac626a42958653046a26842368ba709220b9c0c18176846b216c31b869b09120ea416d8361092e126431a890b06e20c9c69b40a99bd63e02002cdf50402178435289a5134e00141c68faf0a122682002c5b310b626ac3e18c07046a0d4448580a9000a37b41e383c514dd08d642d863705b61814054890b06e22a1469b42318f7a1ac2112c5cb0cc2083c7c78e0707a61d3c151422186e2357a108c419042108661ab8a6f06c108462e18384841b170c1c282551b65082e4cd89a11a42267a100c2011dea186c1cd8e9d0bc2427420c8479095216dc408816f1c5e0d8a100c8290a0d07fe4b789a1066228b20f9c94b0a1225320f8cb991f85076640884391a91075e18a8310839718fc83c41578eae055c0d6906302e2153444e81c70a2628420e3c5b90d4e00142af41ad9bea26fa0cdc42302e21fe20abc19b06de275c0cd836f02ae416c0d68df513c506b60cd836f0a022bac6fd84d5100e1efc3ce898e82af066c1b781ad02ae27520d6cb290359066e422812312e2066c0d6c54d0d4e16e400281710abd066e603819b1bea25f20cdc96b02af144c3ab4123824625ac2858756824725ec3ab89670246143453f412382461b5c60341238eae33cc284896e81631efc31688a4815f198c3f640a38a922e84182408381fe04d48058848802b00545fe819f01062efc00a8bfd03362fec0268be500ce01a45f682670276071c396833f1e263734177811517c5020e00a81a517f9005600a8bed033a00545f68199177e066c5fd804f17e201345f2806717c6020c5f780af15ee01345f2804f17e22f8c0418bef003e0084034806b159e0bbc08a87110dfa02c410083cb04c610ac05189eb01aa10cc00385ed04f902c65f1804d17ca013c5f880830a922fba057c04d17ca013c5f88bbf01062fbc00a8bed00a2300400f806917fe0fc41d180b105de0454091871104c609a43c48201000e14e405783be816301345f2804f17e2020c5f780b11159048e0288c0117fe0fc40268be502722efc0cd81150e161c4438a878f0dfa1e243dc82c90246301425984a11a6613841898431066d048e0288c0107460fc40268be5027203d40cd8bfb00ce048c755842b1f26111c0ab83d88247066c0918bfa810709ac04140b197fe01345f2813901ea00545f6819b17f60144600806b0a7202c42508c050d2a0a4a058cc95022d00560288c01009e) (ReplayFast.packedGroup 6 0x1dba108c0150ced083e00a84dc841b0054565420b802a221a0fcc0150fc1058e00a816283ef00541af41f3802a2aaa0f2c0151551078e00a8a9c83b3005454141ad802a29aa036c01500d9020600a81f680d300544c24067802a19c2028c0151265013e00a8494809b0054462404b802a227a017c0150ff1008600a802e803f0054040401b8a3e153a00ac01511160084281877e802b227400d8021002a2114562885a802b00542b3801b1116211444a886d004218e400f88791b42144c43d401f90b606b4010804b00d229d4300838d1072324c0fc81e2802b06b401086bf0db6012c00a806900ce006c1a48051009e013444c88450ca218b442d8ac5066231046158c971986022419180fd0ee205943ce83350e4d006e0ec801b003e00841c681f31531007e00f85c50036076401081e5113a21b442d80090cba20946b288130dca17b41c1820e803f006c0ec8021113a21b442d82a11132083444a801f1aea0e0c40986e50416083e76587c1111e191443c420b8042216c43682a11132083400f88950d7e07942fd82cf10b6013c1cf8dfd1071006e42d81d900421afc00d824f073e2a642cb88391afa082c40b820d1ab2154444a420d80a2013c705420b80ce013c02680690db60d1c614401b8036216c0ec8021003f18ec412886d0eee225200dc01b003e07641308021041e216c43682a1113107660d6802105c635746ab8259113a209441c887f0b5e3b044008ce51afa216a0cac19510c906b60b88021044a220a035c5010909008601085f503c9019664e831f1979008645080210baa3432010c06503ca01ac01084850a023f3477980670cea13d463b81ad03b2142c45941d980ca079403584850856012c00a81d90a1633ec5f041ad80a2230c47188d1116e134c4da40219de607940338051009601a40358cf31c3a11e40108507176216d48678577159a06b2010c1e508f201440258e1d0b66008428341f980ca01a40fc81f305b107960f280510096118c642820d1bea22f445c850d0a22082a106c0510096321423188bb00ce0144026806b116613d426a84c7186e337c25a88b48043433c00f80211a22191c1c485051b1507ce027804b0bb20b020f2c04b00a2118c43d81f303ca014402682110442143c106852b1dee131c46888d90a0205c441488bf13ea3c1443886370b5a33dc1ce8801151220ea110c8dd1de623c429588f70a0205c44148a1911563c1443986370b5a33dc1ce8801151220f2108c50b111507ce0f982110a2a0882112c50d1115088610881f30442142c47d422183e6089428988d28423084450c81f30a26233a108c1f30422088428988e6844b019c27986bc8443019c03582210d7a1c0427a42218a26143c46d421183e63e7c47d88dd0e02146c469420b916a1c0445b41e583ca082a107c6670ec9083677988d51e1a238a105c6d5114107ce025805108c621ea0f2c04b00a2118c43d86d90a2619d20ecc4d509a6235a0ebc18b145106b633286d31c4d05de24886a70cd2190a096c0b1073a299a089c08f014e178436486191bd2141a05dc3890eb9029e05d86d5014d02ee2548da1016202ec0898861078e3c92089c0ad016102ee05880ad095221841d383fd0b3e0e3435285e10162044c20c839508ca37d400280bb1dfa26fc2ff8c070f860b746d489e082271a942f080b10422091420c839508ca37d40028a570d36299428080ad180e18243e48abf01760b741988da709163bf4528838f044902ee254886114920e9c2b18fc0816302c436a80ba821b32e42908c58816302c4053cdcb014d02ee05888c1018612a435284530b6e36346fa85e10caa08042cd802d03ca02ec0868de11e5620c42cf8d990565043674183110346335a05dc201017602c423c88c11bea0d041c5854d021a3e040d9867509d60a1a086c0b11b1a230406186a50bc2195425485b70b3600b422982b113da001433580a707d61b1403e8135050902ee05888c1018612a435284530b6e36346fa85e10caa00146798faf213a3bf436a838d0562166c74181e501760e2c2a68341137e17fc60387c31b4e27841078c90817712a41ab84bb0566075a058c1ad000a02c4170812d0c5a044c05d8f81071a043448a40bb82ee0014058812d022618b405d82e10d56188c10086190cda07641c788af1abd05de00280b1025a18b405d82e10c4637d434d8de721260e7474a820d0cd617ec82e86ad100e1fdc71287e9142d04b605d80b11bea00144908371124e2004682867b12a6379c8498619145a37a42848a38817737d4521800501620b84311869b0c5a02ec6f390930c3219ac48d8a41144e37a41b8812d0cbe28ca05dc00505c2253c48d838f044102c63558201121e37d44f189d30c4602ec00289dd1bf620243a880b113b23ebc849838d1276091c0bb81f313c2172c70441f39bea38da0bbc9d30922276c4eb875f10be27842b189de816302c44e940bb9bea023c10080bb1f5e3e0432781ad0c4605dc4f189dd13b2135c3144177835a02ec7c086191f5e37d40028177124228b45218371049614244938a391002108c27f8d050f9d05de00282e1035a188c05d82c30c5a08340bb820b03e6253a106c0c5215e08dc578420b800a0b840d6862301763e0430c8faf011e08040ec817703e70e3c6af41d98c46375447f81f30496108c3ea84fe835b)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac78884ab008e2e0401e8312808f2c5402380d901b62d4c0338b82808f3c4426084c3162a015c54f852f0a522f3c1778357060a0f5c596830116c608b439981ce80530334630400380022df41f8852b06261e4c58a8057036a3fbc561400180522d4c0008b8301ba015c0018047035206d40db8b1515862ddc143829b20c202e2023c0011706000c5c483fb00522d4c06e851d008e06c40d78b7715860a6c22780b9016b1c243d38474808f2bf40238b8100022e0c0018b890a3a0fec0148b5301ba015c58a80bf03762b0c416844f01122b5c05a8f110e0a12ac6e48078817f0e9c1fe8b8307f62d4c06e805716ee05f40e7872f1b9201e42558d9521aa167c49b404780022e0c0018b890a3a0fec02b852d202212b401ec78f0f6201e2001c02916a600045c180dd153e054c0e88b15007a2bf40018ad701fe3c445e78345201612e4041830517022d8c596804907e614845d4403d80022e0c0148b530a5a041c0db861f036a0d145bb84ab15862e0414d8fdf1d6e00f2001c03303a22c54203815300522d4c0008b8301ba015c02380030112021c5618aaf12b6088c6ce83f3093e2e02023c0f703a22c54019840702a600045c180570a5e14b40ef8ac302961cac36e8049008e2e0459f8d17093e02fc4c841df800220b45c141d180022e0c0148b530a5e14b429581a9036206bc57e8b771586313414d804301122e0405c83450e0603cc07f86df00662b5a000c001171206060a980a389e62e3a000c181162a00a45a98a9f03a2000459f81e11702028c113822f04562d8c59681db0c1a2c140ef40a3953e14ac01980351122084c56b8b2d0ab600b40518f8a844f012406c80570a5a14ac6a386e30e621e3c1ee84ab1e223fa456b4213806a00c45968763155d07861d3845708760782000c227000107460148b5303022c5406c8057153e017c1fa8b81074e115c21d851f03c22cfc0e8821283c33c7c2ae81e1075a0e12109c52f0a56084c14b829916ee06ec561400181b2015c297852b00022b0c0dd8b770a3e0a5c10981d18e8e073a000c0470a5e14ac14c82130e821d143718705000202ca0c0c40511d203bc0d48afd0446053c0148b530a5e14ac0d881af16ee2b0c067829b15761c143a282130d162cfa014c029021317ec5c74067829a01b2014c2ad00ce00a42558b1517062e2429183fb01b62e2458a80570d8d00a61568b151706019c5c4852301b6015c297852d1e222b5c01980291586010c0c080f3020e2bf40448108830300a456180431e222b5c01982ad162a2e0c0338b890a460fec06d823316c6015c0e88057153e1bbc1168229165a0aac59f40299e222b5c1568b151706019c5c4852307f6036c1198b6303762ddc014813500fa09bc5c083a71b2a167c0c080c5126d00a601980290ef62cfc02382291641042636e87c680cf2e0c54f8153080e09045c68067158603a455782bf026a042427842bf8a5a12ac25e8b8113d23adc7ef42ad81da053c2048241003d08ce0a88233048509be5c48b830a46036c08c4233970603b407180e9162a2b0c557808500ae1daa112c3f903b907d6297852905ea07d20eec52d0a5212841e0414b81b6358209ec0db01b22e0c5a98233046904de20382211f162bbc11e802d03ba089465a8f6c80bb089c1108b5280af015c58a813b15da050456b814716c605245c48137153e020a02bc05703522bb409c818715ad015e02b805d0a5a2bf41378b630296050c09e8b8915ae2bb478881af095612f45618b81004b1144012426f83322b5c0a28b89026e09bc0ea82ac84df066456b814511962e22124c087030b065c5574133830e2bf2088c18500d102be6718d64813b1264010409b813a14e4088809b0266288c282848b12fa26bc5188a5b05ba02ba0f4cd81106104ce354845304ba097c0b784790bae013c254829f1e4a0bac09987e310c1026e04e8505013625f452d89e712ae169c2c58ec2813714e404e8a230222141423c84190bca3c9443080ad12fa026c8318539131a296c49289e70b4e1abc12588090e9609ba0e1c16f03d1044627b8906813b288c501848b038618f4294869f082a0eec2d4866f103224a441a87c50f9a0fec28e87bb0f5e13ec25382bf010e044447c809d0f6e1ca403c84af2072059204ec0d700621e9437e8475013a113422486e9074a092437042bf89160eec25381450945070e4c381c312fe122c49441c392fe261c4c58539131a0eec20a851d0919031e0e181bf01c2031a141c2830f56288a141c38107361bfa052c41908dd0206141807d0419009e0138023014a020215cc1a1062d024e04986910ce90ade1be8c5d0a3a316a05dc5031479024e05d83890b820adc281816f04a6024c48342b78d2202ec15b8503099d0ade34880bb056b14344de42b38cfe280a158c171054501361ab82e3009a192a10cc51f1975005600a8218838f00540e3419b802a066a156c01505f505ce00a817285470054340429f802a0f8214ec015085d08ee00a823a852700541654181802a0602142c01514e500e600a803885070054696427f802a31f213ec015121109d600a8c7084db005450a426b802a35c2133c0150ad5098600a82ec84ab00542404247802a0b42122c015177505f600a817c812700540494243802a1dd211bc015055908d600a8874844b00547e24221802a) (ReplayFast.packedGroup 6 0x14bc29686df0e5a00f458a800115da2e0c06d8988807b000c5be800f1712101c5c1800115da011402b852f0a5a05740c58afd01fa0674557803101ae021c36f86dd0dee00f456180e1003e088c37583f31f62154c5c0403d80022bb407e803c806f14b42958606801f003c58a8b83006e2b5c0008aed008603f409940439706003c58a803715ae0164021818704922bf202cc00109622bb2021c00115da0114297852d00e61c6436f8031030900f6068800316fa0004576804500ae14bc29686df007a1c64223844b024e2e042558d94807b14bc2968760806f00040318aec801f2e0c1fd800115da148c0078ad70962000457687e70e42015c3dc8078801f2e0c29180db07f6000c5be800115da015c0e4872b0f1e003c5c08fbb085611dc2238d9509563eac6a6805d15f9003e296852b09660f72001c52d0a52000c01e8b8907f208941df8ad700b600f45c48003044a2b5c0008aed0a56063c57e80fd006e003c5c040379efa3a7c048400f801e000c01e8b89044a2b5c296852907f20efc2158199162a0004576818f15fa03f401b804500ae14bc5a183ff18662b0c2428aaf177a022407886df0dba2d4c38186eb0dee06441628754801f000c01e8b89044a2b5c296852907f20efc2158199162a0004576818f15fa03f42958447001e2e045a18ac309623dc201ec0030a5a14a402c8b830816018458a815d01de00f41df842b09ea13b4432818b061d00f602c8b830816018458a815d01de007c111803d15ae0fc40218b810e8609fc774873900cf2d8c0fa8b2c80c301645c1840b00c22d8c0af84f50d262e3a030c067155e01842158059170610d4069803d15ae000457680f500ae2a7c3c0898305de0bd41318b2d0bd2168a030c0d300b22e0c0008aed007a2b5c07a803700c20fc45c08b4315860edc2ce406780b22e0c205803700ae064c21f8fcd15fa111c033806107e22e045a187a11585019e2eb8a9f01b203345a98ac30be611542c4406180022bb40228057181604245a9405980b21a3c5c74059800614b429483f7077e10b4557805903262bf202cc0030a5a14a41fb83bf085a2abc0ce8b1509d6000457680db095614847d5404789da19a427a403d82b200dc207803d00b22e0c0368b5300c22d8c0338b1501de011a033c22f00022bb406c8f9480c301645c18695016d0166294852d000600f402c83be80b72e0c02cc42d0025011e10684f4807b0fdc5c1802d8bea2e3a001c78b0f061e143a48dc50e5a000c58a803d07de017c02d83f907ee0fc45c48b831702011c5a98fe915ae016407280eb15862abc3aa8fa1052a0a642238b3f201200b4192405980022bb4297852b02b2083c4f78b63042a2cfa023c03d07ee17e45c1403d80062c543c1871700022bb401e8b8900b22b5c0ac804701b2036c09e806716a62e0c59f8afd0072046c5b1404780b22b5c01b877d007a2e240008aed008a015c0308223008e2d4c117822b16c62cb434a83091aa1011e0008aed008a015c3be803700c2088c01e8b8900b22b5c0ac82351706011c561840f0eb5011e01e8b8900b22b5c0ac87870df61e0c3c78037010a2e0402380e914aa2aba042c52d0a5602e202cc0370efa000c58a803d17121e0c38b878f00022bb402280570a5e14b429580f50dba1f9c255805900c2028404f8ac316a6021455780e901462d8c01c81ad170610045c080b988960f6a051c00115da08b4114803b165a2cfc6688b7680b3000c58a877d0e2a1e2c39f800115da016406c80d301b62d4c5578b83007204545b182ef03ea10fc5498b2c8143000457687e709563d9438a804500ae018404f8b5301422ddc0dc8afd0ba60bbc196816b16c50286071800115da3d9407a8a7b06462d8c4468b3e813f08bc7de8b62807b000c58a877d0e2a0004576803d15ae03d42509016812312cc181406781a601760c68aae807b1e0c0018b15007a063c57e403d8e2e00045ab8aec8027068455740038f0600dc009803d171212840018ad6807b1e2c3a480430f0e1bec3be8783006e0004576804500ae14bc296803d1706019c06480ed01c2039c0308b5315862abc02e822f045602840428b3f16c62cb413186dd013e03d456b4067807a2e0c0ae878b0e92010c3c1878f006e000457680471fd62e02023c77d00022bb4022805708022b04111806101a203745618b8d16a500f60ae878b0e921e0c3c7800115da14ac077840b183612ac1818b8104fe27bc01e404380022bb429583f907ee0fc45c48b8317020574077883f04fe00f67748b3f16c634e459640138efa1c540008aed002639fc56b40138f0600dc001c00115da0114297852d032e061c5578afd010e03f436e400180022b5c0cc80028003000c0d48afd029e00045be80370a5e14b407b81af1586010c04486dd0dbe1e0c38182251712004c60d80f908022e0c7c28b80802700045be852d006e000c0d48afd01ee06bc56180430a5e022436e8783044a2e2400987970a5612ac25e83031701000e01e8003162a2a7c290851f17062e245c7840b02a60d3c1f28134807b000c58a81310a3e028c5c44003807a2bf40338ad71e22011c25580031701019e01e8afd036a2b0c0008b7d03022e241fc8b1500ae07743c2872d1a8900f60008b7d03022e241fc8b15007a2b5c25081dd1d26024201ec00116fa06045c483f900ae)) (q (ReplayFast.packedGroup 6 0x3ef459d8064801f00346398cd518ca0034618813b0022352c0c78c42801b00347888047183a003c632803519aa0524016802b002601245fe8d450df234fa024c00f18ca00ac0168c1d008e1f5c0da8c42808f003c020c04718c900d6016802b001a003c6328f110c3e30743ee8c42805b003c632851f19aa1484669840b001a1562015c00d001e3194029800d005633540a9840f09d900ae0078c6502921344006801303d619d478890a51bb2333c1fa84ad143a1ec43db878f0f4a0f641d08e5d006a334a006c00f18ca2e4c0168cd50a3e003466784c3098200ac02081eb214a2f3c52180ff06ae0c2c34b4041801e31940168cd50a3e2862015c00f18ca00b466a851f0956004c015842b008210e466940418292036c26f81eb08e100ae015800d801e31940168cd50292147c255801307ea01e43d887b30f1e2a8c3fa83d9199a0e84006804119a610141e48c65085610f468d8bda808312ac009802d19aa0fd40078c650292147c03c87b70f4a00d606d8474805b12f466784b9097e054c0078c65006a00b4020852119a6102c27a804700920fc466684390ad20f42024c04902a6003c632869500da32f46058006808f034c0258bda8083010466981530026003c6328047143207ac621884717fa03941068a42808f004c0078c65036a2ff40c7819313963072020c4ab097a011c6674035972600cc01a80411839011e1f98013001e31940a584770e5610ac3c78fe11f5a33341d09052805b054c0078c651726051c0a08cbd01063072009c013183a111c0078c65008e016402d8c43034e03dc0168cd301b611242278d3f199e2ff46ca80df214a2a445b6402d983a00b46248fcd1a7e102c852405b808e111c0db81710dce192202cc047001e3194029c5210a3e334c66a840b0ab1011e0098447001e319402385210a3e334c66a840b1f9a01744a18bfc808f04c40098a1903d6290c02384bd00ba333c5fe844919a6039410640478cd2111c85280471e4a15942ab4047999e131422484931cba334a016cb9301b2034c0668ca517b62ff402b8f4d086e110420f402581b60fec07d40138026053407f800f18ca2e4c5e78357004a335478886750cd21a5c18584c1199e112402d8cd301920842012c013088e2e4c68b8ccf0892334c0d08bcf029a102c07c804700da12e414483050a82246a009c14d001e31945c985210a3e142c6698cd5031e0684205804701f22f3c03684b905460c1414485411231003e0cc800f00a600940098cd5183a05142558cd307f6147403c87b31b9a2a8c3db80f720be3744177819d214a3e7c5ed884d0cd2035c5bf802d1eae10ac2a08dd30ade273a029c00f19aa03bc0d48c43035e066460e8061028a03dc50c81170e1e01640d7805f17f900960d48c43001e33540d78bfd0332009466980ef00c2307407b8cd5028a045c387819d17b6017c0294061a14a05d42028439090a3eec1ad405f81121c143938fa10a16059a029cc1d01ee022402987050e4e3e840b38515144d014e66a8c1d028a1c3c6e48117214a135421c8a1d00573eec66740258a3a0fec068844f016a399a007c00f081623a40d48c43035e06c4665802b17fa022411080070536033c05987050e1e09fc11e8cbd1ef63222007c1a91886003c25e8ccf0956334c1f981af17fa03447c28cfd004a1c0c66683a1154606745ed8fd920a5003e0a781350352310c0ce8bdb01fe30740a78b93035e014c5fe80cb00ba399c382800f197a07c434686830b31017622384511a2e333a007c0330656050c00786ef07de13b2007ccbd045208bc116803d193a3294644800f199901660ce8bda807b32f4116803d191101066448305179d00c613f8cbd088e116466784b501fa049c38e87950fea333438f875900ae06cc66585f9063a2f6c018800701aa08bc2c982cd00820bbc2a0813719a9015e0ce805707c6022c02c81cd199e001c63280d904c6016c66a8c45083632f202dc51f07ea046202cc18307c6093c5c9842701be2dd202bc3e31726015a025cb9301b603640668cd3194a2ff402583e300af09cc1408427059e3d32025c0db087e334a00cc10f197a051c5c982ef0d320064665803b0e2e1cac4c48d3d0192036c06c80cd17b6334c6528bfd04f6023415782a50a61006614a81470032327418f822919e21cbc4c480cd03722ff200cc2951e1e0a9c13180188087076c7878e7b1a86098c14a80198032001a01eccbd172608a41178c9d194a3f241554037836606ac6658c4306460494835837a805b334c5ed815b01da1e2440782430442333c6668cd5085a11a4015c1991839004e0c58c42801f151c1da8239172603b41108cd500263074852800f197a056c4078ccf160a0eac61884b303120cfa009c22119aa03b411c815501fe0404774806d1862310c7768ccf19a60aa42598cfd17f9003e110832b004600ac1da8239048a4294787827b001e17e4669400f97b6076c10185391e1e098c1e140038472012a000c02d000200cc018801315ad00065c1803d162a036c0078b8900062df40008aed00ae14b4290803715ae03d40e4872b0e5a1e3c38b873911be3ccc5c084ab008500de0c7803680870e9c6ca8fbb088e10ac23b805f1d023ef4033403795fa010c0438aaf00022bb45c1800316fa110c0d08fbb15ae2e0425a80368087000457680fd008a) (ReplayFast.packedGroup 6 0x2832024c0130d42012c01680390da6141433280930a5201247ed8053049616ac0f7907f0ffe0e3436586e880a7142c4894049805a37bc01c4013809600b401c80930092004c2858def1225004e0168505002620ac4e94013809e012c016882b13be004c4eb404b8d7600e601c80bb00a6140c025834b005a0bbc483887d032a01745a34053807216fc01c8511219900e602d804b05be00b42b3850500c218f4031824b00be16ac7ed803913e619644fe40398072014c50240638126143448d4061805a15a42868a3e80bf18f4294804b049600b4432836b0a0a065443e805b06960bbc5a3805d0fd20acc3da8039133d017636c85b510de190202dc02d05de15a4023404b805a012c024802d0a1a20ac4ee4049805a20ac02440598a0628d202bc56713f9014e2d5852904961a742e684130dd229a2028c5671481013e2b4802c809720ac4f3402d805a024c5218503147214342858a590162283a024c50313b5004600880b0805b00b436a8c770092013c02586b913b1013e04786d50d722752025c6730a1e19d2024c6730696012449886730cea14243398503142d012654d802d809207b42818673005a1582024c1ed0a0618cc33982ef07020a0c33a8da509aa1434339894d05a6362433c40478136293a022c3551409010e33482a280830de40c3803d85c6297201dc38305b100e629483bb082a16a4125848b0d42219c14687c50d821ba2009c1ef002500de2ca84fe806b255c497865d1aca17344a3894f0a2214344a58b671299002e2f385ef0709001e1718021000e1f2c0b78366800f00d4003800b05c63be401086a900720d9c758858f0b42097c2b4813f062200dc29d4039831e00d2005c66906ae0b8c0b78050800f00d4171800b000e0b1c30b4037805e0412003c007006a063c702403585c60c5c0b7836704b21da40d340218c9617d401082e30b1e165c1298035081a1aa40b79083000e398410781a7087e11ea01ac19914b900860108033867a047c4114031948e282c28d8a26804315d4010402b8af228942868a3080430954432826b0a0d002e11f8b44800f0b8c188864b100a001c01887cb04723932003c16f0c96097412f85a11046047c1718397100a200c18883570d52001c7fc8d410a9206f4010813507ae002a003c8030c96097c12e802102de39042d08823023e0b8c1ab86a9000e06c409a8f0b053a0f5c028804f097e0ecc33a895f0872141a003c8230332001c0b782e3100a0c44015882305de0d2c01980028063208c0b782e306220e5c018800700560bbc1a58003036606ec019c035034200ca01ac0d504d2242c1ba8c230ef2312c7ce403397b22f2c5e18bc50c2a2f42018c0f11db900b628684ce805740c473d401b8036319c634402787220b8432e857c804b0e2c2a6800280470e3483f401d925642ac35940198d42303200bc383004d004e2d4801c80230dfc100400f8d3a0ca2006c02308d5002e02783b28007002c0208003001a31cc00580c900060034618800f183a04e472c90a5031606746218bdb01ae032c6698bfd080a004a005c00319aa002c008851d19a50046008800b000633540068c31001e3074639851f18ca03bc0308e588023000c66a800b0a3a334c072851f18ca00346398c31001e307407a81390066011403987190e3a373400b8d470022429408b4011880a004200bc00319aa0034618800f183a03d409c84d9022d0046111803d02b6007a005c00319aa002c66783f5001e30740088017001a30c407a83b08017000c66a800f183a004400b90a5001a30c47dd842b0872110c6698bdb07f600640128c4300161bec7f181ab17f9002e0018cd5001a30c40078c1d027200cc38d8dc9201e04a400584e2804b03d47d888eb00e500660078003002e429466a8fbb0872334c0128c64802f0034618800f1cb23072008c003001a31ca005c67304460ccc6f98cbc8007103c0058cd3001a30c40078c1d01ea04e4008815d183613d425581270e3a1a541bb82ef001a30c40078c1d0272011465e86990006001c06e822f1a1204dc66640118022310c0058cd318ca036c13b8016802331940078c1d0016334c06d800d186203d409c80110956348c093401198ca002c66980db001a30c46c88843001a30c4632800f183a334c06d8cbd160e332c18f8c9d132a0bbc021869880170034618800f183a04e420580111886002c0e281a71f9a10fc22380570f422ff2005c40b0022310c0068c31001e307407a813918ca05740ce8bdb09ea081425581270e321c7455187070016332c0d98bfd01963f8c7dc8e66801719cc20580ef02ba007c0068c31001e307409c80190072224c1308af7000e3274644800b006e2ff200cc223001a30c40078c1d027232f401d831d1f4d00460c5801109560034618800f183a03d409c81270e2e1cac63281931fea2f6a00bccbd001a30c40078c1d01ea1e044c4869900321cac38b8f65063e39ec64e401183262f6c0c5802b199e319420584eb1b2219cc65e8011002e04aa015cc65001a30c40078c1d01ea12d479987170e563fd2009c43900621212007c19918ca0034618800f0a42147c6698cd50816063c05b815909da310c25586871a9606845fe871917b60394551820908562194187400f98ca003c0068c31031e310c0d08bdb01a604842aa8f770956333c008c00d1862))) (q (q (ReplayFast.packedGroup 6 0xee2ff84db018100de064807700c2000413182d70f5200dc01d851f17922fa4038893e807730647478bd6806f30fc28f8c38803f0054005809d02e213fc2ea8df50cea007c364820b000217d415b401f82e213fc20e800b073a02bc00a8df50cea0274362895f006e121403f803b00023a32005c171015e37d435283411cc23cac1ab8ac703b2007c183800b1c26164401f810b0d8a24d401b400b9bea17540b880af1cc20054005401f82e237d41a081d9158e02bc00f8096815f071c05840978baa05c400a8df51cc2002e05786190d9206f43528631012e025400540af945205e4318401f9e22007a00ac1710176067c6fa80150c4e06640578a5d001902be30c81990c4e37d452e85d50d9202746fa80ca802b02bc0b882931bea02742ea86a509fe10a40cc80bf0d92005400680cb8cea0d0400085f50b7502fe30d86c514ba02fa057c1711bea19d404e85d51b261b44559861b0332067c52e8341001a000426d8cba813b1754066845d01961b5c2758d930cda37fc68386750736423404e80af05623aa42e48ba712b200340008b9f019e2fd465b810d19723e8c0ce8bd4819f17240cf81bd097a1f9402240cd81961b5c27584910b4205c427f40cb8baa30546fa84ea818f074c0ea820c81832fac627829918a902fe0068002811b02fc010847f0bea11e423e8341011a09dc11b81d700b5023623c80bf047605bc0de80c3072e0d042b48efb0ace37dc174808c817f17d4089827f168e11e4057c17100b500861bc8020811b066c02d408b88f235e2020c041000d01b651e89db158a268a000c7c90116023403681711052301c0068e29100234146d3800103fe424c73a8af314c901b6045821b1b12023405f806d0d6220046828c07015e369c0ff866d2126299457990b8817f00446cb40af8f92022c60380011b4d0236046808b137a25e44d58ac50052278a046c7c9011a3e7c4de85130675023604689bd0f9207ac2118ee50a2207fa046c9bd0f9236242868f9e80db022c046836f1b4d00d601486b512ae05bc01a81e3015e252a01ac06d00521ad44968639017e0e3401a88130dca383467b88ff02e6251205fc0290d6a253c4ab806d191623fc599880119ca00d405f894b03ca143416940bf80521ad44ab851718ea2532050d0290c96001c0ea80a08177067c0f940af8a22253a054c00d015100be27e802e812705ec049403386f200ca04fc2d50095026e0b88042803f054473083411e561bc400f40559e4a34d42224047808e28f2027c6130c36040c14840298052021c01ec09f1b0900a605c816f069602ec0278029033e06cc0ce81b1033200f40f9834100aa31045fd8bd918562c9406580fd02ca1ca437e8fd700b500a605d80b9000e00a402ac055057900a605d80b9009e001c1a08c5f013626f4014850d0ce900a61a08c5f02de31041a581690e4a1cb43948707015e06ec5fd80291cce330c22385131a2e07240a48cc8815f1c9439687270e3630ac6258d4b0a22072204dc0d301b603345ec8cc717f610fc7a6823b07c501564de8a650b9e1f2404589bd02de14346c4850100aa204c3728d73193101564de80af184a3402027c0b90176420c645816f00aa067c0ea836502fa0d8c04d858f0b420284313893d009e016c0f4890680ab05bc5318c8b017231d402d80bf0cea07040df895f1a0e13ac6ff815300aa05b425c82d9214632040fe40bf817631d402d8479120d02ee04f839b0d9902e605c81c300b502e61cb8c74816f11f4207895e816b03c4697409184ae096c048406b923e25dc1b9806a81670b5c47040a9811a25c2051cc11009502866c087ca813f199433a86650cda186c414839b002205bc8488e3906c60da41a0825f018e327c04f81af1fca365c15b409f82de38ca003c379000d027633686a50162207429a8cff1f5e09440bf81b704e9026e043800281332bac03c4073969601ca049c37903e50246353809d0029023e12d8098801b00340ab408d801a048a045c00d14ad022600689be810f003436d4085801a2932041c00d124501e60068a0080e700344d6406d801a2552035c00d14a5019e00689ba80cb00345084063801a296a030c00d0715017e006896480bb00344bd405b801a141a02cc00d1381014e0068a20809f00340ab827100d5012e0068a448033003451d40018cea301c16f836f0d36122431f84ab09a638a427588070396012c02787fd046200641c685090b0615ec5db8001051e05847ba80591472014c36840598bc6176c4b040538c3219ac514850f14f1013e28889d10a1e00144dc404b980e18fc1b780a91c510126006861d14b5009600680248073003451740138b6e175c41880c103d100360098039001a25b43e88a2280731fec006c04f007200342818608801b012c01c804f1f3e01241c383570a061a8c1718a250fa228f42898a090042175c0b78d571d62168412f829f1c620474006404f807216d436c90cf0093140c0098970807300e43e8804f056a0122027c6f500730124286804b002625bc54d80388093012437a86748097012c33a804b0dea0122025c5030026012c284897080970e1c28183571b6a15e2024c01312e500e6009897c805b336428f8c6a804704448604013805a00e436986650126013c009804900b2140c366802312310126027804b0072024c02480b10a16) (ReplayFast.packedGroup 6 0x15a40238003157e24ac03584cd00e5008600b800900ae01bc0108003009214343124029813219cc022800900521434288860908463b94498401586d6144400a8f2700da09ac48b837113b100e6004800108f215cc2ba81f912bd0086274804c802f00240318021002d003e0178de9092e1864313817108463b9403685d70d4e025c03f8c13012233a41ef800f042e0aec0cd8b4f007e023a017cde902e2108c03680b904d609c463a809303ee06942d9802911ca3b442b3802f17360ba2010c03900ba00840208423013601846f4861916320202020c02100720174032809b0081008601c805d0042022201cc06300120bbc025826300a2011401290b70a2200e2028c04b04c60bbc012850100a215a404240518096002400280510f9a1ebc0298d21132600e485b806480a3012c43380528097020c0368000807f069415c401b807e027c00480630ad201c413c83b50d1e17d42f7804f0a16349400880050036106422280ab041900fe00485670a1a007c51b894d0fa6268a019c50d0011006e0198b67006601f401f80050036053c02585691e4a0f34265404b833a218200dc033001200fc00284790b6e19a42eb84a911820be40978403012a0a7c12e8257003500ce019805b00f601f4353842303f237a40b886110c4e18642b383af1c6217d47f988cd011a06fa019c501009601442b484790012011c019801b80fe027400d405180f601f40fc404b80f601f40fc804b083211e42db80a500fa00242f285691e4a015404580ad00920a1a025c569000a002401bc04f00c616b476088070f5a01d46908070804300dc12c80208047008c01e40439326269a00ac05b033a07540e980c7008a12a443082671e4900361c9809e800301140048051001a257c0188669009604c420680010086091c2428077017a159c6a981b700b61fc4775400180120144006895f008a00c40258131081a00040b78021159a1fbc2ba856704aa1fc402d400180020052023c001008d027e0008a3c80930004024409d8002162a04cc00103d9025e000835c810f0004043407f80020e7a03cc00114b101d60008a3080c7000403140718002293a027c0011445010e2db85d9048e083424185fc801b00044838051008a0c6400481710062139c0378043092207cc00683990d2a1bb40278fcd034d01460638044809709942b388f2808b00044de80090a26000401487f28063000445380088057000448340118002284a007c6a70b66058c1c240098cea0004004891b001e00ac05c89dd1466291c02589a5158a25cc0088dce8013000400780b913ba00c4523804b0012171c028403180022b5405c800e805700040158973148e012c00780b913ba2b144d2402b8002003c8438ad5001e421c4ee89a505c228640008a4702e219d40218a270cb6012c31b857e801f011433a802b00e2003c2808111004628640bb809e801f00044d2804b00e225cc31c80751482253c5238045144e00c400784871bd101c60158093008900ae000804b148e253c4ee80710002253c4ee824d148e01d4520852b0b9e012c022806d141601e44b988150ee613e4015407980020114036867502e2010c01840758ace19d2038cc53123501b60b881c6808b19d40008045069624dc0008a4700da204c6ba805080db012c37285691bc628fa026c8fd04190116022803b000219a40258a4713ba173c01e804d1236028c4b989a50b5e18e432e8db0808b011451385171465011652380018d76011400080a700b501166fa8044800f001c0c581e2808b00a402280010a161822030c5d709d637d45488061084637a40b88eef0c4e071c2768c1b0ad2054c29e80c3018a066c5a3826d0c96081c0f38567043d0186275805780b615a420c858708f216dc54885d7095223047778d83015a0152020c04b0a1e00e201fc42b00b5006600c8d8f12e1004e01f803d01721a3c009805a807f1ad4324403d82e6016a01dc035127500ae2808004803f1b5c00c80b9003e01b44b8401f803228cc4ed8a3d003e189401389a2803f004401540178a1a0062002c00500f100461c18016800b00ec4b48639003e00f44f88011000a04b44e980990462251201ec01f000227dc28589f88077007c8488df50bbd007e00f8a02806f01046ab401f807619f401f88130dca00dc03c8023003d00ee01f88130dca00dc03c9029007627ca00fc03d003d008601080a0807f00dc01f838d017200d46778d7d1aea26cc2b389b0807f00fc02b85eb006e02e4856803480af01e401b816f1c2a204c372803d006e324c70a801f80f2007c69b8910807f00dc05c86bf0a3100f631c89688077188c76040379336274c150839100f227fc2b489fb1272015a00bc24f0b720b3c14581fb1bbe005c059866904fa159c10e85810a9606ec464401f92d22dbc03c40158b160e7c01640138ace004a005c36f015100060b885d5007a02bc0008d931bea00dc33a4001807a00540b88df50cea0274005801f007600045638f110509000600680010432316201dc1711bea19d404e803a803f05c46fa8675013a007c01dc0af064200f401d401f82e202bc01e8df50cea007c248803b9bea00de022850f1261007e0dd800b073a00f400a81711bea19d404e84f709fe16340d181a5003e01dc03a80c9006e0bbc563820b05ca04d436280f3016a00ec28f8781183d)) (q (ReplayFast.packedGroup 4 0x42dc6bf8023000600040438009017200d47728069082205dc005800d0cba020c2d887d90a520212006c05f00ce0164021890a80170004043800f000e05ec03486890c5607cc1b581771dca104400180b9006a173c28080051afe008c34e85ad0eda007430088090c06209c48540078002021c0038001010e003c005809b00b5002e006800b001e12446f480030012144c032400b8002021c007800300120054005800d092214046f48005004e38d44008ce50a2635b46ba8567136d003600a8001010e0044009800d0031005600780030012004c4ed84911bd2144c4ea40138066000a006c01f001900460018001010e0024286801e801f003c000801b010d003e0008087001e00c424b85d70846159c2fa8fbf08c1003e6f48030800700040438003000a001e280801a8007018c00080870012001c04f804f10be000a003c0630002021c004804f1ae620243cd800700221e64001400782e20004043800919fe15a401b40038ad201c2000c001000e108c6f481711dca126400780c5179a0e34001400f800e00bc04e8003800e00bc0368025001e005c0048013033e000c00a80488027001c2118ee502e2002401680b70ab206fa003c0290012001c51c850d00f1001e01580070072016a003c01700420d2c01e8013017200ec0378567000e) (ReplayFast.packedGroup 0 0x1010e006c003800f00060e340f24003801e001c280800502f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27265 : (runProg 6 (evenMask 217) (s27265,get4 s27265 0) p27265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h79 h91 h96 h106 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z913,(R (R Z5596 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1853 68),(R Z7021 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z174 68),(R (R Z4438 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1118,(R (R Z5769 u106 106) u112 112),Z1118,Z1118⟩,⟨(R u120 Z2068 120),Z7514,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u65 Z418 65),(R (R Z5075 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z6260,Z1317,Z1317⟩,(R u110 (R u78 Z2383 78) 110),Z3382⟩,⟨⟨(R u79 Z639 79),(R (R Z5375 u106 106) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u78 Z1536 78),Z6541,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2729 53),Z3629⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),Z7197,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2941 121)⟩,⟨⟨Z251,(R (R Z4468 u32 32) u96 96),Z251,Z251⟩,⟨Z1154,Z5923,Z1154,Z1154⟩,⟨Z2151,Z7618,Z2151,Z2151⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z5124 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1355,Z6332,Z1355,Z1355⟩,(R u47 Z2463 47),Z3430⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1659,Z6606,Z1659,Z1659⟩,(R u117 Z2751 117),Z3690⟩⟩,⟨⟨⟨Z88,(R (R Z4262 u32 32) u96 96),Z88,Z88⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1966,(R Z7352 u64 64),Z1966,Z1966⟩,(R u121 Z2973 121)⟩,⟨⟨(R u79 Z321 79),(R Z4558 u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨Z2230,Z7712,Z2230,Z2230⟩,(R u47 Z3228 47)⟩,⟨⟨(R u4 Z557 4),Z5227,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6410,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u116 Z2598 116),Z3498⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5471 u91 91) u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1736,Z6734,Z1736,Z1736⟩,(R u117 Z2788 117),Z3762⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4328 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5710 u106 106) u112 112),Z1070,Z1070⟩,⟨(R Z2024 u111 111),Z7447,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z365 68),Z4628,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z6146,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2266,(R Z7836 u64 64),Z2266,Z2266⟩,Z3323⟩,⟨⟨Z599,Z5304,Z599,Z599⟩,⟨Z1495,(R Z6492 u64 64),Z1495,Z1495⟩,Z2665,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z5516 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,(R Z6877 u64 64),Z1802,Z1802⟩,(R u117 Z2846 117),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5600 u32 32) u96 96),Z917,Z917⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7071,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,Z5790,Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z7530 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u65 Z427 65),Z5087,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z6274,Z1328,Z1328⟩,(R u47 Z2402 47),Z3390⟩,⟨⟨(R u78 Z681 78),Z5396,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1546 78),Z6549,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2738 117),Z3637⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4150 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z5619 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z7238,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z268 78),(R Z4487 u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1161,Z5978,Z1161,Z1161⟩,⟨(R Z2162 u46 46),Z7662,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z517,Z5159,Z517,Z517⟩,⟨Z1367,Z6354,Z1367,Z1367⟩,(R u57 (R u53 Z2512 53) 57),Z3446⟩,⟨⟨(R u79 Z732 79),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1692 65),Z6630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2759 53),Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4272,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5638 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u47 Z1982 47),Z7400,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2979 121)⟩,⟨⟨Z334,(R Z4566 u106 106),Z334,Z334⟩,⟨(R Z1205 u56 56),Z6074,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2238 u111 111),(R Z7726 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1446 u96 96),Z6426,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u116 Z2602 116),Z3505⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5488 u91 91) u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),Z6782,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2818 53),Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4368 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,(R Z5718 u112 112),Z1090,Z1090⟩,⟨(R Z2028 u111 111),Z7456,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z372 68),(R Z4649 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z6174,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2278,Z3341⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5340 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1499,Z6500,Z1499,Z1499⟩,(R u120 (R u116 Z2703 116) 120),Z3585⟩,⟨⟨Z864,Z5558,Z864,Z864⟩,⟨Z1814,Z6935,Z1814,Z1814⟩,(R u120 (R u116 Z2891 116) 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5606 u32 32) u96 96),Z938,Z938⟩,⟨Z1871,(R Z7094 u64 64),Z1871,Z1871⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z208 65),(R (R Z4449 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R Z5822 u112 112),Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z7578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u116 Z3096 116)⟩,⟨⟨Z450,(R (R Z5115 u32 32) u96 96),Z450,Z450⟩,⟨Z1336,Z6302,Z1336,Z1336⟩,(R u47 Z2407 47),Z3417⟩,⟨⟨(R u78 Z686 78),(R Z5423 u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1566,(R Z6566 u64 64),Z1566,Z1566⟩,(R u117 Z2742 117),Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4186,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5624 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),(R Z7256 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2949 57)⟩,⟨⟨Z281,Z4510,Z281,Z281⟩,⟨Z1167,Z5990,Z1167,Z1167⟩,⟨(R u47 Z2196 47),(R Z7677 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u79 Z526 79),(R Z5211 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1398,Z6370,Z1398,Z1398⟩,(R u121 (R u117 Z2538 117) 121),Z3472⟩,⟨⟨(R u79 Z737 79),(R Z5449 u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),Z6656,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2763 53),Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4292,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z1995 47),(R Z7422 u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z341 4),Z4592,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1215 120),Z6110,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2242,Z7754,Z2242,Z2242⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z580 68),(R (R Z5241 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1455,Z6450,Z1455,Z1455⟩,(R Z2635 u52 52),Z3540⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5507 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1764 u106 106),(R Z6817 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2822 53),Z3786⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4388,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,Z5731,Z1103,Z1103⟩,⟨Z2052,Z7474,Z2052,Z2052⟩,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z379 68),(R Z4656 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z6200,Z1299,Z1299⟩,(R Z2292 u106 106),Z3355⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5344 u32 32) u96 96),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1509,Z6514,Z1509,Z1509⟩,(R u116 Z2707 116),Z3593⟩,⟨⟨Z885,(R (R Z5587 u32 32) u96 96),Z885,Z885⟩,⟨(R u4 Z1822 4),(R Z6970 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u116 Z2898 116) 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u91 91),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1900 117),Z7123,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2937 121)⟩,⟨⟨Z225,(R (R Z4460 u32 32) u96 96),Z225,Z225⟩,⟨Z1135,(R Z5842 u112 112),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z7588,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3105⟩,⟨⟨Z464,(R (R Z5119 u32 32) u96 96),Z464,Z464⟩,⟨Z1340,Z6318,Z1340,Z1340⟩,(R u47 Z2415 47),Z3424⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5430 u91 91),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1594,Z6580,Z1594,Z1594⟩,(R u117 Z2747 117),Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4204 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u110 Z1961 110),Z7296,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z306 u15 15),(R Z4528 u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1177,Z6006,Z1177,Z1177⟩,⟨Z2219,Z7691,Z2219,Z2219⟩,(R u110 Z3196 110)⟩,⟨⟨(R u4 Z548 4),(R Z5217 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z6398 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2560,Z3489⟩,⟨⟨(R u79 Z745 79),(R Z5461 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1726,(R Z6686 u64 64),Z1726,Z1726⟩,(R u120 (R u117 Z2783 117) 120),Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,Z7434,Z2010,Z2010⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z351 4),Z4616,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),Z6130,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2253,(R Z7790 u64 64),Z2253,Z2253⟩,(R u120 Z3301 120)⟩,⟨⟨(R u68 Z587 68),(R Z5276 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,Z6470,Z1474,Z1474⟩,(R u116 Z2647 116),Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5512 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z6838 u64 64),Z1787,Z1787⟩,(R u120 (R u117 Z2836 117) 120),Z3803⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4424 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5744,Z1113,Z1113⟩,⟨(R u120 Z2059 120),(R Z7500 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4671 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1310,(R Z6232 u64 64),Z1310,Z1310⟩,(R u47 Z2308 47),Z3373⟩,⟨⟨(R u78 Z634 78),(R (R Z5349 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),Z6534,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2721 53),Z3599⟩,⟨⟨Z899,(R (R (R Z5591 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨(R u4 Z1833 4),Z6986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u116 Z2904 116) 120),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R (R Z5597 u32 32) u96 96),Z914,Z914⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z7026 u64 64),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u57 Z2920 57)⟩,⟨⟨Z175,(R (R Z4440 u32 32) u96 96),Z175,Z175⟩,⟨Z1119,(R (R Z5772 u106 106) u112 112),Z1119,Z1119⟩,⟨(R u120 Z2072 120),Z7517,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3088⟩,⟨⟨(R u65 Z421 65),Z5076,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,Z6262,Z1319,Z1319⟩,(R u110 (R u78 Z2384 78) 110),Z3384⟩,⟨⟨(R u79 Z640 79),(R Z5376 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u78 Z1543 78),Z6545,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u53 Z2732 53),Z3632⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z5616 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨(R u117 Z1911 117),(R Z7201 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z254 u14 14),(R Z4474 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1155,(R Z5950 u64 64),Z1155,Z1155⟩,⟨(R Z2157 u46 46),(R Z7642 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z493,(R (R Z5125 u32 32) u96 96),Z493,Z493⟩,⟨Z1358,(R Z6346 u64 64),Z1358,Z1358⟩,Z2472,Z3441⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u1 Z1663 1),Z6610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2752 117),Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4263 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u110 Z1968 110),(R Z7361 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z322 79),(R Z4560 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1182,Z6061,Z1182,Z1182⟩,⟨Z2235,(R Z7717 u64 64),Z2235,Z2235⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z560 4),(R Z5228 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6414,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u116 Z2599 116),Z3500⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5472 u91 91) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1738,(R Z6763 u64 64),Z1738,Z1738⟩,(R u117 Z2789 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4340 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1076,(R Z5714 u106 106),Z1076,Z1076⟩,⟨(R Z2025 u111 111),Z7448,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z366 68),Z4632,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z6150,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2267,Z3327⟩,⟨⟨Z619,(R (R (R Z5314 u32 32) u91 91) u96 96),Z619,Z619⟩,⟨Z1496,Z6493,Z1496,Z1496⟩,(R u120 (R u116 Z2693 116) 120),Z3577⟩,⟨⟨(R u65 Z851 65),(R (R Z5518 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,(R Z6900 u64 64),Z1803,Z1803⟩,(R u117 Z2847 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R (R Z5601 u32 32) u96 96) u112 112),Z922,Z922⟩,⟨(R u68 Z1862 68),Z7072,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,Z5795,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z7538 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R Z6290 u64 64),Z1330,Z1330⟩,(R u47 Z2403 47),Z3412⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5402 u112 112),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1548 u96 96),Z6550,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2739 117),Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R Z5620 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,(R Z7247 u64 64),Z1924,Z1924⟩,Z2946⟩,⟨⟨(R u78 Z269 78),(R Z4488 u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1162,Z5982,Z1162,Z1162⟩,⟨Z2189,(R Z7666 u64 64),Z2189,Z2189⟩,Z3158⟩,⟨⟨(R Z518 u15 15),Z5171,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1394,Z6358,Z1394,Z1394⟩,(R u57 (R u53 Z2518 53) 57),Z3469⟩,⟨⟨(R u79 Z733 79),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1694 65),Z6634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2760 53),Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5640 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z7401,Z1984,Z1984⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z335 4),(R Z4570 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6078,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2239,(R Z7740 u64 64),Z2239,Z2239⟩,Z3259⟩,⟨⟨(R u4 Z566 4),(R (R Z5238 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,Z6428,Z1447,Z1447⟩,Z2611,Z3531⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5492 u91 91) u112 112),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1761,(R Z6792 u64 64),Z1761,Z1761⟩,(R u53 Z2819 53),Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4370 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,Z5719,Z1093,Z1093⟩,⟨(R Z2029 u111 111),(R Z7460 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z373 68),(R Z4650 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2289 u106 106) u112 112),Z3351⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5341 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1500,Z6502,Z1500,Z1500⟩,(R u120 (R u116 Z2704 116) 120),Z3586⟩,⟨⟨Z869,Z5564,Z869,Z869⟩,⟨Z1815,Z6941,Z1815,Z1815⟩,(R u120 (R u116 Z2892 116) 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5607 u32 32) u96 96),Z940,Z940⟩,⟨(R u53 Z1874 53),Z7096,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z4450 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,Z5827,Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z7579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3097⟩,⟨⟨Z456,(R (R Z5116 u32 32) u96 96),Z456,Z456⟩,⟨Z1337,Z6306,Z1337,Z1337⟩,(R u47 Z2409 47),Z3418⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5424 u91 91) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1568,(R Z6568 u64 64),Z1568,Z1568⟩,(R u117 Z2743 117),Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4192,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1951,(R Z7264 u64 64),Z1951,Z1951⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z302 u15 15),(R Z4516 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1169,Z5998,Z1169,Z1169⟩,⟨Z2198,(R Z7681 u64 64),Z2198,Z2198⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u79 Z532 79),(R (R Z5212 u91 91) u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1403,Z6372,Z1403,Z1403⟩,(R u121 (R u117 Z2544 117) 121),Z3473⟩,⟨⟨(R u79 Z739 79),(R Z5451 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1706,(R Z6670 u64 64),Z1706,Z1706⟩,(R u120 (R u117 Z2780 117) 120),Z3726⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4308,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2004,Z7423,Z2004,Z2004⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z345 4),(R Z4596 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1218 120),Z6114,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2243,(R Z7758 u64 64),Z2243,Z2243⟩,Z3291⟩,⟨⟨(R u68 Z581 68),(R (R Z5244 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z6453,Z1469,Z1469⟩,Z2639,Z3545⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5509 u32 32) u96 96),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1765,(R Z6828 u64 64),Z1765,Z1765⟩,(R u120 (R u117 Z2833 117) 120),Z3787⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4396 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R Z5732 u112 112),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z7478 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3052⟩,⟨⟨Z387,(R Z4666 u112 112),Z387,Z387⟩,⟨Z1300,Z6202,Z1300,Z1300⟩,(R Z2293 u112 112),Z3357⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,(R Z6530 u64 64),Z1518,Z1518⟩,(R u120 (R u116 Z2709 116) 120),Z3594⟩,⟨⟨Z887,(R (R (R Z5588 u32 32) u96 96) u106 106),Z887,Z887⟩,⟨(R u4 Z1825 4),(R Z6981 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2901 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3935 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R (R (R Z5611 u32 32) u96 96) u106 106),Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z7127 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2938 121)⟩,⟨⟨Z228,(R (R Z4462 u32 32) u96 96),Z228,Z228⟩,⟨Z1137,Z5862,Z1137,Z1137⟩,⟨(R Z2131 u106 106),Z7592,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1346,Z6326,Z1346,Z1346⟩,(R u47 Z2418 47),Z3425⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u79 Z1595 79),(R Z6597 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2748 117),Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4220,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z7302,Z1962,Z1962⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z307 u15 15),Z4544,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1178,Z6010,Z1178,Z1178⟩,⟨Z2223,Z7692,Z2223,Z2223⟩,(R u110 Z3200 110)⟩,⟨⟨(R u4 Z551 4),(R (R Z5222 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1435,(R Z6400 u64 64),Z1435,Z1435⟩,(R Z2581 u52 52),Z3491⟩,⟨⟨(R u79 Z748 79),(R Z5462 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,(R Z6688 u64 64),Z1729,Z1729⟩,(R u117 Z2784 117),Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2013,Z7438,Z2013,Z2013⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z352 4),Z4620,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,Z6136,Z1235,Z1235⟩,⟨Z2254,Z7803,Z2254,Z2254⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u68 Z589 68),Z5290,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,(R Z6489 u64 64),Z1475,Z1475⟩,(R u116 Z2648 116),Z3566⟩,⟨⟨(R u65 Z840 65),(R (R Z5513 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z6847 u64 64),Z1788,Z1788⟩,(R u117 Z2843 117),Z3805⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4428 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5752,Z1114,Z1114⟩,⟨Z2060,Z7501,Z2060,Z2060⟩,(R Z3076 u52 52)⟩,⟨⟨(R u1 Z396 1),(R Z4672 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1311,Z6234,Z1311,Z1311⟩,(R Z2320 u46 46),Z3375⟩,⟨⟨(R u78 Z635 78),(R (R Z5350 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1533,Z6536,Z1533,Z1533⟩,(R u53 Z2722 53),Z3603⟩,⟨⟨Z901,(R (R Z5592 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1836 4),(R Z6991 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2905 120),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z915,(R (R (R Z5598 u32 32) u96 96) u106 106),Z915,Z915⟩,⟨(R u68 Z1857 68),(R Z7030 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R Z5781 u106 106),Z1121,Z1121⟩,⟨(R Z2078 u112 112),(R Z7521 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3090⟩,⟨⟨(R u65 Z422 65),Z5080,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z6270,Z1322,Z1322⟩,(R u110 (R u78 Z2394 78) 110),Z3385⟩,⟨⟨(R u79 Z641 79),(R Z5379 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1544,Z6546,Z1544,Z1544⟩,(R u53 Z2736 53),Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z5617 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z7217,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z262 78),Z4482,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1158,Z5970,Z1158,Z1158⟩,⟨(R Z2159 u46 46),(R Z7651 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z5126 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,(R Z6348 u64 64),Z1363,Z1363⟩,(R (R Z2480 u46 46) u64 64),Z3443⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1680,(R Z6626 u64 64),Z1680,Z1680⟩,Z2753,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4264 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨Z1973,(R Z7369 u64 64),Z1973,Z1973⟩,(R u121 Z2976 121)⟩,⟨⟨(R u79 Z327 79),(R (R Z4562 u106 106) u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1183,Z6062,Z1183,Z1183⟩,⟨(R Z2236 u111 111),Z7718,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3244⟩,⟨⟨(R u4 Z561 4),(R (R Z5235 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1444 u91 91),Z6418,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u116 Z2600 116),Z3501⟩,⟨⟨Z758,(R Z5478 u91 91),Z758,Z758⟩,⟨Z1741,(R Z6778 u64 64),Z1741,Z1741⟩,Z2806,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4346 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1087,(R Z5715 u106 106),Z1087,Z1087⟩,⟨Z2026,(R Z7452 u64 64),Z2026,Z2026⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z367 68),Z4642,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z6166 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2268,Z3331⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5325 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1497,Z6494,Z1497,Z1497⟩,(R u116 Z2694 116),Z3581⟩,⟨⟨(R u65 Z854 65),(R (R Z5519 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z6916 u64 64),Z1808,Z1808⟩,(R u117 Z2848 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z928,(R (R Z5602 u32 32) u96 96),Z928,Z928⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7083,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z206 65),(R (R Z4446 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,(R Z5801 u112 112),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z7545 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3094⟩,⟨⟨Z436,(R Z5090 u91 91),Z436,Z436⟩,⟨Z1331,(R Z6292 u64 64),Z1331,Z1331⟩,(R u47 Z2404 47),Z3413⟩,⟨⟨(R u78 Z683 78),Z5407,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z6552,Z1553,Z1553⟩,(R u117 Z2740 117),Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4163 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z5622 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z7248,Z1937,Z1937⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z274 78),Z4490,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1163,Z5986,Z1163,Z1163⟩,⟨(R u47 Z2194 47),(R Z7672 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z519 u15 15),(R (R Z5195 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1396,Z6361,Z1396,Z1396⟩,(R u57 (R u53 Z2524 53) 57),Z3470⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1698 65),(R Z6652 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2761 53),Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4287 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5641 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z1985 47),Z7412,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z339 4),(R Z4586 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6098 u64 64),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2240 u111 111),(R Z7747 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u68 Z574 68),(R (R Z5239 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,(R Z6446 u64 64),Z1450,Z1450⟩,Z2613,Z3538⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5493 u91 91) u112 112),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R Z1762 u106 106),Z6795,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2820 53),Z3782⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4372 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1094,Z5724,Z1094,Z1094⟩,⟨Z2032,Z7462,Z2032,Z2032⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z377 68),(R Z4651 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),Z6193,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R Z2290 u106 106) u112 112),Z3352⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1505,Z6510,Z1505,Z1505⟩,(R u120 (R u116 Z2705 116) 120),Z3589⟩,⟨⟨Z875,Z5565,Z875,Z875⟩,⟨Z1816,(R Z6945 u64 64),Z1816,Z1816⟩,(R u120 Z2895 120),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z5608 u32 32) u96 96) u106 106),Z941,Z941⟩,⟨(R u53 Z1879 53),Z7098,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z4452 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1129,Z5830,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z7580,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z3098 116)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,Z6309,Z1338,Z1338⟩,(R u47 Z2412 47),Z3420⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5425 u91 91),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1571,Z6570,Z1571,Z1571⟩,(R u117 Z2744 117),Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 Z1952 110),Z7278,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z303 u15 15),Z4520,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1172,Z6000,Z1172,Z1172⟩,⟨(R u47 Z2207 47),Z7688,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z543 u91 91),(R Z5214 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),Z6378,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3475⟩,⟨⟨(R u79 Z742 79),(R Z5453 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1712,(R Z6672 u64 64),Z1712,Z1712⟩,(R u120 (R u117 Z2781 117) 120),Z3727⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4310,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,Z7429,Z2007,Z2007⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z346 4),Z4604,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1221 120),Z6126,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2245,(R Z7762 u64 64),Z2245,Z2245⟩,(R u120 Z3292 120)⟩,⟨⟨(R u68 Z583 68),(R (R Z5245 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z6454,Z1472,Z1472⟩,(R u116 Z2645 116),Z3546⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5510 u32 32) u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1770,Z6829,Z1770,Z1770⟩,(R u120 (R u117 Z2834 117) 120),Z3789⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4398,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R Z5737 u112 112),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R Z7482 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4667 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z6212,Z1302,Z1302⟩,(R (R Z2294 u106 106) u112 112),Z3359⟩,⟨⟨(R u78 Z632 78),(R (R Z5346 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6532 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u120 (R u116 Z2710 116) 120),Z3595⟩,⟨⟨Z888,(R (R Z5589 u32 32) u96 96),Z888,Z888⟩,⟨(R u4 Z1827 4),Z6982,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u116 Z2902 116) 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),(R Z7136 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z4464 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1146,Z5868,Z1146,Z1146⟩,⟨Z2140,(R Z7596 u64 64),Z2140,Z2140⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z5121 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,Z6328,Z1347,Z1347⟩,(R u47 Z2459 47),Z3427⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u79 Z1599 79),(R Z6600 u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u117 Z2749 117),Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4228 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5631 u32 32) u96 96),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1963,(R Z7342 u64 64),Z1963,Z1963⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z315 79),Z4552,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1179,(R Z6026 u64 64),Z1179,Z1179⟩,⟨Z2224,(R Z7696 u64 64),Z2224,Z2224⟩,Z3206⟩,⟨⟨(R u4 Z554 4),Z5224,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1436,Z6402,Z1436,Z1436⟩,(R Z2582 u52 52),Z3493⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5463 u91 91),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1734,Z6721,Z1734,Z1734⟩,(R u117 Z2785 117),Z3739⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4322 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z5660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z7439,Z2016,Z2016⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z353 4),(R Z4624 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),Z6138,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z7822 u64 64),Z2256,Z2256⟩,Z3317⟩,⟨⟨(R u68 Z590 68),(R Z5296 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R Z6490 u64 64),Z1484,Z1484⟩,(R u116 Z2649 116),Z3572⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6869,Z1789,Z1789⟩,(R u117 Z2844 117),Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R (R Z5754 u106 106) u112 112),Z1115,Z1115⟩,⟨(R u120 Z2062 120),Z7502,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3084⟩,⟨⟨(R u1 Z398 1),Z4730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z6253,Z1313,Z1313⟩,(R u110 Z2328 110),Z3376⟩,⟨⟨(R u79 Z637 79),(R (R Z5351 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u78 Z1534 78),Z6537,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u53 Z2725 53),Z3613⟩,⟨⟨Z908,(R (R Z5593 u32 32) u96 96),Z908,Z908⟩,⟨(R u68 Z1848 68),(R Z7000 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2909 120),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,(R (R Z5599 u32 32) u96 96),Z916,Z916⟩,⟨(R u68 Z1859 68),Z7068,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1122,(R Z5789 u112 112),Z1122,Z1122⟩,⟨Z2083,Z7526,Z2083,Z2083⟩,Z3091⟩,⟨⟨(R u65 Z424 65),(R Z5081 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z6272,Z1326,Z1326⟩,(R (R u110 (R Z2395 u106 106) 110) u112 112),Z3386⟩,⟨⟨(R u78 Z679 78),(R Z5381 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1545 78),Z6548,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2737 117),Z3635⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4146,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),(R Z7237 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z263 78),(R Z4486 u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1160,Z5974,Z1160,Z1160⟩,⟨(R Z2161 u46 46),(R Z7659 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z515 u15 15),Z5135,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1364,Z6350,Z1364,Z1364⟩,Z2507,Z3445⟩,⟨⟨(R u78 Z699 78),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1689 65),(R Z6628 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2758 53),Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4268,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z7383,Z1977,Z1977⟩,(R u121 Z2977 121)⟩,⟨⟨Z330,(R (R Z4563 u106 106) u112 112),Z330,Z330⟩,⟨(R Z1203 u32 32),Z6070,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2237 u111 111),(R Z7722 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3246⟩,⟨⟨(R u4 Z563 4),(R (R Z5236 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6422,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u116 Z2601 116),Z3503⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5486 u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1744,Z6779,Z1744,Z1744⟩,(R u53 Z2817 53),Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4366 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1088,Z5717,Z1088,Z1088⟩,⟨(R Z2027 u111 111),Z7455,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z371 68),Z4648,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z6168 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2276,Z3337⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5327 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1498,Z6497,Z1498,Z1498⟩,(R u120 (R u116 Z2697 116) 120),Z3583⟩,⟨⟨Z859,(R (R Z5520 u32 32) u96 96),Z859,Z859⟩,⟨Z1813,(R Z6931 u64 64),Z1813,Z1813⟩,(R u120 (R u116 Z2890 116) 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5605 u32 32) u96 96),Z935,Z935⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7090,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z207 65),(R (R Z4448 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,(R Z5817 u112 112),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z7577 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3095 116)⟩,⟨⟨Z440,(R (R Z5102 u32 32) u96 96),Z440,Z440⟩,⟨Z1335,Z6294,Z1335,Z1335⟩,(R u47 Z2406 47),Z3415⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1564,(R Z6565 u64 64),Z1564,Z1564⟩,(R u117 Z2741 117),Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4166,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z5623 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z7252,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2948 57)⟩,⟨⟨Z277,Z4502,Z277,Z277⟩,⟨Z1165,Z5989,Z1165,Z1165⟩,⟨(R u47 Z2195 47),Z7673,(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R Z3180 u64 64)⟩,⟨⟨Z523,(R (R (R Z5209 u32 32) u91 91) u96 96),Z523,Z523⟩,⟨Z1397,Z6362,Z1397,Z1397⟩,(R u57 (R u53 Z2525 53) 57),Z3471⟩,⟨⟨(R u79 Z736 79),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z6654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2762 53),Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4288 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z1986 47),Z7418,(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z2999⟩,⟨⟨(R u4 Z340 4),(R Z4588 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1212 120),(R Z6100 u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2241 u111 111),(R Z7753 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1453,(R Z6448 u64 64),Z1453,Z1453⟩,(R Z2634 u52 52),Z3539⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5498 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),(R Z6805 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2821 53),Z3784⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4382 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R Z5725 u112 112),Z1101,Z1101⟩,⟨Z2034,Z7463,Z2034,Z2034⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z378 68),(R Z4652 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z6194,Z1288,Z1288⟩,(R (R Z2291 u106 106) u112 112),Z3353⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z5343 u32 32) u96 96),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1507,Z6512,Z1507,Z1507⟩,(R u116 Z2706 116),Z3591⟩,⟨⟨Z882,(R Z5571 u112 112),Z882,Z882⟩,⟨Z1818,(R Z6958 u64 64),Z1818,Z1818⟩,(R u120 (R u116 Z2896 116) 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R (R (R Z5609 u32 32) u96 96) u106 106),Z956,Z956⟩,⟨(R u53 Z1885 53),(R Z7117 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z4458 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,Z5837,Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R Z7587 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3101⟩,⟨⟨(R Z462 u14 14),(R (R Z5118 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1339,Z6310,Z1339,Z1339⟩,(R u47 Z2413 47),Z3422⟩,⟨⟨(R u78 Z689 78),(R Z5426 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u79 Z1593 79),Z6578,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u117 Z2745 117),Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5627 u32 32) u96 96),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1954,(R Z7286 u64 64),Z1954,Z1954⟩,(R u57 Z2952 57)⟩,⟨⟨Z304,Z4524,Z304,Z304⟩,⟨Z1176,Z6002,Z1176,Z1176⟩,⟨Z2217,Z7689,Z2217,Z2217⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z546,(R (R Z5215 u91 91) u112 112),Z546,Z546⟩,⟨(R Z1419 u32 32),Z6382,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3488⟩,⟨⟨(R u79 Z743 79),(R Z5459 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1723,(R Z6685 u64 64),Z1723,Z1723⟩,(R u120 (R u117 Z2782 117) 120),Z3729⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4312,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R Z5650 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,(R Z7433 u64 64),Z2009,Z2009⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z347 4),Z4612,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1224 120),Z6129,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2248,Z7782,Z2248,Z2248⟩,(R u120 Z3295 120)⟩,⟨⟨(R u68 Z586 68),(R (R Z5246 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z6462,Z1473,Z1473⟩,(R u116 Z2646 116),Z3548⟩,⟨⟨Z811,(R (R (R Z5511 u32 32) u96 96) u106 106),Z811,Z811⟩,⟨Z1782,Z6834,Z1782,Z1782⟩,(R u120 (R u117 Z2835 117) 120),Z3801⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4422 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,Z5742,Z1110,Z1110⟩,⟨(R Z2056 u56 56),Z7492,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4668 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z6214,Z1305,Z1305⟩,Z2295,Z3372⟩,⟨⟨(R u78 Z633 78),(R (R Z5347 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1531,Z6533,Z1531,Z1531⟩,(R u116 Z2716 116),Z3596⟩,⟨⟨Z895,(R (R Z5590 u32 32) u96 96),Z895,Z895⟩,⟨(R u4 Z1831 4),Z6985,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u116 Z2903 116) 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),(R Z7166 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z4466 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1151,Z5914,Z1151,Z1151⟩,⟨Z2145,(R Z7604 u64 64),Z2145,Z2145⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z5122 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z6330,Z1349,Z1349⟩,(R u47 Z2461 47),Z3428⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6602,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u117 Z2750 117),Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4256 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u110 Z1965 110),Z7348,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 Z316 79),(R Z4556 u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1180,(R Z6028 u64 64),Z1180,Z1180⟩,⟨Z2225,(R Z7704 u64 64),Z2225,Z2225⟩,Z3211⟩,⟨⟨(R u4 Z555 4),Z5226,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6409,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2585,Z3495⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5464 u91 91) u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1735,(R Z6730 u64 64),Z1735,Z1735⟩,(R u117 Z2786 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4326 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R (R Z5665 u106 106) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,(R Z7443 u64 64),Z2022,Z2022⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z361 68),Z4626,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z6140,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,(R Z7826 u64 64),Z2264,Z2264⟩,Z3319⟩,⟨⟨(R u68 Z592 68),(R Z5297 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,(R Z6491 u64 64),Z1487,Z1487⟩,Z2658,Z3574⟩,⟨⟨(R u65 Z845 65),(R (R Z5515 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z6873 u64 64),Z1790,Z1790⟩,(R u117 Z2845 117),Z3808⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R Z5759 u106 106),Z1116,Z1116⟩,⟨(R u120 Z2066 120),(R Z7511 u64 64),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z5060 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z6254,Z1316,Z1316⟩,(R Z2347 u111 111),Z3380⟩,⟨⟨(R u79 Z638 79),Z5362,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1535,Z6538,Z1535,Z1535⟩,(R u53 Z2726 53),Z3620⟩,⟨⟨Z911,(R (R Z5595 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z7015 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2914 57),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27265 ok27265)
