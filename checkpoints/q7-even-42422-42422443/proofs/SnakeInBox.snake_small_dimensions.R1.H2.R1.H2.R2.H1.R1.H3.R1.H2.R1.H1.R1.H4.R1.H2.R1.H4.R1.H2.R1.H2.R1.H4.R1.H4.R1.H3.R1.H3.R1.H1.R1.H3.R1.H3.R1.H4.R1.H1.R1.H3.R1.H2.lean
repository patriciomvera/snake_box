import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s26855 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 918828888023990316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022413883174158368) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 6493974574551758274586) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 95663551791109) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 8855473082258443518004) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 124809066807384) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007267) (lf 7231952435987167510576) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1135024762768031830) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 9372081009808703979598) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 846773496364531724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072827)) (node (node (lf 51129237020685) (lf 1135002771930857500) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913260) (lf 720654013959503886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 104463134605326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 9371981911925203976236) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 138001327095844) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 104463939911706) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143965709) (lf 98964972798004) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155279) (lf 9372026955618059157562) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948559) (lf 1022438074980466758) (lf 16174948559) (lf 16174948559)) (node (lf 8121131109) (lf 118759604551736) (lf 8121131109) (lf 8121131109))) (node (node (lf 12147925139) (lf 131950321729636) (lf 12147925139) (lf 12147925139)) (node (lf 12819308695) (lf 1117019159478976602) (lf 12819308695) (lf 12819308695)) (node (lf 136903762043033) (lf 8560226075896518934540) (lf 136903762043033) (lf 136903762043033)) (lf 1148555360443678910)) (node (node (lf 4228079639) (lf 112156226453532) (lf 4228079639) (lf 4228079639)) (node (lf 140200551866543) (lf 1022401787740766228) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870067985174806694) (lf 8559982885914686996500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881))) (node (node (node (lf 1105927) (lf 113258623778844) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 9371909855430677545006) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1022431475763118118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 855787294031331360) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301985295) (lf 1116994971095728186) (lf 5301985295) (lf 5301985295)) (node (lf 3288703017) (lf 1135019264605634636) (lf 3288703017) (lf 3288703017)) (node (lf 14832836819) (lf 15571116136) (lf 14832836819) (lf 14832836819)) (node (lf 8523800663) (lf 120959030493246) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1144040758115811430) (lf 3825475609) (lf 3825475609)) (node (lf 8120639541) (lf 9298240003512342544486) (lf 8120639541) (lf 8120639541)) (node (lf 2072797) (lf 82472901722126) (lf 2072797) (lf 2072797)) (lf 3195149)) (node (node (lf 1335331) (lf 1144031961552699420) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 1022401787874983958) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 12617678868) (lf 132506789404841) (lf 132506789404841)) (lf 3227993))) (node (node (node (lf 598057) (lf 918828890909671468) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 7896125296833490157620) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 11811971120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8892402629997261095088) (lf 96768029491236) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957261) (lf 1144026464464650316) (lf 5435957261) (lf 5435957261)) (node (lf 1080961228892078224) (lf 9150548944137946316878) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1098999269451923604) (lf 8117243009348296425484) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 13872496543863466033208)) (node (node (lf 50031738724379) (lf 927836086473162780) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 1022413881831981068) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564335777) (lf 87970459942926) (lf 14564335777) (lf 14564335777)) (lf 3490077)) (node (node (lf 99517413499043) (lf 1117024657037197340) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 1022407285701640218) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 846764700942467094) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 927836087949836332) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 8117288053041151606810) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 1080959577006932014) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 9372026952319524274228) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 2056380) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023651) (lf 12617908272) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 8926298202) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1117010363385856086) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 7674674273965792755724) (lf 66526426882121) (lf 66526426882121)) (lf 1711436586065756268)) (node (node (lf 10478164982626875768844) (lf 963869282075574300) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564735) (lf 1022418280012775438) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 108861181181966) (lf 57731273252903) (lf 57731273252903)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 810743596478529582) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1022431475628900388) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 8560262112390119358490) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 1116991672560844852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 9150512914241415659596) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 1022435876628267088) (lf 16174948557) (lf 16174948557)) (node (lf 7852564533) (lf 1044939579771912254) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777027746147745798) (lf 138547391594596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 1135039055815114842) (lf 12819259543) (lf 12819259543)) (node (lf 16711885001) (lf 127552744914956) (lf 16711885001) (lf 16711885001)) (lf 3162371)) (node (node (lf 516123) (lf 113255738097692) (lf 516123) (lf 516123)) (node (lf 4228325409) (lf 1022413882368851988) (lf 4228325409) (lf 4228325409)) (node (lf 57731273498697) (lf 7010483405318030360596) (lf 57731273498697) (lf 57731273498697)) (lf 3342661))) (node (node (node (lf 581639) (lf 6711115783) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1135002771931217966) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 15235072038) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 8117423164328507850784) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 927853682350473292) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 1117004865827799116) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836805) (lf 7010402336126691033100) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 120959433146436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780631) (lf 1144046255673950320) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 9372081023002843512934) (lf 12416622761) (lf 12416622761)) (node (lf 8523571287) (lf 7010456380421731205134) (lf 8523571287) (lf 8523571287)) (lf 3162383)) (node (node (lf 11208532131) (lf 136347495645212) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 1022408384944848918) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117024664621465768) (lf 104463537258516) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3473755))) (node (node (node (lf 1253511) (lf 1035922481221517356) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 963869282344288308) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 1022424879901212728) (lf 5436465167) (lf 5436465167)) (node (lf 974965) (lf 12617809956) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 113258623959118) (lf 9731956877) (lf 9731956877)) (node (lf 3959840787) (lf 1035941170838716494) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587207) (lf 8559982881516640485388) (lf 48934106587207) (lf 48934106587207)) (lf 136904835801273)) (node (node (lf 12483518610) (lf 1135001672419213340) (lf 12483518610) (lf 12483518610)) (node (lf 105016045559963) (lf 1022425976460066828) (lf 105016045559963) (lf 105016045559963)) (node (lf 14765654176) (lf 90169483231246) (lf 14765654176) (lf 14765654176)) (lf 3309861)) (node (node (lf 810740302977712260) (lf 1144052852273938460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093574) (lf 138001327013914) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 8560009908611962896406) (lf 1941707) (lf 1941707)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 94564711612460) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022438072430329888) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 90170288537626) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 918836585276473402) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396576851988690042896) (lf 15235268670) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 118759067680816) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 138547391594586) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 9298239994716249522262) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601495359512) (lf 990895281510514700) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139104127525053)) (node (node (lf 270363) (lf 1135006070465789980) (lf 270363) (lf 270363)) (node (lf 516143) (lf 936826794463068174) (lf 516143) (lf 516143)) (node (lf 108203214782563297027211302) (lf 127552879132686) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955))) (node (node (node (lf 106501) (lf 138547391594503) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 918829987535618094) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 16845668388) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 6789140497428692369440) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 1144013270325116980) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 963882477154910284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 16846028880) (lf 16174948497) (lf 16174948497)) (node (lf 2072821) (lf 13289095238) (lf 2072821) (lf 2072821))) (node (node (lf 1253401) (lf 139647037456484) (lf 1253401) (lf 1253401)) (node (lf 16577257623) (lf 1144052852273938522) (lf 16577257623) (lf 16577257623)) (node (lf 104576584816600607743361050) (lf 846758103335731214) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707)) (node (node (lf 516111) (lf 1117005965339246620) (lf 516111) (lf 516111)) (node (lf 175926021652528) (lf 1022425976996937748) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243881) (lf 846773496901402644) (lf 62129454243881) (lf 62129454243881)) (lf 3457357))) (node (node (node (lf 1630343) (lf 131948911755271) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1116988373153382446) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 1022424879364341808) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 114359947362336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927837190347636870) (lf 112159112331340) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849681) (lf 9371981929517390020684) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564237461) (lf 78074720927756) (lf 14564237461) (lf 14564237461)) (node (lf 2089207) (lf 120960238452816) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 1144050653854679160) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 1040475) (lf 8117261024846317568014) (lf 1040475) (lf 1040475)) (lf 3195157)) (node (node (lf 55528357404707) (lf 131948912345116) (lf 55528357404707) (lf 55528357404707)) (node (lf 918844288368394372) (lf 1022425977131155478) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117024664621220008) (lf 5903651740395191353366) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3318163))) (node (node (node (lf 1253509) (lf 1144008872278605868) (lf 1253509) (lf 1253509)) (node (lf 130304812884133) (lf 1116991671688183860) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 1022435875017654328) (lf 114912858300615) (lf 114912858300615)) (node (lf 974947) (lf 6789194543922755797030) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1144027563976278094) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 1144027563506221134) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 7010483400919983849484) (lf 5839052823) (lf 5839052823)) (lf 9187586568371679461560)) (node (node (lf 18143888236557) (lf 918829986595848220) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150619963546) (lf 1044959917515800588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843875) (lf 7010555459613533536270) (lf 843875) (lf 843875)) (lf 3375405)) (node (node (lf 56628003282983) (lf 783720899873718316) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 1130517866014703642) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 891816090379272214) (lf 1958091) (lf 1958091)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1035922479141126188) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022408385884373028) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 101165404979226) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 837768495663366196) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 8855401027962940342330) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 15235317828) (lf 14027448525) (lf 14027448525)) (node (lf 1728691) (lf 12617973816) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 139646433181703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 126450683117658) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 8117423153333391573004) (lf 16711885015) (lf 16711885015)) (lf 9335178535360133824700)) (node (node (lf 4228128783) (lf 102260621656092) (lf 4228128783) (lf 4228128783)) (node (lf 69823216705583) (lf 1044959917650018318) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 82473304375316) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 1155205) (lf 98964972404764) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 8855364992568851546158) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 1022421580158320678) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 96767761055776) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891648401540) (lf 102263507681338) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9298122895628379537484) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 16846094424) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 15570796648) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 1117019159478976519) (lf 5972893719) (lf 5972893719)) (node (lf 1107986675349635222) (lf 1144046255204073572) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605853) (lf 5903633721598635327502) (lf 68725718605853) (lf 68725718605853)) (lf 3260681)) (node (node (lf 270361) (lf 117654455762972) (lf 270361) (lf 270361)) (node (lf 4765294659) (lf 1022438071625023508) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 96766955749396) (lf 66527500738633) (lf 66527500738633)) (lf 3260753))) (node (node (node (lf 204817) (lf 139646903238684) (lf 204817) (lf 204817)) (node (lf 11068532859376786243596) (lf 9371981913024715604014) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 936845487771353136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 846773497975144484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 1080976069681348684) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328744) (lf 963883575995449422) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269854691524) (lf 7674512144379207122956) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2039929)) (node (node (lf 14564139161) (lf 1144052852877934716) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1022401787203895308) (lf 1531963) (lf 1531963)) (node (lf 1040463) (lf 7010483402019495477262) (lf 1040463) (lf 1040463)) (lf 3326229)) (node (node (lf 55528894341157) (lf 1080990361923141660) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1044959918186889238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 7305604289999667413014) (lf 909387) (lf 909387)) (lf 3424613))) (node (node (node (lf 1384593) (lf 918829990421299246) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1080962874132430900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 15235219512) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 101166210285606) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 117656670470230) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 9150666037728258162766) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 7674584201973245181964) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 51129237069837) (lf 95664222879772) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021045) (lf 1022399588314824718) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731139018789) (lf 101164599672846) (lf 57731139018789) (lf 57731139018789)) (lf 3522861)) (node (node (lf 11745435815) (lf 837764095402262572) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 15234973722) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 107762206408726) (lf 2056395) (lf 2056395)) (lf 3457393))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1022418281220735008) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 846764701210902554) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 95666437832750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 9150620987438333214772) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 124809335242844) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007251) (lf 8560118009296671146032) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1135024762902249558) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 117654455795798) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108004270018969750) (lf 7674638245168773726220) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2089211)) (node (node (lf 10477894764999764770828) (lf 1144009971319816220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551150198964) (lf 1022407284896333838) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678058756990325784612) (lf 7305793436785970806798) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375413))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 9372026947921477763116) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1022421580024102948) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8560172040397571784730) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 98962757812231) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458762415) (lf 7896134317226884448332) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448465) (lf 1044959921408114758) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 120958627840056) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147957909) (lf 136347495727109) (lf 12147957909) (lf 12147957909)) (node (lf 16577454265) (lf 1135033558256894042) (lf 16577454265) (lf 16577454265)) (node (lf 1777865) (lf 114358605185036) (lf 1777865) (lf 1777865)) (lf 140204511772862)) (node (node (lf 221207) (lf 1117004865827602460) (lf 221207) (lf 221207)) (node (lf 17114325167) (lf 1022405086275698708) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 84672327663636) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 122887) (lf 113258757996572) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1035923578652672046) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 1022435873809694758) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 990895282852692000) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 1135009369605242938) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 1144026463994593356) (lf 3288702993) (lf 3288702993)) (node (lf 14564352197) (lf 16846225512) (lf 14564352197) (lf 14564352197)) (node (lf 7986798679) (lf 127556100358206) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 1144040757645852679) (lf 5972959257) (lf 5972959257)) (node (lf 8120639529) (lf 9372026979807314968678) (lf 8120639529) (lf 8120639529)) (node (lf 16980353229) (lf 5903651735997144842254) (lf 16980353229) (lf 16980353229)) (lf 3244301)) (node (node (lf 2617548835) (lf 6711623708) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1130488178931875862) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803273) (lf 7231979442191768993812) (lf 136905372803273) (lf 136905372803273)) (lf 3277145))) (node (node (node (lf 79791760605869320014184452) (lf 963864887183458348) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 8486430114392524308532) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 15235153968) (lf 1695823) (lf 1695823)) (node (lf 1085498367919390896) (lf 846777896021721124) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 963883578881130574) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 9298122896727891165262) (lf 1466419) (lf 1466419)) (node (lf 1098999269854576788) (lf 82472767504396) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 136905775456441)) (node (node (lf 6107389979) (lf 963864884028997660) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124557991190806554) (lf 1022418279878557708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14765719760) (lf 6493992582353198022670) (lf 14765719760) (lf 14765719760)) (lf 3359007)) (node (node (lf 99517413531813) (lf 1144046255204073500) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1022408385213284378) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 7010483406417541988374) (lf 1958125) (lf 1958125)) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 963864884297777196) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 87971265249306) (lf 8389501029) (lf 8389501029))) (node (node (lf 5033287691) (lf 1116988374025961518) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 9372062981116543303732) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 936853182742134846) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 104465416306736) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 126452763508826) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 1135024762163773526) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882073) (lf 101164465455116) (lf 66526426882073) (lf 66526426882073)) (lf 1711436586065756252)) (node (node (lf 2214813719) (lf 98962086723612) (lf 2214813719) (lf 2214813719)) (node (lf 4228341807) (lf 124807187382286) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 114358739402766) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326265))) (node (node (node (lf 1597603) (lf 95666437472263) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 9371756733043346669614) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 1022435873675477028) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 118757591285786) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136196747268) (lf 1116991671687872519) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131404458745999) (lf 9298086866831360507980) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 1022438075651555408) (lf 14027432081) (lf 14027432081)) (node (lf 16980582645) (lf 12752224318) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 139646433263621) (lf 14429659287) (lf 14429659287)) (node (lf 12013854871) (lf 1144046255204073562) (lf 12013854871) (lf 12013854871)) (node (lf 16711884953) (lf 5534689832924518449166) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 4228046863) (lf 113256409186332) (lf 4228046863) (lf 4228046863)) (node (lf 4228259873) (lf 1022418280415428628) (lf 4228259873) (lf 4228259873)) (node (lf 57731273498665) (lf 87970862596116) (lf 57731273498665) (lf 57731273498665)) (lf 3162439))) (node (node (node (lf 1171591) (lf 126452763508764) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 1144009971320176686) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 16845684774) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040714415) (lf 8560145022098342395936) (lf 16040714415) (lf 16040714415))) (node (node (lf 927820697673220230) (lf 963882479369502796) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1144026463994675276) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443482329) (lf 7305550241306580729868) (lf 16443482329) (lf 16443482329)) (node (lf 2040055) (lf 127556503011396) (lf 2040055) (lf 2040055))) (node (node (lf 12416393367) (lf 1135043454465704056) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 9298276037806919712880) (lf 12416622745) (lf 12416622745)) (node (lf 745559) (lf 7231817309306648477710) (lf 745559) (lf 745559)) (lf 3211535)) (node (node (lf 12013838499) (lf 138546787336220) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 1022418280549646358) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110232232) (lf 114359142055956) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490139))) (node (node (node (lf 1384583) (lf 1080958477495304236) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 9150548929844295155764) (lf 130304812916909) (lf 130304812916909)) (node (lf 43435743043599) (lf 1022425979412856888) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 104464611000356) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 1080977169192976462) (lf 10805715087) (lf 10805715087)) (node (lf 1482931) (lf 1080977167783510094) (lf 1482931) (lf 1482931)) (node (lf 5973401671) (lf 84671790792716) (lf 5973401671) (lf 5973401671)) (lf 1121531563521933528)) (node (node (lf 12483518602) (lf 1144008871808172060) (lf 12483518602) (lf 12483518602)) (node (lf 103916399648923) (lf 1022431474018287628) (lf 103916399648923) (lf 103916399648923)) (node (lf 14497218720) (lf 7674593210272011567118) (lf 14497218720) (lf 14497218720)) (lf 3162407)) (node (node (lf 810742502000967812) (lf 7527055302971760164908) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 1130507970409906202) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 87970996813846) (lf 1941675) (lf 1941675)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1080958476085837868) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1044959918857977888) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 91269800181786) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 1144009971319816197) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 8855355991966666555450) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 16845881406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 8560280138883256778800) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 138547525812314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9372026971011221946454) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248486395928) (lf 12617613324) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1139548161054703836)) (node (node (lf 2214780943) (lf 1144013269854748700) (lf 2214780943) (lf 2214780943)) (node (lf 8523341871) (lf 1022431474152505358) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 5682272796012252938260) (lf 131407277777095) (lf 131407277777095)) (lf 3473723))) (node (node (node (lf 172037) (lf 139646903238663) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 8855355985369596788782) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 1022413883576811558) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 846766900636844064) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 1144013270459334708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 8486466156383682871372) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 1022438076188426328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549813) (lf 13960183888) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 1080990363332509798) (lf 1677910037) (lf 1677910037)) (node (lf 855785096216887446) (lf 1135033558256894052) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810525) (lf 8117234003248553295886) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 10551816850932691550222) (lf 1135020364117164060) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 175926021652512) (lf 936830092997951508) (lf 175926021652512) (lf 175926021652512)) (node (lf 66527500755017) (lf 7231916391796985692180) (lf 66527500755017) (lf 66527500755017)) (lf 3457359))) (node (node (node (lf 204807) (lf 136348368306204) (lf 204807) (lf 204807)) (node (lf 11068532859376786292772) (lf 1144009971320258606) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121509793800333) (lf 1022425978875985968) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 120957017227296) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 112159246549068) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 9372026965513663807564) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443449493) (lf 6051198665889813790732) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 127557308317776) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1144052852273938437) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 1022395190134030348) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523538511) (lf 84671925010446) (lf 8523538511) (lf 8523538511)) (lf 3227925)) (node (node (lf 55528894275619) (lf 136347495727132) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1022431474689376278) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 846761402407534614) (lf 909421) (lf 909421)) (lf 3514795))) (node (node (node (lf 1384581) (lf 1144008872412823596) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 1135006070466101300) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 1022438074040942648) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 8560081975002093977638) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1144027564110495822) (lf 11879456909) (lf 11879456909)) (node (lf 1532083) (lf 1144027563506303054) (lf 1532083) (lf 1532083)) (node (lf 119311441748119) (lf 87970325725196) (lf 119311441748119) (lf 119311441748119)) (lf 1121531562716496056)) (node (node (lf 51129505521691) (lf 927837185984806940) (lf 51129505521691) (lf 51129505521691)) (node (lf 9224218816401005428890) (lf 15234859020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 7674638246268285353998) (lf 1892579) (lf 1892579)) (lf 3391789)) (node (node (lf 10846892702916925472774) (lf 9371729710346070769708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 972880883672088598) (lf 1958059) (lf 1958059)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1080958476085919788) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022413883442593828) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 855787293628678170) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476885643) (lf 918833288956182580) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 1080966172667232314) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595533) (lf 16845930564) (lf 132505178595533) (lf 132505178595533)) (node (lf 9224480056518695862450) (lf 104465953177656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182728842672787832836) (lf 139647037456474) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 131948912345178) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 8560145011103226118156) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 270351) (lf 1144016568389681180) (lf 270351) (lf 270351)) (node (lf 8523341883) (lf 15234875406) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 5903651739295679725588) (lf 135805189808295) (lf 135805189808295)) (lf 3375425))) (node (node (node (lf 1220741) (lf 98965106622492) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 9371873826633658515502) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1022424878693253158) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 7231952427191074488352) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 1035930177802911802) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 9371909871923351961676) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 1044959922884509788) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 107764890763326) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 1135033558861054054) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287171734) (lf 1135043453861691492) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718491165) (lf 846759202847375374) (lf 68725718491165) (lf 68725718491165)) (lf 3293449)) (node (node (lf 270353) (lf 1080981565829988380) (lf 270353) (lf 270353)) (node (lf 13356277955) (lf 1044959918052671508) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 101165002326036) (lf 66527500738601) (lf 66527500738601)) (lf 3342673))) (node (node (node (lf 335889) (lf 139647037456412) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 9372026949020989390894) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1022435874480783408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 7010555471708161441828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 1117004866700378188) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 963883576666538062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 990910679371776148) (lf 8117234002149041668108) (lf 990910679371776148) (lf 990910679371776148)) (lf 66527500640313)) (node (node (lf 1269787) (lf 783720896249823260) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 1022405085738827788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832836817) (lf 7231844330904412749838) (lf 14832836817) (lf 14832836817)) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 1117019159478976540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 15234940950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 8117261029244364079126) (lf 909355) (lf 909355)) (lf 3457381))) (node (node (node (lf 1646737) (lf 927837189676056622) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 1116991671688265780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 113813078204559) (lf 16845832248) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 12617826342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 90169349013516) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1040507)) (node (node (lf 18143888187405) (lf 1035923578652311580) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021037) (lf 1022401787338113038) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162274341) (lf 12617629710) (lf 59930162274341) (lf 59930162274341)) (lf 3359023)) (node (node (lf 15503532199) (lf 8855274919476792344620) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 16845586458) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 114359276273686) (lf 2056363) (lf 2056363)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 9150503889449974857772) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 124807187529760) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 7010483408616565243930) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 95666437914670) (lf 1138699) (lf 1138699)) (node (lf 34637904994347) (lf 9371981916323250487348) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416656526) (lf 127558584074344) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007219) (lf 101166881374256) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 1144031962022789206) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 1035945568885227606) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108003719927611542) (lf 8560081960708442816524) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056379)) (node (node (lf 10478164982626875818004) (lf 837768490630152220) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138551150198956) (lf 1022408384407977998) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 7674728318260832927758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424565))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 9372062976718496792620) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1022424878559035428) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 107762474844186) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 1035926879268028468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 927853679464792140) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595473) (lf 15235334214) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566565) (lf 127555697705016) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 136348368306276) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416508055) (lf 1144040757645852762) (lf 12416508055) (lf 12416508055)) (node (lf 2040025) (lf 8560280119092047478796) (lf 2040025) (lf 2040025)) (lf 140204511707326)) (node (node (lf 4228079631) (lf 1144026463994478620) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044462) (lf 1022407285298987028) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243941) (lf 6493974571253223391252) (lf 62129454243941) (lf 62129454243941)) (lf 3195205))) (node (node (node (lf 188423) (lf 8926216220) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1080959575597465646) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022438072832983078) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 12617777184) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 1135009369739460666) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703085) (lf 1035940071327170636) (lf 7583703085) (lf 7583703085)) (node (lf 14564352149) (lf 5460875833932270125068) (lf 14564352149) (lf 14564352149)) (node (lf 17114800375) (lf 7674737355146901635140) (lf 17114800375) (lf 17114800375))) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 8120639513) (lf 9298276032309361573990) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 6493947546356924235790) (lf 16980353229) (lf 16980353229)) (lf 3260685)) (node (node (lf 2886000675) (lf 126450683035676) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1022405086409916438) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 8117423157731438084116) (lf 136905372803241) (lf 136905372803241)) (lf 3342681))) (node (node (node (lf 1106053) (lf 94566926204972) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 9150512901047276126260) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 16845766704) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367650955440) (lf 8560118002699601379364) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5436088337) (lf 963883579015348302) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9371909873022863589454) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 846761401736445964) (lf 1761367) (lf 1761367)) (lf 136905775325369)) (node (node (lf 102264984453258) (lf 94564040146972) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 124807187365900) (lf 105016045559987) (lf 105016045559987)) (node (lf 120960776274080) (lf 846766899428884494) (lf 120960776274080) (lf 120960776274080)) (lf 3178789)) (node (node (lf 6641602578041397330052) (lf 1135043453861691420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1022418280818081818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 7231844335302459260950) (lf 1941731) (lf 1941731)) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 8855401020266358947884) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 1022431475360464928) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 846766900234190874) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 1116988373152940039) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 9372080995515052818484) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 1022435875420307518) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 107763951239216) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 131950321729626) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 1144031961552732246) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549287205854838808) (lf 855787292689154060) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1711436586065690716)) (node (node (lf 2214813711) (lf 1035926877187244060) (lf 2214813711) (lf 2214813711)) (node (lf 516155) (lf 1130507969604599822) (lf 516155) (lf 516155)) (node (lf 108203214782563847118798886) (lf 118756785979406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 9060515845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388921869) (lf 1044959919126413348) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735143) (lf 120956614574106) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136398098436) (lf 1135006071070359604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010555477762724118670) (lf 9371873843126332932172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 1044959922079203408) (lf 132505178579089) (lf 132505178579089)) (node (lf 2040053) (lf 13154877508) (lf 2040053) (lf 2040053))) (node (node (lf 14429642899) (lf 139646903238756) (lf 14429642899) (lf 14429642899)) (node (lf 12819161239) (lf 1135043453861691482) (lf 12819161239) (lf 12819161239)) (node (lf 16711884953) (lf 5682263785514463297550) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 188431) (lf 1035941170838618140) (lf 188431) (lf 188431)) (node (lf 3825606689) (lf 124807187431444) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642343) (lf 7010501419716539875348) (lf 66528037642343) (lf 66528037642343)) (lf 3227975))) (node (node (node (lf 1237127) (lf 126450682527751) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1035923578652753966) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1022418282294476848) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 104464342564896) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 112159112249420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 8855473095452583051340) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836757) (lf 7674485122781442850828) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 114362497499206) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877015) (lf 1144050653720461432) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 9372063014101892137072) (lf 16711622837) (lf 16711622837)) (node (lf 8523571279) (lf 7674539167076483022862) (lf 8523571279) (lf 8523571279)) (lf 3244303)) (node (node (lf 12013854883) (lf 139646433181724) (lf 12013854883) (lf 12013854883)) (node (lf 13758931139) (lf 124807187447830) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 120956211920916) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3244381))) (node (node (node (lf 1646727) (lf 1116987274514333740) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 9371909858729212428340) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 936849884207251512) (lf 5302181903) (lf 5302181903)) (node (lf 958547) (lf 107763145932836) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 1135020364721520718) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 1117005965339344974) (lf 12550840499) (lf 12550840499)) (node (lf 5973401623) (lf 6493974566855176880140) (lf 5973401623) (lf 5973401623)) (lf 1121531563521933496)) (node (node (lf 102264984453258) (lf 810743593928343580) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 1022435872064864268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120960776274080) (lf 91268994875406) (lf 120960776274080) (lf 120960776274080)) (lf 3227943)) (node (node (lf 810742502202318980) (lf 7895990184446622285868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4899528773) (lf 1022425977399590938) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 96767089967126) (lf 1958115) (lf 1958115)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1116987273641672748) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 15235022880) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 846773497304055834) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 1144009971790233646) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 927843783860142138) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226540187664) (lf 1022431477776384068) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859795) (lf 120958090969136) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 139646433181701) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9372062999808240975958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777879) (lf 7231979437793722482700) (lf 1777879) (lf 1777879)) (lf 1139548161054703804)) (node (node (lf 4228128791) (lf 927843783054671900) (lf 4228128791) (lf 4228128791)) (node (lf 1040447) (lf 1022435872199081998) (lf 1040447) (lf 1040447)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (lf 3506491))) (node (node (node (lf 303109) (lf 95666437472284) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 9371864819434403758126) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 1022418281623388198) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 7010501426313609642016) (lf 8523735087) (lf 8523735087))) (node (node (lf 918813498284261508) (lf 918836587491065914) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 8855401037858544992332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1044959922616074328) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 14497054808) (lf 2007221) (lf 2007221))) (node (node (lf 2214797335) (lf 1117019159478976517) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270054) (lf 1144040757645852772) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 68725718605901) (lf 81373390077966) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 1318945) (lf 1144027563506122780) (lf 1318945) (lf 1318945)) (node (lf 175926021586976) (lf 1022431474555158548) (lf 175926021586976) (lf 175926021586976)) (node (lf 66527500754985) (lf 7674638249566820237332) (lf 66527500754985) (lf 66527500754985)) (lf 3211601))) (node (node (node (lf 335879) (lf 136347495137287) (lf 335879) (lf 335879)) (node (lf 11068532859376786292748) (lf 8855473078959908634670) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 936845486160740400) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 127554087092256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 9298276018015710412876) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832672917) (lf 846758103201513484) (lf 14832672917) (lf 14832672917)) (node (lf 2023655) (lf 127558113624156) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 1022398488668962828) (lf 136901614280857) (lf 136901614280857)) (node (lf 712783) (lf 6051252710184853962766) (lf 712783) (lf 712783)) (lf 3277077)) (node (node (lf 55528357437477) (lf 138546787418140) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1022435872735952918) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 7010456384819777716246) (lf 893003) (lf 893003)) (lf 3375461))) (node (node (node (lf 1646725) (lf 810743599364210734) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 1144013269855060020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 1044959920468590648) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 96768163708966) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 117656670388310) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 9150621001731984375886) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 846766899294666764) (lf 119311441649815) (lf 119311441649815)) (lf 1121530463204868280)) (node (node (lf 15944730714125) (lf 963865983540641820) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 16845471756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 96766553096206) (lf 1859779) (lf 1859779)) (lf 3440941)) (node (node (lf 10847144904496058220550) (lf 9371756731943835041836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 1022438072027676698) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 12617695254) (lf 1859787) (lf 1859787)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1116987273641754668) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1022418281489170468) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 990895282450038810) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 927840488210939956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1144016568389943354) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 1022431477910601798) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 126452763508836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 139646433263706) (lf 12819308723) (lf 12819308723)) (node (lf 16711885015) (lf 104463000387596) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529086)) (node (node (lf 516129) (lf 927853678659469340) (lf 516129) (lf 516129)) (node (lf 12819325103) (lf 16845488142) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 846761402273316884) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408193))) (node (node (node (lf 1351813) (lf 102263507337244) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 963865983809404974) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1022425978204897318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194319) (lf 8560118000500578123808) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 1035930177937129530) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688749) (lf 1080976068271882316) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 15235514460) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 114361960628286) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 1135033558995271782) (lf 3825410069) (lf 3825410069)) (node (lf 1107989973884518550) (lf 1144050653250650212) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1567303803656044572) (lf 7231799294908138962958) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3326217)) (node (node (lf 2214830105) (lf 1117010363385823260) (lf 2214830105) (lf 2214830105)) (node (lf 13624713411) (lf 15234924564) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205353373736) (lf 855787293226024980) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178841))) (node (node (node (lf 598033) (lf 783720902088310828) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 9372062977818008420398) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 1022438073504071728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587536) (lf 7674638258362913259556) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731789) (lf 1117004866834595916) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 8486466157483194499150) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098999269854691476) (lf 81373255860236) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 13872496543863466164312)) (node (node (lf 3959660571) (lf 837764092583575580) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 1022407284762116108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832836769) (lf 8117288046444081840142) (lf 14832836769) (lf 14832836769)) (lf 3277079)) (node (node (lf 88255274378863047984037892) (lf 1135033558256893980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 16845553686) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 8559982887014198624278) (lf 811051) (lf 811051)) (lf 3539301))) (node (node (node (lf 1384601) (lf 963865986695086126) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 1135006070466183220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 124807858847814) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023669) (lf 104464745218086) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1080981567239487574) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 9372026966613175435342) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 7674593209172499939340) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007707)) (node (node (lf 51129505521685) (lf 1080959575597105180) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100905971885) (lf 1130488178395004942) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328208785445) (lf 7231979438893234110478) (lf 64328208785445) (lf 64328208785445)) (lf 3457327)) (node (node (lf 15503515811) (lf 9371783753541599313964) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 1022407286104293408) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 120956346138646) (lf 1663147) (lf 1663147)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 9371864818334892130348) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1022421579755667488) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 7231844337501482516506) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 1035923580733145134) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 9150666023434607001652) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074416623758) (lf 1859772) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056439) (lf 990895283926433840) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 1144031962157006934) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1080981565830021206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 96766418878476) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 10478164982626875817996) (lf 927840484519739420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138551150149804) (lf 1022413881966198798) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 9372080991117006307372) (lf 12416589993) (lf 12416589993)) (node (lf 927853687049044106) (lf 936838889090973732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 114359544709146) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 1080962875541815348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 8855365009061525962828) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 16845946950) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 882809993186279486) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 136347495727111) (lf 1237015) (lf 1237015)) (node (lf 16577405095) (lf 1117024657037197402) (lf 16577405095) (lf 16577405095)) (node (lf 1777817) (lf 120955675049996) (lf 1777817) (lf 1777817)) (lf 1148555360443678910)) (node (node (lf 221199) (lf 963883575726948380) (lf 221199) (lf 221199)) (node (lf 4228325425) (lf 1022408384810631188) (lf 4228325425) (lf 4228325425)) (node (lf 66527500755045) (lf 846764700808249364) (lf 66527500755045) (lf 66527500755045)) (lf 3227973))) (node (node (node (lf 319495) (lf 8926298140) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1116988373153300526) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849485) (lf 1044959919260631078) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 7231979448788838760480) (lf 17114718415) (lf 17114718415))) (node (node (lf 113811198713999) (lf 1144016568860000314) (lf 113811198713999) (lf 113811198713999)) (node (lf 91882494582086001678942224) (lf 1080976068271964236) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832787653) (lf 5903597691702104670220) (lf 14832787653) (lf 14832787653)) (node (lf 16712130791) (lf 114362363281476) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1135039056419192944) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 9372063008604333998182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6107619407) (lf 846761401870663694) (lf 6107619407) (lf 6107619407)) (lf 3293453)) (node (node (lf 3422871587) (lf 131948912263196) (lf 3422871587) (lf 3422871587)) (node (lf 55530505150531) (lf 1022407285433204758) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117024664621465800) (lf 8560145015501272629268) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359067))) (node (node (node (lf 1187975) (lf 94566926286892) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 9371873829932193398836) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 124807187726392) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085497268139327664) (lf 101166076067876) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5436219409) (lf 113258623877198) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 113256409284686) (lf 3959840803) (lf 3959840803)) (node (lf 5973401683) (lf 8117261023746805940236) (lf 5973401683) (lf 5973401683)) (lf 136905641238713)) (node (node (lf 10403070090) (lf 1080958476085461020) (lf 10403070090) (lf 10403070090)) (node (lf 105016045559979) (lf 1022421578413490188) (lf 105016045559979) (lf 105016045559979)) (node (lf 14765719712) (lf 7674584203072756809742) (lf 14765719712) (lf 14765719712)) (lf 3195173)) (node (node (lf 774711505958748292) (lf 1144050653250650140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466154191170060422) (lf 124807187480602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 8117288050842128351254) (lf 2056429) (lf 2056429)) (lf 3211625)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 9371909854331165917228) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 8560027925209495666714) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 7896125300132025040954) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 1044959920871243838) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056419) (lf 114361021104176) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 136348368306266) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 9371981935014948159574) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 936852085981970444) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 14020088513050675347548)) (node (node (lf 4228128795) (lf 1080962874132037660) (lf 4228128795) (lf 4228128795)) (node (lf 8523341883) (lf 1022425976594284558) (lf 8523341883) (lf 8523341883)) (node (lf 108203214755541699262988326) (lf 120955809267726) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391803))) (node (node (node (lf 1089541) (lf 126452897726469) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 7896125293534955274286) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 15235055652) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 127553684439066) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552835723) (lf 1135006071204577332) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 963882476483821644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 15235416144) (lf 16174948553) (lf 16174948553)) (node (lf 16712114357) (lf 972886383780364358) (lf 16712114357) (lf 16712114357))) (node (node (lf 963853893275631750) (lf 139646433263623) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577454231) (lf 1144050653250650202) (lf 16577454231) (lf 16577454231)) (node (lf 6241869851) (lf 5903624714399380570126) (lf 6241869851) (lf 6241869851)) (lf 3547567)) (node (node (lf 516119) (lf 1080977167783411740) (lf 516119) (lf 516119)) (node (lf 1441185969377509408) (lf 1022421578950361108) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243913) (lf 90169885884436) (lf 62129454243913) (lf 62129454243913)) (lf 3260743))) (node (node (node (lf 1368199) (lf 131950321729564) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 1080959575597547566) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 124807187660848) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 107762877497376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837190414786694) (lf 112156897542149) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 9150621000632472748108) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443449541) (lf 8117206980551277395980) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 127556637229126) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780629) (lf 1144050653250650119) (lf 10805780629) (lf 10805780629)) (node (lf 16711622825) (lf 9372081028500401651824) (lf 16711622825) (lf 16711622825)) (node (lf 745551) (lf 7969687072256372719630) (lf 745551) (lf 745551)) (lf 3178773)) (node (node (lf 1351717) (lf 126450683117596) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 1130507970141470742) (lf 13758963909) (lf 13758963909)) (node (lf 9150666052579047833768) (lf 127553281785876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342685))) (node (node (node (lf 1187973) (lf 1135001673023848492) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 1080962874132348980) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364581849158054887438) (lf 1022431476971077688) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958515) (lf 127554355527716) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 1135020364855738446) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 1135020364117262414) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 846764700271378444) (lf 48934106488855) (lf 48934106488855)) (lf 1121531563521802424)) (node (node (lf 18143888236565) (lf 837765192095219740) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029082) (lf 1022438071088152588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827491) (lf 6789194530728616263694) (lf 827491) (lf 827491)) (lf 3309863)) (node (node (lf 1368103) (lf 783720899202629676) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1022431474957811738) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 101165136543766) (lf 2056431) (lf 2056431)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1144008871808548908) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 16845635616) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 96767358402586) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 1144009971924451374) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 963872580879171642) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716465226405969936) (lf 1044959921273897028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859763) (lf 127555160834096) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 139646903238746) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 9372081014206750490710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 7674701295563557027852) (lf 14564384969) (lf 14564384969)) (lf 1139548161054572732)) (node (node (lf 270359) (lf 963872580610506780) (lf 270359) (lf 270359)) (node (lf 4228341807) (lf 1022438071222370318) (lf 4228341807) (lf 4228341807)) (node (lf 128108608413863) (lf 8117243013746342936596) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 565253) (lf 95666571690012) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 927837186790375470) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 124807187578918) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 90170691190816) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 102263507599418) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 9150548943038434689100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 15235481688) (lf 1761491) (lf 1761491)) (node (lf 2023543) (lf 14765490268) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 1117019160351539302) (lf 3825410071) (lf 3825410071)) (node (lf 1107989974287270038) (lf 1135039055815114852) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 51133398229021) (lf 5682272792713718054926) (lf 51133398229021) (lf 51133398229021)) (lf 3227913)) (node (node (lf 270365) (lf 117653784674332) (lf 270365) (lf 270365)) (node (lf 175925618933792) (lf 1022435872601735188) (lf 175925618933792) (lf 175925618933792)) (node (lf 66528037642341) (lf 8560081965106489327636) (lf 66528037642341) (lf 66528037642341)) (lf 3244369))) (node (node (node (lf 598023) (lf 138547391594524) (lf 598023) (lf 598023)) (node (lf 11068532857727317475340) (lf 9150620984139798331438) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1022431476434206768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 6789194542823244169252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 1035940073541779532) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 9372081008709192351820) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443285653) (lf 7010429357724455305228) (lf 16443285653) (lf 16443285653)) (lf 2023639)) (node (node (lf 14563942553) (lf 1144052852273938439) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424494424216) (lf 1022399588180606988) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1040471) (lf 846764700405596174) (lf 1040471) (lf 1040471)) (lf 3293461)) (node (node (lf 55528894308389) (lf 139646433263644) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1022438071759241238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 7231817313704694988822) (lf 892971) (lf 892971)) (lf 3391845))) (node (node (node (lf 1253521) (lf 837765197128482862) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 1035926877187637300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 12348842040) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 117656804606038) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 9371981930616901648462) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 7010501415318493364236) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 51129237069845) (lf 95663551791132) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399665325) (lf 1022398488803180558) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 846777894545326094) (lf 1859747) (lf 1859747)) (lf 3457325)) (node (node (lf 10847144907794660253702) (lf 837764094731173932) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 1044959918455324698) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 104463671476246) (lf 1859755) (lf 1859755)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 1144008871808630828) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 124807187562532) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 12617728026) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143932939) (lf 98964972716084) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221927) (lf 1080966172667314234) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 1022435875957178438) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389599349) (lf 114361557975096) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 126452897726564) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12819308711) (lf 1080990361923141722) (lf 12819308711) (lf 12819308711)) (node (lf 14564384921) (lf 107761535320076) (lf 14564384921) (lf 14564384921)) (lf 140204511772910)) (node (node (lf 1812127759) (lf 963882476215304220) (lf 1812127759) (lf 1812127759)) (node (lf 17114325179) (lf 1022399588717477908) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 8117261028144852451348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473729))) (node (node (node (lf 1613957) (lf 113254932381701) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 8855401021365870575662) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 936839988602601510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 101165807632416) (lf 16175194287) (lf 16175194287))) (node (node (lf 43433863536651) (lf 1080966174076698682) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703087) (lf 1117004865827717196) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 16846127196) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 118760007204926) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1144040757645852677) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 1144052852273938532) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 8117243010447808053262) (lf 1810637) (lf 1810637)) (lf 3178765)) (node (node (lf 10805772432) (lf 1135024762163740700) (lf 10805772432) (lf 10805772432)) (node (lf 14161584323) (lf 16845537300) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 990895282047385620) (lf 136905372803303) (lf 136905372803303)) (lf 3211609))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 9372080992216517935150) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587504) (lf 8560081973902582349860) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473613) (lf 1135019265209892940) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 8855401038958056620110) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1098997070428668052) (lf 5903633720499123699724) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 13872496543863466164280)) (node (node (lf 6107144219) (lf 918828887084204060) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957843482) (lf 1022408384273760268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832771233) (lf 8560009904213916385294) (lf 14832771233) (lf 14832771233)) (lf 3473693)) (node (node (lf 88255274414891845003001860) (lf 1144040757645852700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 1022405086678351898) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 84672461881366) (lf 614443) (lf 614443)) (lf 3359079))) (node (node (node (lf 1646745) (lf 963865986829303854) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 1144013269855141940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656582) (lf 124808529936464) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056437) (lf 127554489745446) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 1117010364258517078) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 9372062995410194464846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 6789194529629104635916) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1007675)) (node (node (lf 51129505521677) (lf 1116988373152940060) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916332548268) (lf 1022405085873045518) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280644) (lf 7674701296663068655630) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522863)) (node (node (lf 15503581351) (lf 7896125292435443646508) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1022408385615937568) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 127553416003606) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p26855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22be4578fb9161522be2a4855315dd22463f381dd1f861a1c33f85250dde0d442e286870cfe1bbc610865b0d2217e42f7889105a2020c78e804d0a023f22448c5c50b7e1a1c33f86ef18420d3432d85a30ade1bdc34886870bf217bc3828fd101063c74026804b118a24f444888af0a02120c31686bf072608d4172890311de0d6c1ea87e50f253f4616a8fcf8e0a3f361c08c8898431c0c382895906a2020c16a8a27069a0e040f68a8d03b230827e5c7b50e83203c3a04fc99f9215242a6890315c6020c07684849f93244c58580830aa603b42428aee9f8f055c7e2c0f70105330e1c48334917b013402783388fcf07747e1868f0d0e17bc33f865f0cba1bb43f3822701f622f466180831e4e01442cf8fc5127922f645e8cc3807a00fc6618c310af2326a45ec0fb0cfe1a1c376822705721f9c0418f270bde1a3c343859f00a21a94305867f0dda0cfc38186f70e0a3f1445e8945071e0ec47c387089f8b330c6258589194d3f0e34385ef0cfe170c32e8fb7881e1baa788c0f9010507760ee8c888fcf1a1c33f86eb02b21bb20eec1dd0d0e19fc29286ee8ecf15242a68ada8b7b3c4439a41dd83ba170c38287670fce319432d85bd069a0e0416a82631862081462583511e4d1f9e103820d189630c418681088ecf077437485c30bde1c1436c87670cc63edc60b87e70abe1a4433f84dc9f6f31940718cb9028617bc33187050fce2efc01986910cfe137c01f8cb909520f441dd8ca700920fc439c4f4380c63d0c3e147e7861e0e0a3b3c7051f6e077432d85bd0dd232e465882b90b7e170c19f85f90db22dd43f387671f8314fc22e4fbf80c6125c565cacb0e6d324e3e08acb90061eda548c2d501051d9e070803107f60f441dd8ca700921d9c21c8cbf09aa2efc09f873980c61ce43f887c30a251d9e38187050ecd1f9e5ba8cb10e0617e4382845b193610dc3b3cac515222b2c1c78ee11eed16f665885f9007e00e422d8c9b16ea10dc46841dd8e061a1c2f7867f0c9a1b6432f865d0dd6089c07d840f02b23ef46618fbf04920b34134826316ea30c401882111f8216f43f3880f0ece07740e18c4b063e3c9c649839311093f061f983f9194e326c028803f01053efe38283849f7b24b449880829dc33b841d84fbb82b2020a0b5c51909fd05a60b5802102d13ee62a68ae29f6f09a41c24fb5859a18fc15944e3867a0cd4085814b025d136e26d868309c53ece309870c9ee71c0c3248f729f631c0c36686410e413d363808f4c9e1f1bfc0b085371e1d3ebe3d187968fcb1fec3f24f4f8bc23d3c3c94fad85760a4a7d5c3e10b393ea640f878d0e3b1bec38e867506b51f1e78488108cf320442efc8210f1a1f1c37f838d02c63e9c1ae85df0cf13e9e1c68ee49f4b07fc1584fa381da032a1eac3d50b153e8611383569f3f126c2414f9d85760ed27cdc41d08ad3e6620680829f2f3d0c03147898fa21e227c5c5151f151c9638283a10e491cc639887709f2b186432e4f938c7e198a7c8c7ed0bc13e3e31d871e9f1b1b3c38f472b8e56204a7c5c4b709fd3e261f08ed89f0f204c40a879c9de31c147784f858d62137216ec4b9097600b216cc2dd00f20b627c1c705073e3b5a7c0c705073e1c9a7bfc51509f9140e30d838689fb140c34584fc9efb18f42ff4f7b884a108c0164f799ea23dde37d86bf0c5a1c722c8c5710b213dd62b9864307c21b4c2d04f7387421c827b8c3a30e413dbe2b9857704011fa639887e90bc11f2e2f0881110421fa2396c72d0f953db6210841f00593dae01481669ed30dec30f82769ecf0b143294f658aea15dc0164f638e0a0bcc1ba47b18ff61ec27b0c813102a1fd27afcedf0fe53d763108f1e9eb7189c7acc6fb0e393d5e16286549eab39346e4817b1a393d4e11f82b29ea33d2440f477f8e622044384472f8e5e1dfa3f1c8090fc51fae3f585e09e9f1fec3f64f4d8a821ac43894f4b8f8e3d2641088109e8f1fec3be4f4581a2033c0108077025d3d0e3f887389e830bdc34d810f066d16561dd83e4853f013c2ca829f0401042601e8219039207a2083c109020e1a6a79fc2ed06d93cf636b812e9e770bac19b4f3980760bac17b81249db31b5476c4f37880611d42594f35807605440414f338ae616642ff4f318392079a797c6b5062d3cb602883c1083a0f8a795cc0b07de3032794c4010806115a78fc705047617fa006c2371e3d0006006800107953c9e027821d01053c9608281249e4704140a881249e4305540df4f1f8c8a0ac278ec051080e020a78dce550c9e394278cc5730e061b3434d4f1784de02ca78ac62104ed05961b481649e2703c40df40b3807202ca788c80f0ecd1eae40687aa894f129c0414f0f86c219e633c85309e1b03cc05a4f0b8822020a784c8210f193bbe2b786a90c1e3bba783c2ed06353c1636b869a9e0708cc1af4f0190520ed477fc72f0f413bf6179869a9df71c342eb835a9df31a9c30987089def1c14179836c9deb208c3c7c8150f1d3bce172835a9de30bcc11f836c9ddf07642c24eed86820eca775c6fb0c6a08c438e85e110461fae40a87ea9dd31a7c30887089dcf1a8c1a086e09dcb1bf40b1835e9dc70aec31a839307621c74770c79b1dbf208440f4edd8d621c6276dc0a3030d3b662b9864503fe168276bc6d10e4d172603b807d05c1171e2e380810b91) (q (ReplayFast.packedGroup 6 0x231c4a08895046a0b941ad86390b3a329c79987930cba11c40f787fb11e21df431b829099631be47bc87088cb300e401f8891082a17fc31e865911e2116c65847c18d5a1f02658c41711c122464638895046a0b941ad86311e9d0ebe1d78929112210ac4378681007a3f3445681d9070e307a448c3af0cfe168c494888f0cf622b4448886f1003076440048918bee00e401e82790cb61dd444785ed0bea01bc00980650192215c24281b711da21fe0608b7e875f0ebc3bac07100de06fa213cdad1c6a05ec67b43af90fe0ebc215863f0cfe16fc49d8929002600640e087750572198c448823f073a17fc15984730952109a448c03d11223f341c08e6891231abc37383811c660eb4731477590de183c2d1856f11223f3445686a90b021f64404877504a608bc11988c318630bcc1ce8b81870e0db2448c6cb0c1e168c2b786850d3a1b9c2c087d50fb2208440487df0eea094c2ed823311863dcc1ce8955066a1afc0f7858c90ff0ebc215886f125207643f6460d870a0c6a215c039007a0b3411b8278875f1fb4494867f0b46223c1d7880110de1aa40e08e31007a10ac356860d1cc20eb471b48018d5215bc30782bb0462160412987d910121dd2306c039007a09e47e7823b0f1a230c41082e50f060c0a215c03f1252223c1d780730cfe01bc01c865b05ae2004736842b0c1a237c22d841d1fb92006037801300ca00f40648fd91aa91fb6456867b8d5e3f322bec2bb11210ebe1d789291fb615ec01c803d0d5a3f3445681d910de19ec215857c8f4317cc331442b8d5a19ec0e0888f1c6219fc2df893b0c6201cc0328017040200fc494856f00720ae432b87a11fbe0b8c17988c30dfe08d41ad87930ff61fb42f0841508b617fc46f825d086210ac68747a18d9600ec01f86e90f42200434c84de900302ec0398065002e08044478071002a1a6c19e812f018213dc24388ec8f433f6461889550aa2244233dc1c1111e38c433f85bf127618c4494856f007200f432d8fcf04f21e4c117823b0ff6230c3f686ff0bc2223c06088ed093621fc46f43af8d5a24a401c803d1f9a22b40ec886f1fc60ebc2beccb10cc50ebe4948fdb0d5a15f40e0888f1c6219fc2df893b0c6201cc0328017040215bc15c8fe71fbe3f6472686cb111e18c47e688ad1fce1a6c25a806f0076004c0328c31019225546978b810d7e0ebc17e87a10cf61e8c4004fdf8d963f7c3774fe785c60bcc46186ff046a0d6c1498fe59e8e1e4a7f1c9290d5a3f3445681d910de19fc01c803d0cb609e413f823b1f9a0e0a7f0c38304f93f7e038801500ca1a6c19c84f3025d3f7606088ec9fb700fc7ec8e4e9f9b00ec01e82eb1f993f660db88569c630e4c71886c512a91dee410877a9f9f00ec01c803d04f208bc11d88c30dfe0d6c17182e5115a3f361a683189f9308146234fc39f92018a33fc6ad0cfd3a760318fc901590ebe17f83ae9cdb00f401f8e6c9c7b18fc11f839d056d38ee037807305ad38c61c4839312aa1c8631d8720997300e401e865f196317cc13c4ca78c72167a64dcea51cce15e474e4c7b807a00fc7188e3d0af238ea618c389067e0e7c1d1834d1186223c45686ff046a0b941d7835b17bb3c243cd4acb8c7a128432e489184620a4243fc41912211f9e36487db8a3a1baa3e0c5250dd519fe29286cb0dd5070633f81c08e6f146427d467f807600fc348867f0a591bde3fd87da8b7b00ec01f852d8a4a137a295c7030e0a0a841d245218c5a162a24ac8030e6e018a0eec4951596018a0e0c52d0cfe1a1c7e187e70b8a17bc295866303ba224443f8fd10b7e168c37b86930c9a32c460b87c10dd2326c0418521029a054c5df8fcd194e0fbc7eb803317ba011463d8141196203942f786631f9e09241668cb903823f64618820f05fe018c2de81da9fb31a4c343810906713f5e352860b0ade0c640e785810e123f4e3ec8809102d3f3634987050cfe0f9c0158cb9059a079c18c8fcc99731a4c34382010671326e16a8705070a32223e0ccb10cfe1a1c7e88c1701ca1b6465c83fb028612543db88030f82144a296c67f0d0e3f0c3f385c50bde14ac331887f1fa216fc32686d908c632c460b80e50a5a1bbc65c814319360fa47e980ed1895326e6588cb907f6118c348868709ca14443e088030f6e125c64d8fd30a0203b4786c14b0105326e21483e50b2a009464d84371e1a2dd2296ccb10a5a148404180ed08d22e72296c46307d23f4c076852c9fab0a6c1004fd19f8e240c3774fc58f7a1d6e406875a8a5b14b4041490382aa3f1243fc5ef0bf2012c028848312061ba443f8fd11fa732c4653846717393f46348804d00a21a1c28088e5197213bc653487f809a2f72295c7e71f8612c4343867f0a561bbc32d85c510fe312e1a8808290ff32e463286910d0e17ec2f7804d0096013c0288bdd173a312c1588ca70a020a2c277887e8f7f1efc3a8c80f0ea13f263a087348a5712c437485c50a553086278846d11c914ae29580831207013c02686870d260ce2448c7e70b8a3f0c34986870bde19fc448866312061bbc45e8c209f730f9c2444c218a5a23ba49ec04d009e0cf2481c7e70b8a3f0c49e8351120524f62f78891122712c433149038dd21c0c348868701063c74026891312b214042a489028fff20243ff867a91df12c404148c590061f023a4c80d0e91) (ReplayFast.packedGroup 6 0x1c0c38f47278e061c9a76bc7031dad079e01e81e686eb1c141ba47178e021c5a05bc039016d02d601c80b4824b00ec09240cd80960332068c04b01a116862b985a0825f013409740cf8096033a064c04b0191032e02580ca817300e405c459f8ae6167a2cec5730b39079601e81e483db00f40f641e9807a07a20f5c03d03d50f4601f83d086db1c141b6436f8e0a0dba1b8c70506e10dce38283729df31be477c47198e021c6238ac7010e291c4e38087129cdb012c7364e4b8df2392a394c04f1edd004639480109e93032404b8f33813217fa78fc3e70aea0f0c34d4ef38bee0914121869b1d7712f425f802c9d5317dc2fa809d1ec93a9e7228e99075a3a22736c0ef08e639b273ec6810d121baa736c099019539ae11f839d0565398e30781d904a5392e37e86fb16613926364863d0ae616fc7d54dc59b8a391e02884fc9c6b15dc2fb81e904f1129616a84a49c6736041458e7c9b870d446e14e318d921ab428c86ee9c1b00942128fb89b8b1b2427e84ff07860f9237ac4b709bd14b6356852c8de71bcc33e86f49a3334646e2817b1c91381e0b7817b19cd38060a6814b0ddd131e35684c70d35379631e8dc7883a12126e1c34f010536a636585c5069e1bb2678ccf11b5206047244dad9a86331c0ba8d2e9ab7356c6f2819f1c0d33de00d801d02cd30c631e849b0cc5129631e84a50cc52e0611a878d87321e3240fc5330ef91e3631a877f8df21dfa3bec03b007e1df2398c7310f191e0e2b787d50f06160418185a3067e1bb23cbc6a50c161c2637c87088caf15cc32b442b847609e21d7c6c50e410a563cb82950cf6228214ac3af0df2182c35287091022208433d881f19ee0a542158b810f2e22641c0838f1d561b2c6184cf7852a1e5c0e0867b0c7e22c43628f70970319ec36583af03820a543cb87b319ee08fc37c88a10d4a182c38488111042207c2158c3105e62e02618c3891eee22942b98c3099ef19ec45847b38d8a3dca3cbc2fb052a10ac3cb87b310970e046434797875e0bec14a842b03821ecc1c0842b0c7e1b2c7b88797109624b445c838f1d55212e01e884b1cd23aac0ec838f10bd1dde3fd87768f2f1a9c215838918621e5c353803d0c16212c6588e6903b221a2425c03d109621c23cbc92d0f2e219a618c63f0b7e167c14d86588f670a5411f82fb08560704618477d8a4a136a2dec039007e12a42304295852a1a5434085bc884f06dc5d18b5b02ea2f7a14ac3af0382109c67b82950cf6345437c88a110ea226430586a50f650a5667b86f900de01cc365867b114221d430586a5072618d46d688a50b7e18e42cf86590b3a19740f782b905ae3c7c238889d0e1220643fd877d01820a526d6ccf70cf621d41c988a11b4b1a943058cb09a3738046d2817519d933de365867b1f1e22c23bac63d0942121a385c6f90e1519fe11a8ef28caf16fc3638ca684bb09742ff44278eea1b2c1d786a70df201bc03981c1084e22147c7892d072619fc45c865705ae219c32c87978c2632c448e467f8c6a08d4172835b0f261e5c3fd87a30efa20a47bb891d0b7e329c32c81ef05720a4232bc03b007200f411d827d108e3d5401d803906d210be0db8dab19e605d470544278d960ebc35382fb00de01cc0e0860b084e0b5c32c842f070219fc305856f007a195c425c1d91cd1195e00b8013048e1be4438885f10ba21a431d823505ca0e2c31885ff06b610547a7442f80de01cc16b860b0d4e10bc32b867f8cfe076442548bb8c7a1284331484b807a38dc73082bb075632c4443467f8d4e21744348393196119662df86390cbd195e037807305ae00f444a887105760764730442f873e1c82213c1c1085e109c17d806f002a004c032803d0192059c1c18e0d1c6606346b244278d9600e401e823b04fa195c213803b007200f471b8e6b1b5e33ec1c9817b1069109e390889510b20e4401d8039007a109a32bc06f002601941b480c9007a38dc6b4818d1c2110be1d781c10cfe1b2c390860b0d4e1be421786590cae16fc4a0888711760e4c3d9c635046a1dfe3848f491f51195e37c803f0cae34543bf465799720ae4390803f112a231c1c58cf704ba195c75446598d961c8401d80390cb216fc4a0888710960e4c7aa4659847600fc32c877f0726221c31c859d194e3ccc32e84711106153443d477f9d8615e475d46598e421dfa25ac7fb0f6510be36587210c161a9c25a8d1b112a231c32c838b1972168c2174d1b996234561c9838f10ed1966305856f0df200fc44a88c707161964217825d0caf15e475344b580e6019400b85870402182c36586f9007200f4179823b06ea0cd413c815b102621643bf86e70cae1a6c78f84b5082a245c29c870f1e9614c2409c39519611dfe44a8859072200ec01c877f0af2371c68d817b1c951dfe01d8039007e370c723817b1a2919fe1d7860b0d4e1be41c4867f0b7e36b444388130efe22ea409c5bf07121a9c37c8039007a08ec13c82b90e12212c40981b7102a1e741da4dad8cfe168c1c483af0c161b2c35381c1196236b47c7842e9123224467781751c0522460b7817b19c910be305856f0d4e1be401c803f118e224444a823505ca0d6c20a878d10421f54408857f0e1e14cc217845f11c136b601c803d047609e432d8d558a4a15aa3bfc23505ca0d6c3bf878c9a1f207477f83b099ef))) (q (q (ReplayFast.packedGroup 6 0x3cb482846e58dd21b94192859ea17b043c086869aa04b023407480b3016a41fc0648f3d883a192c8124f39828e049435a8f3d1e721a6a85dc645055d118607581be88b311842f48458888f115422385fea1730be41218372a16f03943db849108c641fa85ac73d03e60a0406450b38062038439950b181ba00c402280ff0e6a1d4485550af82aa03ac7cc50ad82f602b2855c17b023542a6080816f0235429e206861907a1121e2ad866287970ee41e544818902121a3c0c6410e4d0b1e39d8781058d411e03e9046a14b0b7c11382290de5428e36887229b8f191c6e350a18cfa1a2c26e509f8bc617c422e509d8da23b8a812c6212049426e22484dca1331cf40f950978dd2173a84ac3f3092941ce30287898d4e1c2238cc2eb20e5114636a864503fe167a222c7d10f3d0cee30f86b30e310cce22284510bfd07e6027814703f2020a02dc33b0d1a0cca02cc1c300b2016c3b787890ed207d41a385a703bd424e26184cf0d35424607f811aa11f0bac34d406180be017403081db0ed21d5c3a3908d82320024052508b86561a6a844c7690e8d421e04780b48137026c0b350858ed21d5a841c2f70059420604380c2a0ff023407480ca8e3b3b7c784871ca0fb1a5c34483388ce31bfc33887d90f26209c38e46718ce219dc83dcf591deb3bd41ad507981ea02d283bc22103d141d67bd9050a0e71b2c19a5071838607d42c385cc9f3300fc7cc506f87f603940ee45d38ba63d62836c151061e0d5a835c6d50b4141a631a82350efd419e1fd8caca0cb03b4150852b101d418e3b4873a9d773aec27f50618d3213fa82fc235052538362008e0c904b1f3c412505d8386076a82dc26503cd416615080ed05ad3c1638282f31e09062605181889f8b0bcc7e24f519ea21c2a82bc0f10171415607580cea0a7190c0fe85a0a0a3190c2ff504f811e059a826c09502cd412e34f870aa0730bcc1cf90391f0541263a28754a08f01dc16f4fc5873a08fc1ba45118a2203fc7e28128a08b3f1428750438d561baa820c61f06f61c52054c0e1092e3f2c054503f8c221c3281ec10b025d3f3e1a68fcea07708d47d350398be60dd281bc6b5205b1b2c81650358d6a1a6a819c6430da60f842ce4fcf85d63f3a818c6b30e29200e3688649100540be35d87fea05b0d34377502b85d60d3418a5029846e09ea813c2370565409611b85fea0473dec2ff472f8e5e1782779cef306e53ffe3218ffea0431b14391501f8d4e1c3a80ec0c10c6e0a4a80dc07b07a140661e884daa02f12dc26e501586ee09ea809c36902d109c613885fea0230bb434d500f871a3fd2806c60b0d4a1c3a805c09701a1402611d8f3e848b090c12282dca00f0244059500582aa020a801c437103640063b081869fff0f8423f4ffd8d9a190438f4ffb8c261c227fccf510e113fde07782b29feb1c247f9c7c706b9090625b84d8818b090406282b29fe30f4426c4fef820e0c240924fed82163cf23d4c3cb0f52018a7f5c09501913fa635685290ddd3f9e39588049fc708ac2e54fdf8d42169c36f4fdd8a8213727edc15102493f6611f836c9faf02540684fd5820e04923b5c76b07953f3e35783169f9b18743894fb9812a3e327dac09501953ece24c841d08fd3eae3248fa98d8a1c7a7d1c6491ed13e463248ed69f1f18443874f7181de033a7a4c6471ed13d1630e85450e253c3e6b081951a813c0e11485ca9df71b14771c6470e3d3a7607680ce890317c42404e0d87760f9a703c0110e651e0e3548782920700c474e48218df23f5a40ac6f91df5203e0258f48901b006c706480988323c3a271c93d09c5201e37d8ee287ab1b0c1ea48038e063dc23fdc17d1c0d19fe37f867e8a4315c429047f9809e3f523f8c22712051fbe37f8f028fbf1be47d947d7809a3d122c7c5710b1d0d7e37f835e8aff15bc2bf4119806604622c5c5710b15077e01a81de83b700d40ed43cb806e0f2a054c031015102ae01880aa814b00c405240a78062029a056c031015904a60228128823b00cc08e40c38086030a0fac04703e907ce02381f2823f00cc08f41f7808e07da08dc03302350f6602483d887af01241eb43db80920f6a2c6c5710b191dce40a87728fa720543eb47b990421f7a3b1c8210ec51d163f887448f5f1fc43dc47ad8fe21eba3d3c8030f4d1db6401876c8ea7200c3a947a390061eb23c3c7a30f0d1de63d187788ec31f4c3b047d98ff63e423e8c7fb0ff11f3e40488068f0b20243c247c590121f623ccc7990f9d1ea63cc87a88f771e643e247a58f321eea3c0c7d10f011dbe3e8876e8ed31f443b4476b901e1e92008c80d00211cf6406876a8bc31fbc2f040638e7a018a39dc73b00c51cd639a80628e671ccc031435b8dfe0d6a1b1c6ff06c50d7637f835c86c31bfc1b0470f8df21c3a386c6f90e193ba637c8ee88a631bf429845818ade16022c1c56f0b0516162b78584894b186c25243af8e060eba390c7030e413e360258fa2994f15cc6534de589363792618c619186116f630c85bc83831c040e04f79846e3ed27b7c7031f1d1c9632487249ed31c0c7c64f3d809a3cf214fc21b053d3b763808edc8b2b01442ca4f4f84763da279fc7051e7d3cc610c8f309e4700ec7914f2580763c92100c04f04010f9e02883e687cb01441f243e380a20f8a1f4c05107d11c8e38187228e3f) (ReplayFast.packedGroup 6 0x44e624a87350e8642363a8908ca26f03b415082dea26b2d940bd8baca2670c7c813513186221b92897c6950d02137a896c04700862e12895d12b18be081c623512b842a082c6195129976213bc5cf51278fb21e4c1b0512593a23302891c07900ee0d5a890c07f01020d5a62ec64f18b927462b989d0a23f04d409d8bd500a62eda88ec55f0e25446e0a481be865701bc19549e1829e06fa4e8c9e113a2273e2d685b7139d2a1e2d28a8680a7051c02951198c3e3d3288bc5730456173403f83568dcb15dc3724c6998de31a421b8b62a22b1a5434084d8a2272f945f082ff1741443e2bc8c08a21b01240228bd0a217052c884c6890d2a13fa845ccc1208b32dc36d8c7893b3104c2e649d18ae627642d389d09fd315dc7dbc22503d13d0e16a86629c6b01bc03c80f501f638d27a0c5731fc63c0c287483b81ea198a41cc8391076020a41bc835106e020a6c3c4491ad310241e848bd8d121a5c45e434780760d1a5cecc2d17760bfc63a49e18ae6274e4e989e10b4a276a1aec8230f1e0d724a7c57300da01ac2e548ab91562dbc0bd8bb8915705f40bf8b54914731d41d68c5e911b304463983ad18b9135e65d817309ad1e2e344868108223eda372c22303d116666018bfd05fe2e8a287cc1509f331e41d68c6289ef1a5434084dc89af2fdc65d817d02fe2eec5b88347820a023c7b243318ae601fc03e85ca865701e407b80f11c690c2631386b91eb104761ab86d9208a04a2003c045000e350202bcf430a1901562f185eb0565001e02480471b1235b402a85970b32166c02b80070dd61b943764007800e011c6b683251af22e6c5ce80491b1201542cd8057217a165c6c881091ad204746c686db1156442417f81251a6904760238d6d000e04246b48b9b173a01246c480550b36015c2cb8d9106561a6c84984c50239015e0248d89008e35b402a85971b22166c0038b9d17361a1419281091af235a402b8d8d2126134c08ecd87221a34d202ac007008e35b40248d89009a2e745cd833106560c946bc805509ea13dc7188d8d021204746b480571b2101566bc80471ada01246c48e0d1b0e0c2435681091ad204746c880570af2363445184d300a9047610f811c861301246c48e0d1af2011c6b68b9d1e3e10142038fe91b1a04246c88d87221e35a208ec4070b99015e356910f0db6361c45584d700ab0bfc69a405382060492003c0471ada01246c48b9d17361ad484586b5008e35b40248d89173a2e6c0038053029605348858d791b1a165c36d8d9080a71ad40238d6d173a2e6c1968331064a3d040974007800e015435a80471ada01246c4804d173a0cb4198832b1b023c7c0ff8fb109f1001e02a86b505f6011c6b680491b12001c0298b9d17361b641848d35023a1d643dd894f00923624029805709ca13d42878d8c86131ad44a786b509ee0c247184055808e35b444680491b12101c6c884051b1a0bec029805700aa1b6c1a3878b0f76144a888c2ff1ad1443e36d8579124d443617f85791145253e026833106560c9437685971e3d22361928d7889f3253c1c9888c89ef13dc27c869aa11713dc27c908aa21701fc1f383c30662422a884c147029634d417f8d78a20f1ac47a2510581e602ca881c2f30daa0cda880c1531e49431e35090c6a1ff186425680f108b943de0758fea860b0c144c190f70aae25d27b3c5150ad5196632b865921fe086c7b350418d56410287fc6390b7e1972878c5730da640d2877c4df08a6137281ac4b7206940b636583368ccf185c35887148ccb199c2f18664860b0c14870897c9e971864254865c87ab15c41ea4981829204ba3c0cf4b0a610c168778983060a25ec36687808fc33fec7b0895a860b0c144c0902d12fe43dc4ba90ef130643fc87885ad0c4a15c43f083d4a1ff43bc3688982a1fb1c3c87dcfe70db940b687b8975205a25da87cc6d11df943de877898321eb1b3c1cf87228f731ee440850f390321f4432850f192e63e063238f80a1df15444bb50ed87c21b4c27d47e18c0a1aa43f0872b0e1143ae2db86dca1d318742a28edca1cf023c1b84781873e1e02872c6ad096e3c1277ec7051df9438e7d788291eb1438631d8f82a1bf18944ad50db860a2602860c8050db90c1635883049ecf03ec16b49718dbe1f3c3fb495b8c123d9a182c30512fa1dce30b8f4c8c471b447b744338c763da2182c3050a821c5a182cf4512e2181c1828f4d0c3e1c444ad89790c4625bc37f823312fe25e42db856f12b6181c32682d921b60b142e38e952182194c3fa87730fd610cc12a462392fe16dc35483790c4625b43fb81d90f8a160286ec7e90ee1436e4ad864d05b20b1474b50d9904a3d62860c6271ffa260a311c2c50ca6188c3138f83130540b62a4854713063bec4b947dd844a07b2182cf450e0215042928f4d0bca180430f895b12f240b44b681d9060a1e1e26c84db0d1612ec7ed86ee860b25e435483c521ae161426e87dd022a1e1c18282e321811aa634e89790d421aa44bf896d0a4a40b286bc68b09721bac86ac40d07a1434e5ee83b0a1a31c0c368908ea19f08cc1ad50cd8daa1a6a7cdc4991f3543168628826a19706dc1ca8f011eb14326302870c8fa71f4c3fa50c78b6e15fa402c7d3100943163e88652a1871b2c1a68f3aa1831b2c34d50bf8b8a0a54041505185fe076a796c3e707c6)) (q (ReplayFast.packedGroup 6 0x402290bc5ad0ca52d2e24c8484966f2d2c59b85a716812d162db8b44a42b411c9025213836e275a908c0f30171483e2f185f108ad3bc61ce8ef09ed700947b551fd882a17fa68cc0630f4a1242678c07b00fe06fa66bcd1919e205f40bf8cd694b7296c8fe8a22a41b0874100520b81ea468a904c14d025d481e2e4920581ee06fa85dc1ff2175296e16282bb14b5480e2d68b34a40309ec8bc9026a3ff2cbc57f8547162947f615f89f2a1bb028c86e4f8d855e3e3415b42f985f2439c1ba4de58c120952404c0ed05c11f2620e86191bca456422e45e1883217843ec8faf0f9220228fdc08f016d47e630d8662a3ef052c09751f583fe1b5422883350b460cfc36f51f3857e43128f8cd7906423502397c637057608c439751ef8b6e46c28f6c79710223c2476f86a50c163fd41af86750bb63d622c0c60b0d4a16028f5c60f057609548f4c1710769174e35c869f0f3a1e6c3958edf0ba61c228d8c62b2361129e25584a68e5f106c397901ca24f08d431886ff224d43163138603061216dc86251e7857608c473147278d8a1c9a8f2c23b1ded478e11b861b0bfd478620383e2a1cf008c0138166a1bb0af411890dd04a925c64b8865299eb028c67a4091816e02448734825904a0c228efc231057a3be4867ce630ef31de440e4ff99ff23d62477c4af11dd1e263c487c70cfd42fe17290cea0e3081483850758b8642fa779c57320e91ea63828ef287db0fb43d440ab840a02aa8a8c20b22a10f5e02483d6a1af130c86b506f828641ba78fc0511e3d47061ff91c0a36b18148da51b18c0a46c20fbc20b03ed433639490cca16304d48584f3982063ce20fcc03b03f142361ff908c815b04f4056401f8812007a788c04d1e21096609e8258a23f050c88f50ab827642aa857c22b215d41461079050a12f08ac84b4fdf8d763f7a210c22523a102be21080ae860f088c1835177828e45da82ec20520b90cae2f2832a9c6b179471a50c78c06431a8a3c5e5228d1c661a6871887ab18bc1ea50538daa414a840c0d52101416e110905a8a431afc29047f984361fe24b7c30512dd473e07491cea2b302348ac40078086001a0e0c5e70381165620085949e6300f479851dd857e434a8edc2bf1a1e41ca869c38b21a6454a814c2cd205147667d7881d0e15475e3628f6ea3ab06dc1d9503186fa40c2871c38f02c2438c1af4fbb844e3eea073c3fb01ce1cca8e9c0f50171474620685cca39f023483f864b01914736040807b05bd472e022813909293cce31e82de853303b406682991e65472631e8661238f17a424251c58a3a13f28e1c101027e05dc08d51c1842e46fe0a28494a327186c330508d828a464a3eec0f32345113e0768fea815b0bfc08f405f81ea113c843405d80be1d4402e82490fba0bec08f405d8e82089402f805d07d6423405682fb085207a401583d0803f00fc07a844d0106007c1e84f0b84523c2a64ac0f5192946f631e841d0c3217fa21ec611083214d421e4f1182923c42808c705202146ee1a087971fce3f7a8dcc0ed101d46de20b843ca36b0b147fd91b39ec219528d8c2bf0ca546be3558f44a35b1a0c34586eea35715d42b986950d1213ec8d4c40307c90ad615a8ae50a9e2c3215ac5550a962bc2156c2b50be60ab26b8c0c11ae1161640c86f70b09469e0758fb4a34b03c48d1c08f0165468630c82290cb63e6422b40af815e467e11e809ca33b076472c5091826642428cdc6ad217907ae12481eaa2cb0f8c8b283e6a333021c8cc41f7851e07da8ccc0d5014d1d763ae8128a32f070c0f95195881e020a8c9c6db0a254646201847707c5325622680b4895b03d464a41f78b1207da13fc4ad07a1032e23b80ca84eb09d42f5827ea31f055c8ab50cd804e080417b90cca31b05648b8518b880e0f9a8c4c4530169461e07880b4a30b038421b80a6a307022405351818456020a8bfd0bd025d45f60ac8f26a2f70ca4197869aa2f3023407480b4a2ef040c0975175820a413a8b9c2251e393b5e3238ed6a2e308ac1ab516f809242528b6c015003a020a8b5c0130036020a846c741211945a621d80a6877b0ef41e84107824a1ab408347a980920ee43d44307860e07a28b3c22b0b994596321859ea2c70c3c7ed50a9827642a28b0c30f1e45457e04880930bfd450601991409e87186c7a1515d8a821ac438b515b829a40f28acc0e90165455e01c80f1010511ce23984790bfd45563238726a27b120420e847f213e192c89e5153871619fa844c69f0e1111f61c782330e390cee1be833a88f711ec23e85fe815702ac844905c84b3040417f811884a309442eb8258a2a3011c1f985890e761dbc0fa47bf827e046c3df850ca29f080401180c883bf08140e181de8f5b12dc28c86ad09bd0f5e3d68f9700060f5a14cc09705320332785c0fb1e1545362778bd8989f313c1d68c66a15b0374856514b812a3d928a3c5f7228d452606b8b92a28f09f4543827aa28b193c6064fc9869a1b9253dc6950d020f1426f4a638b12298a53cc5a5159d29de2b98a7714f616b453c43f987f2325c1fa8cac983330647e48c2ca287050c09d8bb6a2833e5c3aa811aa27f03a489ec08d019141de01e803904f92a1e2bb90768a8b15141e84a83950e2a0a64ac44f01693066108820b1831309601b803518490fe61fe83f9192944ee06e80e516d5) (ReplayFast.packedGroup 6 0x16b48798f8ea643170c2e28082a63f362c936c46d1d9943f634f90fc9f3f18f4028804b083a3e7a8b9cd231c4e05d46e54445857e11149204d178b7e49b2684c03d22e533f667e8d17063e34227d6c2311f594c7602680510a094c6e24c8458a633028c569531786824752951c5fd0bd64a8a133c0a304ce1fba5a6c14b20791cc68a9873123cd2c9e593855115f32d3459386d11dc6153c57c531587324c4e31a867ea60314d47c74d0d82f6343280ec6691eb13f9620183e68fa70b9435387d283fb07f48354ee5846a40747f28ee49deb1b4438f45dd8dfe1c2440c88110bba4c023e5c56f0c161f2c3cb477f8ae6173233fc77f0cfe19bc77a467f9eb219a43bf459f8c0a1c221e0c5a10b3e0f048f0430385ca19fc3538302a62308940f3530f8ec2206a943c2bf250e207280fc53b0c22407a986c08f00594c2e35a803d00760c62222c44507691f1e3e392be9e2b08ec1bb8f148e5f0e443974f958c763e527c3cffb1f0e3e72814c61b2051431e37f90c6a6133a342bc8e60a60f3f9c84448258d722092290c3d30b4e1482412c82521d54c160f784e2a6070e6c1af5301846a49aa838c76f20e13fd60ae8ff90cea3fd2974d2e91f1d4bfe07d84b2a58316949605251a4a21f1c844523f902e1f3c40c87e50d761a74342867d0b1a48fc36f52fd87ea07722c8c049008e164297dcf8723a943f635d86050b5a43f23dcc60524b21ee438752f981d603228d8c8190fa246c259dc5ad0b4a2cea97bc52525eb1ab437752f38c8e11fa978c47f25df10141f352ed8d921bc2975c3c509b10b8607b82e0a5d33d8492052e7821602540b650cb8c4e0b1486552e589521162971c1691c5946062089180a5c30d0435186dea5bf1b2c37852dd857e0ed20b5c4b702d5462e242842323154b6e1ca899a8fbb09a43ee51b9808e3e5a799c0ed23723ccc06752d98d561c4a96bc40b007e012c0768fba9dbb0dec76e52d5829e3c92969c3ab1d354b4607982e0a59f18642548660a59b008403b8124a597205c38452c78c324b1a93fc4db09720f4290fc0ff22810be60bd921e8487090c17c51f3872647ca2c8c6bf0b2142be30c927ea12f012c85743078826425a0e5c1cb060d047609c811ca59301e42e84edd8c3e3b72402c8051fbd1676366859ca58f12a43314fcd8c3219748d086628d671acc7e652c380fe4b0a962c63b1e954b0e03b84b2a583189432852bf846a0d6a537ca6f14253fce7f9870a94df40c45374fd39fa61c3a8c9c2cd23254af61dd83d0a577189c32850238c7a408a091c6b509b213741e78122a573148c1e84fb783923eda3ecc6110fb14ade2f8845ea56b1acc38b430386061e42875c6a121d5048e0918082a56714542b150318c3e40c2813c64b204d4ac62ab8b0aa55f13fc3698594a55b12dc95452ab8c2e22ea954c51521d9400611b82b084cf40043ca425b84b6099c2ff47d386b61f1c38747858b6e1f4a181c78506054a9e302870ea54b089c79a52a3807e00e422f50c7846a4a72860c5b72182431a911c41724454a862b985c719814a7e7988338a0f70e6431a823520f50d760ae839b06ba3d623eacf090fa94a7631b84170fd149ae20d926aa107186c13d45918c5a16423c6c2330c261e3217ac2f521054a6e0ae9250a53311f43b8529786821ae440342e98d72076a173c03d00760c6a0edc3932525004617482e700221d940ed52958c7a126c3304f578c123d5a949c6351eb1329e36a8ca68ba70d042e991d4a523189c3028ff8a51f06dc0ae8e04a3b3476433f528d9af6066c7224f518d7218d41c98f511eb14a2e3098ff8a3c718fc8f15289880e13f225ec4ff09fa12f41f252879dfe48a2942ce531b9a05ec69351db8682476a941cd7b035a37d293cd27906e91f2624d87c8a5030e341af522f8c32126c917527f8936107422d527d86f647927ecc3a11fb11676320859ca4830afc92051dd86824772920c62b0ca940be3098ffb057608c492088188ae315c4817522784620aec913527b82ba06dc0c345dd9e12177293cc23b070d49de52581ff164917762ee867706b549d60b1815d13990dc61ba837105da0e1a939c1b712d549c67e19198a4df287c2d28a20a4db1b1c2ce47d9882e1f62935c6370fb147a611982c50fde47a46f25269809e01442d050998bfa09e282fc2bf0c56494482f818d0769039e1a281c72132039a90bc625242d499e50982bb1489499620c843ea4c7056c7e252618722407292fcfcb092149760db815f0309496e0e48200a4b318942d686bb0b19495e15f9228a4ab040408c52538b5a1aec36f502b8722476a357c6af205549461c5823506bd493e35d858aa49b15c431787d8a4971af436f52498daa07fc19c5247863e0aca922c3890761490e03f807d0ba149063bb82548fa7431c3e98650a47f07bc19f8334a47b1904366859ea477191c5a550b7892a42da6f4c6cd22a9357e6af81ad1bd148e62f485fd04f92d2e20e8b4aa46f00f401c8274a46b10543ec442d885a1952919c40b0ac948c624c922f883a1172916c3771de148ae8918f20a4530e440db83b4a44f028c30a8254a44b01f403b82d69c8736fc688817b1c85488e30a87d8a443089c16b521f8302390a90ecd5d035a379a90dc197033634ea6cacd95035a34ba66fccc7035a337a90cc23b05da0ddc1b9500986ee)))) (q (q (ReplayFast.packedGroup 6 0x1a5c3408319076e051c36d9213037e303a1a2c277015202c43478b3d1fa60d1436d8c6704c636a41bb8c08868b02c42b98c7119020d041318da906ee4cba0efc0b10d121a5c0ef427781522cf42b980b10d1e3f4c59a85b50b66312c34486970a0e05340e885231f7a077e16882d50e52330c2b98b3514a618c415c869f125e24ac50f82d70c263fec11880d312a220641a283410eee3d1c39d82530afa1da40ef41d1857215cc59a86bb0d3e24bc49580b10d121a5c16982cf0436287c52983350c263fec81782310c620e2440c88171f0e1ddc7a387cf01ba094c2be86e11dce077c1a2906281531a3c45e8c4b01621a2434b85730d02182c3528c9105723f4c054893f12862d1c2dc85bb04ee422440c881d0eee3bfc2c282d3059e086c4a28a59066a40bc8f3823107124cbc1298d0f076a0c642bc81d10db60d1406e873b0ede07d461d84d1188516162b980a9168e02c42d1868f1282324445e8fd304ee17b42f2865d2676411407d814723290c5634b85730d020c54997834118cd09de2b98b4712821a5c2bb8681150e098c110831703ce051c16a808318ce1b6c2918c8081531a3c6488fd30ae6250462586a50c1622f4058864d0d2e15dc34085a91c6a09dc543826320b6088418b81e70206051c1248f6511de02145b28c7f0f2e02a421b858484ef38d460f868f189632442d38fd3016209dc604c573265e4cb41c38053036e0b5460442778ae63f4c34b8681063209dc9968147078a06dc9028e6a9c6b312c3478c910b4e3f4c05881cf0af209dc0e78573265e076451282d5265a014c0db8c09a236166213bcfd30d2e15cc3408319265a051c0db92051812135413b8c109b531a2434b82cd05a609a43948e350669324664880b0928325042d3894c9923168c5edc5e50bda197a4a2ca250b4e288213fc03f04fd24c634a86810a66136213fc575081209fc6e1468f8b46179405885ed0cbe36a43478573128a02c42d185e50bda197464380fb044e1a542ba868104c641b46178579193200fc20483d11f76426a347c0b10b4617942f6865d044e15cc2bb8b350d1e32942c48c49063e0c94100829d19222f6c0d58b9a8d1f24c449680fb044e1a2434b868f0ae61a042018fbd1f76442c78f43b785720eda4a8c2b901620b4416a8a53143e3fec40e8eff07220ec24a2c9450b4e2542887c6950aea1a047d0912102b2054426f84dd21bf14fc1e84da985720cfc62580b10bca41f414a8da8a0fb1a2434b8931201b24f41c48d0f9a1e1e5a6d4c0b10b4636a23bccffb0ef2479a6d4c5ed0bca19743c580fb1b85312e2d180b10d1217b42f285730d022cfc4ac89551692169c5a8865d0cbe36a4376878b01f6312a7e9c6890d2e15cc2bb83370ff241f2735d10f17f938d62fb85e504f20b341d2458d8bee179413c82cd05a61ca2198c96b03b2275a195c6c30b1909de29c8b2e823b3f4c2bf40b18ae64d2c05885c706623f8c374822b069a0fac203840d0d2a1a0426f8053024a03f465b8ca517b613bc08e40b1a69638d419586890d0209dc05886ea8f8b1fd439587f70f8a1a5434086a5201a15fc29992ea94ff03a404140b18162330213bc34d0db20cfc2f28f4d0a4a437c53f85250bca3d347e4834d0bee0ae415f827704f2294c2f686950d020e0c7358fc494ff29fc59f9073076f207477f9213076d437e53f8b3f20e6207477f88190fa21a9c2b98b350c4a24bc4958a1f21be0b148da85b107fa0edc0728387223e1ce46404e35a6920caa62ecc5d19752a160ec8c2c8163480c7e48c2f069a17d42f285730aea16942bc894512822a1464c81d9081613241e8926f1b8638d4058845ca6974d549a55357985e31e417f8bbca6ab15cc2e3868925ed4d4e10f8728a6a315cc9a7c07b00f2172a86fc573143e437c59a534d893216529a5c32b0d121a043769349a542480e2b99202a4df15cc93753479146304a901d2030b6e16945a352038ae6480c59e4c638c9e318a9a2c0f113c14cee34b8681063215cc6608c2f18f22ef417f932ea66f1a2434b82a1053a0cd2627cc4f1809098e2bb8263228b08840f34b4398264514600432ba66e0cac5448b390ae62d0c1a6933a86570bec99b86e5268a278c0db8c1506563c829a2cb39144607646174e6b9e4639ac8779178a66f1a242b9933725ee171a99bcb390ae62d0c3448681266d4b2e30586a50b021f149655343836e30129a0c6950d024cfe20584dca67b0024855533b964e169c95053398332063c5cc8bf72297042c8a553378dda2c9c99ac5a71981127e20985ca87bb17b42fa807f093e04bc1ee84828c5f1c144f3896b05d63bc41ce83791e760cd44f481ef03fe184c84489df10321f9492c89e30c7e18bc81a9333939a152c4e0462f93ce277c35d81ef0216216442d85f51eca4cb404a858d0b1e18bc1e9848913691c661ce90090d6a0bcc1a690c30e323cc418c8e3122ed4cc6208877e9fbb12dc28a86b11fb94cbe5458a7f0b4e2a12996c9e713ae169c4ef50438a3a410a183c5cf060e10442b5532b8c7e39aa679d32b1c1605e4679532b82e605fc6755279a4f236ac0bf8cdca4f305f493c532981ee488293cc18119e5471e309908886df49e41b74e378bc6471a6d7cb73177a05ec60a4cfb807600e401e8daf19f605ec71b532782f60eda992c2bb058a2222991c6110d3e) (q (ReplayFast.packedGroup 6 0x2c42fb85e504f20b3405e824b060602042c6824905f602a46168c47183241740e187650e7a07cc19883210722323a198c6890d2e0e9419e4303810202a42fb85e50dca445c7f083811909092e05e8081015202c42f28fc9069e0d341a8824b060609241c08c85183e170c1ee8fbd03b222ca181c0bd01020d342f285f71f9202c41258fe101020d3405480b10bca21cc1c083dd1909092e19f85f70bca092c181827910950c0e07b82d105aa0e044f98a1f144e27d44fe838b046a182c3e9830316ca30140bf83308497092442540bd810202a4058824b084e02f41db834d09ae02c412580bd07d60b5493943eb8bda179448943b780f617dc2f285732246459c5b883b724e60b5480a43b780f21ca4623833f0aee09240f38c2d049a317c64280ed061e2e645dd817b13d2275c182828f1a1d02f6213824b01020cfc0548573017a0924910859907d60aec1db8a5287d715cc2bb8c5f16c208ac9a993110b9a101c2068413006203746198c1b07d610446298c5118b6011c1028c570772050c39a84370ed50ede3078a5f14b20edc52e45998102092491080a901623f241a683510b32225444b8a5314564c84542459981020d441a780a901620aec2cc8c5f0b863ef22ccc081069a02a405885e510020aec45983dd18bd135e12485f70d2e0e1c1b98f23226a275c1828801132502f604080b10bee179405e803d00e221c413e827906ee0a547d040bd849649cc1258081067e02a42fb85e50ae602f41a6837704fa073c188913513d2275c4ef89e7100a160205ec0810496135c19080a90162451c1b480bd222e0d4499081b710b5135e04080a901621a242fb86970bca24f480486e504f21634113833d0296020c7d085c32672323a213c24b010202c42fb85e51de2109c93982cd06ee1b9413c442784923bc4040833f0ae60e1c1a692130c1e06dc4f489df13ce0ede8448fe71fbd092e04080b10d121a5c125839d1f8a3bc449e9161076e3c8404080a901621a542f285730d02304c11583dd03f307e42e643dd86a241d21dbc5ed0bca0b4499580ef0cc5092e04080a9016215cc1258249076e01ec1ee9167069a0e1c60285ed0bca4ca407c866287bb17b42f28c13265203e433043b7849248841db8387061a3c845ad8c01049a2ff21dbcf211809092e04085f70bca15dc1db83dd04961b94111841b83ce0c3413d43dd82aa4812125c0810bee1a5c2f2827904963bdc1b9832121ee2f340d68b8a876f020405485f70bca15dc6098c050456092c1bb9117076e07a413c43b781020d440548c13045602c42f685f50bca0b5432d829526423c74025889709062dfc06088f28497020419f80a90ae60e1c50f8a21144e0d3430586a5144a1aec98386de81030edc040850e83f310342d441d58d7646ea0e8c21f040102f65ec818b17ed02066438fd3076e074405480b10d121a5c040826905a6163419a80bd06ee0da402981d5084e264a0eac5f50bca16645ce865b036e07547e089a483ab1a2497b877f13ce10341a08c68817b02c404081d11b5102061c28fd3076e074445e80a901621a2434b8681017a0e1c18c808106d20cd410d87288103040c71d92250bee1a5c2ba837503aa07e475490591d3a0204114922f18262dc465d83d109ae325c21d89a483f317d4079921122b246846098bf7031a2e620eac103099a135461281d50a7e48420eac5730aee1fe471d864d1d52416474e82030452118c6098c47196a011c83784a1195902f67e287dd1fa6042c0ad80b1266e38f416882cf076e074445e86890d2e1a041c3930b063204548bb81f909ca145c1f583dd1c9617141258b3f12a6255c5138b01036e2ff46018b7f181e075405e814500ad092e34a841b0496287c50b860b0d4a4974987870e883714cc29d853902462b0a125c6130ae618bc59a921315e62c745fe8b5b030a106c125924d0ebd18be30986a50e1e206c3b081b70309171638c862e876f0edc7e985b9829248122d9c2b1074914a603d81be876f22f405886890bda1a5c2f2866301f20edc88d8338876f17942f6865f0cc6104434485730d020edc10f81570dde17321dbc5ed0bca15cc331865f082203e410f90750b99078e10782131835074605881d1150e3fa45ed41d1839e00f445e80a901621a2434b85770d02078c18b83b71fa608840a3810303ce09dc7b282cd05aa1ca419a81d1074a1ea44f0809507ba14a4965934313ad14a652f89e9160206dc43f43b783c60edc05480b1190a08942948c4e83c702c42bb826303c64c445ed41e384c60edc05480b103c614a49a381e306261a542b986810efe10842d4c41309bd14a65ed8cf10efd0ede34486810dde0edc45e80b10bda17942d486611fa6053429482768b5300f445e86890bda17942bb86810b8617149888f430cc6020c7008fd2876f16142b083b68b0b1a2434086ee876f02c434486810dda196c28740a98d121a042d1868f0dda02a21a2c44d07a10c5634a868109c109de2bb803d04422a440f341df8ae615d427a83e683a33f4c34b8681150e098c8bb83168153168c0588bdb189602a459e869f0ae62cd42da85b30d1e1a2434b82b9068a287c7fd881d1dfe077c10d81d1066a1b6c92241df868a02a43478b3d0aee079c18a838718961a3c0548b3d0aee0d140f38573166a16cc2da81df0d3e287c7fd82771fa6) (ReplayFast.packedGroup 6 0x16344a985f507ba17b4241894519320f74264895902ea2db44ab8b6a92b332641ee84c9176a2edc4abc4670625254e45984c90d121a5427d494596d205d45d848b387ba1f162f685f50ae624f22c6cc9902720f745f780bb17da119c5f685f519320f742f6848309922fcc344869509f60c4e275858c827302ec01f8573128a165409c806d08124d0475481030bca17d422e86810e2622cc5f68bef17ea119c3e241398bea17942ba83d108ba15842b989450b2a1a5402180bb007e1a0426e831300d6080c754810311662fcc5ac8bed17820fc401880d5027225462778056916722cc0bc819f16ad22ce0cf8bd686271a5434084dd0bca17d42ba83d108ba03e44988573128a165401f8f111166020c1898cbd02f22d9418788bc8627010c5f98b5917da2f041f8803101aa04e42778be7061e0c4c5f28be1041e015a498c03f0d2a15d403f807d00d201dc0ab893107a125162fa85ed017612242fa85e50aea10041e8849908b915fe05d8c990bda17d42b983450afe24f624285949263048c459433181e2278419848b38d2a1a041e784dd029e45b409247c58f8a2aac29c8aa48f8b14dc29d8aee8aff32641a2857f09a213542b1457f993217d41a285ed0176120c3e280f10afe13dc0ab81be8aff1a2434a8c99068a03c429984c908a613ec05c9119194a32dc275857e8f8b0d143aeccaf0ae6118c2ca846719490d162ba84090689023e05d8c990bda17d42b987c50eba24c40478c95090a165445986891262244c34a8573193217b42fa80bb011e325424285950a0a24ac8d29119127a24bc4a1c1571e2524fe65084f117ad24f62f685f50176121456c8ae30a7206b45eb4931993217d434a85e50aea1a04498934107a213742b0845c926302ec64c85ed0bea15cc1ee84850b2a22cc64c84c90ae6165434a868909f623cc497858c823b1a94305811c8b1b32641ee84c90a6616342bf492f925e13ac2768bd0925f327c2788bd491e7052481e457f8bda17942b98adb15ba2b8c30586a50e1e206437b857f0b4616942d3865d1cfa2c9a3aec7c5017632642f685f5174623cc2428c0d01b611a43ae84c90ad524ae2ba808f08a6406c8c4475d8ae616546058ba311e630440c08b5b180a1f744898bc509e248cc2b985951e56302c5d186950d021374292875c92270134085883a91e715d420483dd07a23044226818116b522be3448681045202f47e8806924091d7607f81330aea0f44214875d181a15cc3d783d70926080c2e68b4286631a542ba8681081a0cc23e2cc9909aa32f43e28cf7068d1f162998c9909a217942b9857511e6122c20483d1246212a42ca91ab0f8a303c605846d09d62b6456d8add15be14e4301862515c61e148d78ae08f8b46ac24586890bda17942b98681223a1c7c00f88af0a72244c5758ae915ce180c31285a50f8a1942489c46d194923ce64c84d10a66158a459c46908da327244bcfe325ed21fe02680510a0121ce13c838690b7040c7b245c38096170a425c5730aea3f9241dc5770aea00e4986480584360a7439447d385423faa3d4c0eb1e411dbe11586e926611dae023820b0e690c5e34b868104c60c5c543476984d20b623b2cf011eed1d7e10f93308e77169c2d28b268e33064c5bd46ed831606345bc468f8ca618c67b0859e8c5f4c2c458460d80fa06fa2e2c0eb13c1170e01d85770aea0254082802c8b5305ec5ae45998a4a39f22c6c5e51e991516231859489af135c1ff83fd1951135e8338cb4884f0fcc1f88cb487bb15d46c343b7995a16246204381998231242c48ca4869f330464c8579185d0c0e11586890ae61a047f18fd1062109f620980bc849705ec0b88ba083f317b42f2865f0cc6143c1159330817b08a43bf40b18aee4512054c5f50bca15d42a2845d07a102061a090d2803f007c3b980b0803f0c0c00f80810d2a15cc340822b0b9a0fac209827d09bd007e00f8959017a020405885ed0bca02a41ee80f3107502a6040834d017a02a405885ed0bca3214125865e803f02f404080a9016207e41c0834d003e0d3c1db8311049632121dbc409081e24c465d84ad00423f6a1a7c0b10bda179432f8039067e0ae4079907d1b85007e04080b1015202f40fc8381069a0d3c0a880390d2a15d434085c30dd20edc26c801f07a20c44079824b26423c740258f9f11e631fc63e846717150ede0a88fdb004245b425680f306210e061c0822b04f90e062f685e50702089c32f4381a0da32120fcc0bd010202c42f6857503f20e041f583b709ae0f442138227259d135e2f685e50812198413483cf2421109e04081f907020fac05e8039067e02c434485ed0d2a1a5c2ba868107a243bc9678159057203cc7dd900d1f790fae2b9822b23a10e060fc80bd010202c434a85750d020d3c1a68351003e0c4412583b7081a1ba4198d0ef07a10c462f685e50cc5092e07982690fba092c1c041f983f20c0e1db80bd010202c45ed80f304d21f749108fc5070907e604081f90dd244ba125cfc5244107e6040822b066102f60408573017a092c181834903f20c441f5842106610fae04080bd04960c0c0fc830d076f02a464243318d2a15cc34085a90b9907e604080bd04960c0c1a481f904fb41b464341f983f202f412583030d2e1a0430641f9810202f4125830306921a542fb85e50ae61a0413e830f03f2))) (q (q (ReplayFast.packedGroup 6 0xc7c5e5475d8ae6326420491091c1a109c886857507a210a434a868109ba0d14047803f0aee44c4361875d009603bc2e1802d1e6a021410182270f0a20fe07180dd16c11e163e28784884f109c64f83ff19451f160a1813517a91e1639a8741014e2d5c0c58b588ebb1b0c8868b99172a2e0c5a98b79171e0ffc0a1821101ba25423a2c049008e30f2394c143028231c2361c03500622d722d5c2030e5230622ccc0e5229115fe01980351749141665a914d19450f3e2b98acd159e16dc562431397b20fcc5e843038ae629dc1e7873b0b6e2a0206dc4d5062d02ee22991788153012c01f85f50bca15d420584c902b20f4453f845c811f023c60a8c990152036c05d85ed19321a242fa86950aea14fc1e8840109f611fc6528caf196e119418941038aea103486f40db973624c423040a999321a5405480bb0d020f7426e83451736170c65e8b7302f22fe2054cc99015202ee2b080ba818711dc2ca40bb8992134427b85ed0bea17942b9845d0a2a383423f80c28153326405480bb0aea036c206810281b715d420683d1007e1a242b98681017a1bbc7f183031f3e210a05dc0db01750f3e2b98a8314ed0cc620090de81b739f464c80a90d2a17942b985750d0210241ee834507a213749188595235645dc4978adb15ba4cd457040a98aea02a420483d101b60cc473e84a922490cc605484090aea040e36183d081b71584054c4630bea179405484d1099213dc22e80c3a0fe2e6a05ec5ed0bca15cc2e380bd0cc502ee2f685e501b502a62f685e50152103406d40a988c617d42f285730aea0f4429f845d02060cc42e389d120fe2e62047cc99011e02a40618c9901761d72198c6890ae6225c2cc41038bca17d42ba83d108ba17b4198865c8177326405d869507ba1a0428240bb99320d142b984630b2a02ec01f83cf009a040c2d58ea8879f3264268857308c6165434a86890a0215d420483d1091617b42f28681125e447425486c30b321c7c00f8633137226fc4dd89bd0c161e12061c57308c616542368c0a8153023c64c80c30152302c1e7857e8b9717b42fa8484879f15d41e78c0a815332642f285730aea02a420483dd068a0f442e5923109521b0c4d689ab0b321cec65145cb8aea0f3e20483d1023b15cc9a640a9817632642f685f50ae624f405d85ed0bea120c4d585f50bda02ec241857519320f3c20683d10e8a02a429f89308153326420685730b96210c2ba83d10b4617d47cc915721fe02a4299811c8e8b02ec2f685f70452087c6298c3d05620a2c4b943cf817617b42fa87c50906328c2f685e50ae60f3a0fbc7450149036e32e8e7d2249030e04780bb193217b42fa85e50ae60f4c06d81f7018620fc2418cad079f26b41e789aa907f1a5434083dd0a0a20ee0a787af81f206fa2d5c8f30d121a5426884fa8a0b158426e41398266487a061c3d3081a030c06a80d902720d142498b60818715d420683d108520f4c061874323321b0c09cc575081a0f4405d85ed0bea120c5b584531262210c8ab8229043e04e462b828b1881030e2ba840d07a20f4c05d85050b56030c04387ae818702ec1e985ab0a0a15d420683d10852030c3a58741014e1ebe09c86c38d1215cc34084a90ac2171c7f186ee827315d420683d10bda17d42fb848316d6114c421893112e604e48ab45ab881a00fc4574505881a00fc14093530a0a310414588af18ad14161409353081a0d14249850500622d7c1458b60892715cc24945058a0a0a049a98575081a0f440218c330d8630d410985ab0ac2310a361c5ed0ae64b1c7f145058ea615d420683d1051612a428245ab87e246fa282c40d0d1215cc34085cb0b8e3f8c7818225189a306c0568ba909a21bba0fbc5730aea303420483dd068a0f445ad84290062021c06a80a70e861cfc3a480c3050207dc9a98bff05163004249c65b1e0507de3a9804318260fcc0fb8c0f09a22e8c8488bc50926300c09e82170929124e1928bff051e0c8460341f787e61db402186950d02141c8e084dd180644c45fe821123962f141908325180e07dc5ff411d823a26ca06dc0db0bea0f4c2f680bb0916120c0478c99197a1a242f68695099213ec38f89a9134e152400f40db87a60fbc0478c99034e036c24944f78d2a15d4340933f07a1036e29985f507a617b405d848b090632642f285730aea26ac4d680db08ba0f444ce840d08722dc41e7c5a50cba26ba06dcc990a6617d41e985ed0176122c24183ef01b6010c07884f7135216ac4988843079e455c1018429107e15cc4d689ab0d2a1a0424887b7092a14145d084dd027a14945f289b107d6169c5fb450589a214145f945ab933a02e429a858da23226ca282c429079e12448ab87b7040612548e5814517822f94029830f17cd13de07885f507a617b405d8483108614cc34a8681234a244c1a39087223226cc26e89ab0d4a32642998931108615cc4d686890bda17d434a85070a0a269c36185251f9a26c486089ae892717d42f680bb0916120c06d80430ae615d45ef858d12262f144d589ad10860d1c41d8ba301fa04cc27b840b07a210a484891410eaa080c2d587af1826124c32685ca89ef14cc27b458d81b62d6c043843924be029a09cc21f0561023e0478139034e2f7a2bfc0bb0f8904e60478c990afe04e426a858c916733046318cae8b1b326405d81391166) (ReplayFast.packedGroup 6 0x2ee6518049011e326406283dd195a03940a184d709aa2eec0198122814b326406283dd09ae023c2ba872901b6029405d8cb5195a2dc407284d508a62eec1e880330802328c024812380ae1cd42828751122642a45fb40bb9932031406d80a5011e1ca41ee84d70aea135405d8c7118de2d8c5d580e508a600cc1e8840118d6012402b873509de1d445e590a912262f9205dcc99018a0f7426a812301b60294047872909ae02ec0e341e3820245020e3c0c5193213541ee808f038e03942cc853f22f22daa091c6890d021bc42f685e50ae600cc2bf8bb7062e1b6c33081228177326406280db014a1a2434086f107ba17b42f28573008602ec36d89271272197439d40bb96da02ec5ca41c7818a023c64c873500c61d443dd908d176e2db4854892b17e5036e0e38215042e084462680db1839071e63a8213041e317c06d8c2c814b023c06e80310d121a043788729193203141ee84d70ae615dc0528cb518ea078c26a81c717760ea44518341191e047c3fc87552372311a0f1c08f193205ec26a8bba814b03140478c99014a078c0bd84d51755078e64c80c507ba0294638808f01ba00c434486810de21ca426b908b038d02960478729193203141ee84d7014a078c26a8bb683c7023c06e8031193215d436d833109aa1ce40248bb0814b023c06e80310d121a043788729193203141ee84d702f6071405286db038f215439c40a5814a327a0e2c5750661029610b808f02f603740188577009245bc39a87430ea242ac08f80ad00120bec61581eb0149051e64c84d5018b031434a868109ba023c0a3803101ba05fc0b88cb317ea320c0a185c322c22e5c6398043038a32ec1ff86db042e1ce20e2c08f018a05fc34a868119320fac20484dd02e22fd46419161036a124c4464147818a1a543408c9907d6102426e857507a209fc0478b6d16de050c0b98b5916ca170c8b08b5316c6010c06b814709260eb45b0414796c62db434485730d022dc437883ff0db6085c39c84a9024724d439d8922818b1a543408c9907d6102426e857507a209fc047803f0d121a5c2b98577038a071c06284ab03e6161406e812303c61fe410d8f350106051c19b41e38b06317a091cc99007e0fac204857507a2071409180c5011e32dc0a1827f0ae607cc2c2803106a2030c24d836303c63f0a1a8c08f04fe0fac2ba8c9908120f4465b81c5007e03140f985850062048c0a184270e8a0d4424a874306c503160e286950d020fac26e804d003a01a445e875d226203121b1c1c5011e32dc0a1857519320fac20483d1085209fc01f857303e616141b180a71c1a0214884812d1ec9048e34a868109ba15dc1018c19225644c40f48fd3009a03ec09143638062029c8cc800b17322e148a88b8e86a307140478cb7028615d464c83eb08120f4421486950d02137413f803f0aee012c07781f30b0a03741b182031832048c0f441f38d121a0439e41c7838a023c65b81430aea32641f5840907a210a434a868109ba09fc01f86890ae6038c0f981c7009603bc061842706a21d141b185850e7b370c37843638b8600c424a87330e86029c042800b011242d45f14351838a15cc64c83eb038e030c21386950d02102426e85c303e6023c0718cb7028615d41e8842904fe00fc1a8858506c60124424884d10aa169c65143638062240c24a8249049a1d0c798918317c1071e34a868119320fac20484dd038a07cc04780e3196e050c2ba83d1085209fc01f81c709360d442c281e306c516165b88583895227421a8c6890d021bc41a8821c8a8b1794918449b8aea10241e885730092010c424884d171e2e642d28595093621420f1c3ff03c62e621b1c031092a240c3a18249049a46647988b8283e708541068213185a44c463a41e38336023a0e3c08f01c60ae40e28cb7028615d464c83eb08120f44214827f225644b40e3803103c6311c5c283ff24e1078e047827f07d615d464c840907a232dc0e281c7006244b415c912b01c6050c21481e317320ffc3b589030e661d0415d873d014e002c0f941e3806215cc8cc828b0e861cfc24a8749084e151484041c78bee17b415c82b10ae62dc45a98b5f051625e44bd85a5095225f20e2c08f19320fac204827f0bda17dc24981c703c60ac40e28b5f16a62d841458305031a05a45ac41c599321024249808f038a066c5c341e3838e1a5434084dd0d121a5c2b9804b0186078c19c84fb22ed071e0278584838b023c2ba8c9908120f440e2875f03c60eb461a41c58bee17b464c840909260ac42d1857507a210a40478207105e4664145874312f225bc354876d03e606340e181c5038e06641b187d50b0520be2ba8c9908120f44047875f03c60eb45c4475f8952253a2c2c75f03c6161210ec5ed0bee15cc2bb821d04023c9c18f80fb1fed0fae1f5808e905b2d748988b628f8b1f145fa816f17711f160b9817d17411e16655817d176916ee02085bb0b4e16d441680628b7701042b9891f105e16ec03146c3809a216a2d5c3fb0922324c28643eb836a15b213fcc99011e06d41a2856c83c710342b98fe304fe0faa062c08f01ae15cc64c91091c1a109c3e2910d068a1b0c0628b7116da2d5c5b48b5d09de084402b40c599320d14361808f01ae15d420483d1085200fc2f6857723321d0c24a8203183216ac027802d010603ec062819303c6)) (q (ReplayFast.packedGroup 6 0x1404780e501c6315a004cc99000613445de40059932000c26484d109ee102c01f85f50bca016422e80fb092600145dd80091762010410b820b175645f45d34041811e001464c800309a201045d5814100b22d5406e80310816179426484f70bea11742498bbb01f6018c214916f0e860ea48cc81eb175e2ddc3e98ba08083023c02c8c99000613440028b5501ba00c420585e5099213dc2fa845d09262eec07d8063085200fc96b8fbb16ee0134020805123322e7c5d88743026a4252002cc990006102c2f284c909a213dc2fa805908ba124c04786970d02001406e80d716e22d4c96b831706322d8c5ae82ff09521494181400580c600143a18753011e04ec08f82fb150e326400184d10a4e14947d093568013326400185e50992134427b85f500b2047422e40059932000c26484d109ee01642b980c5015a00145b485450b29001606280ad014a023c09d8c990006102c2f284c909a213dc2fa805908ba124c0318429007e02348cc80a7010a00140049141032e030c02681df1eca042c5f640c38ae60c4c0618b78818b3264001840b0bca132426884f70bea016422e849300c610a4047803f16e202348cc8bf71732012c8a580b1832e2f62056c049011e04ec01985e51932000c26484d109ee17d402c845d01f6018c214840b007e0fcc05281390e6a45043a88009023e029c17d8b57150e01345ae8fbb015a2d8a052c5e51932000c26484d109ee17d402c845d01f6102c01f82170422082c0528b6322fa2d7a052cc990006102c2f284c909a213dc2fa805908ba124c0318429011e46648568249016230644028b82811b0374854904903d5016664387dd01e615dc82d8c99068a000c268840b011e00fc34a8697014a03942cc8bb518522fbc025808d100a4b5c8548f65188231bc3ab811305fe0534041822900b232b2052cc870fba326400184d1011e02945d0814b0aee416c64c800309a202945d28345176a321c3ee857f099213dc214840b011e00fc34a86970096023440292d71eca2e9c5d58113008e08140a081df17620fbc85b40a581e6326400180a5011a4b5c99b80c8814b321c3ee80f30aee416c64c83450006102c047803f014a3eec06280db031a2f042bb905b1932000c26880f3007e102c7dd8c870fba444c1a28bef0d2e1a0418c85ed0bea15cc0a681df0106120c114821b17c62fb45fb846714c5036e047813b1932000c2058b8916f62e4c5c18b79041e077c5c7804907de078a062c08f024e0312052c08f009a0294062c6ed0e3102960478b79031a2f02031cc9900061324268808f1156018c3ee8bad1932000c264808f02fa320a031cc990006132426887c5011d000e64c80c50206000c10180a51932031404785ed0bee17942b9857700c6084406d845302860c7c1008325038a1b940f3905b061a48020a1c5772256416c60c40db8006018c10580a5011e036c04781470006018c10880a5040608540e3824b064a050a125d13504c616a45d241c78bee17942bb8c1b08361b920a1c5730aee080418f808f028607166118195178d050e2bb81e704c63f2481489d081b7036c8958bc903162f8c0c98195170a02ec61c40db864a44ac1928c1904c630da031c003014a018c372830d190902ee07687d280c7023c60c831f064a323c0ca8bd88007326406284d500062edc0479143014a036c0918c99018a0f7465480e509ae078c5f9806312562db2031c003011e326406283dd09ae450c5db8ca901ca029406d812303c62fcc01f90b117aa01348a58321172a06646464003814a326406283dd09ae036c09180bb011e050c19f8575000610a41e884d500fe018c0e281c700ae13941259129207a2e840c78321175d092e0918143067e071c39c87350ea2015c03f81e309ca050c125827f02f62da4277903d16ad09fe36c85ed0bca09fa125c6d90bda17945ac824b04ff274408f866105f6443a0e2c0c519320f7426b80a501b615d4001842909aa018c1e8807f00f6048c0478143125645e405a8021038a00cc0f1805717da1394277812f178107165d0814b831a2dda031cc9907ba023c2cc91792275000e64c80c507ba023c0e280c519320f7426b80a50176036c0018123011e050c19f814b04fe071c5b9873500c61d043d281eb066213545d8433187ba13542318bb51742125c233864f16ee3ee45d4427f99320f7426a8453176a2ec4233917916ed052e0628c9907ba135c05280bb01b6048c047814300661cd403187410ea21e9413f8b7308a6015c39c814b0db2125c32685ad079d09fe047817b03e74cf405341eb82e2460a0e3c033006a00c44168b5482471d14192910c8007023c0a18c9907ba00fc09181c7029612443db87a50ea6231428985bb000613545d880332152018c5f68043221a452c5c740038f4645bc00183d90b4e14fc467414b89ca023c0a18c9907ba327402484ef17a6052c81e8bef03c613545da41e382de078a0e3cc9907ba023c0e2c0d30b3244ec04691888247050c28687bd0f56048c07280e30b32327462b83db100a0eda091c50d0f8616ac1eb8c9c81b732640e280c48177023c0a18c99018a0f742b98575195a039405d85950802383423183d109ca10a42d540bb811e050c64c80c507ba02ec5b88cad01ca135c651804900621cd43a880a509aa015c5dd84e50a0a42ac0a580fd025d) (ReplayFast.packedGroup 6 0x18140f3854903e64a9c12bc53b108907ce34f81f3121d079e0f188f50a6a1c320dec0db0aa2204476f809f11060ba448740db807600fc3d680da8297052c18a814b0d6a078c47e85491219052e0de82e70296027c12b887510ba22140ec809f10ba1c1c01c803d03ce20d212bc2e704ae219c3cb88111dbe0b04431854910c90b0601d803f0f5a0ba44364257837a00ec01f825711423be44088edf03b61ae436089250f5a23e212bc2310c6a052c37d807100de01cc03a87970f96206437b8257014610c4777883884af1e5c40c8777029608c431a86fb0f961064308825703b2227a0dec2e7037a1c1c08b41bd85da4c2c19f814b013e00bc188882b10ba221441a8263072a1e5c40e8eff10321ec429d80a30d4a18449458d0f0766176431982c3058206f421f92fd08810c46176930b067e052c1888867108e201c0518669205d0c461c9863505da4c2c19f8705029618443528da51a1e3fe415d86c110d243c443142e7807600f417386b506220ddc783431185ce052c308809f062221dc45c863507261a947fc86b90cf62302188c14b0c22027c68a8317110a20d48f6816111050b9e0a58611072a0c4c198906906620c4c31a83950c36052c30887070e123fe440c8811103a1ae436087771dfe0b9c14a88fe85cf3b7c173831111810b9e30d8039007a08ec13c82b905ce48a442943318d4a1a9c4504313872a052c308809f10ea1a9c4428797196220444438edf04c63d64319887b11061524956887c84c7027c01d803f0d721b0444587ad10f9052e04f82630662052c43c889b0726234430586a7013e21e431a87971ff2204435c86c11dbe0c4c17388ca868b18e468b433184c60c5601d803f114e24843058331062a1ae43608b270f5a23f2198c09f0726222218ac6a7013e222431a8ff884c7098c04f8315029621e4468886107261a9430580c306ee41a445a4317846a4c4a18ac263013e01bc03988d910d60b7c01e89210d4a051c04f88891e2a2e0445f4263813e0c5418b888912421a943c688bf05da4c2c15d839304c50c5e04f831705da4c2c19f814b10f2234415d83931a1d0c5e18b814b11690c5e3098233262a027c01c803f10f23454857867f0c6621ea18ac315062e052c44d4317813e0c5c0a58878862f1a9c0a5877911a10c5604f8889114e08c477c82bb219e2482189c14b11b50c4604f8d150e0e18d418882350e390c4645c889923ce217c181c61b05290b9e17386bf03b50b9e2a8855912163924473427f8c32186c4304263867e343a12cc6270ca5092e11f839d2175087674684371a0d0816313895a83e7207c38641eb8a821df206dc71b01b6155c47a41e7870e33d20f1c03b007e12dc28a84de83bf24a42db894683af154448741d38a92243a050c71b0141071e350803b007e136c2998541119a237c2a4860b0e1e232c2a68819096e23243f284df255a19f446a852109f507167e282f31f1207fc36a84e282db23840a5c53f0b79027e038806f00e601d404f41478c1618144904139834634e209ac03b007e1ad4985869909c1049e01d803f024719f434584e0823b33546d381711b39045e1c280c282070bac98540c591f2152448440b19196152446640ad8ade1fa43b88e628143028447a855311cd028605085490a8e23c2050c9050a9a238a04fc0ad010600ec01c802f007a00fc401916b22da02c406280db0aa2153c41988f11f121eb428a84b701ca137c29f86b511c2059c42c88b10b9a24b40af89411c4633a46d08e0f1c520f1c1e480a1013e04fc08b81d703a6381a072c03b007e037628a84da81b715442a58904818b200c48b80c506b20e6c0b68845037e4a3a062c8b702ce3f12058c0ad0106200c1c480b1122e155c2ac88f511ce3e2448580c51222369448440c580763f72061c6b505d60b9a058c0b1015a020c2a8839d071200ec01f8803118e152c0b189050dae14547ee8f8b09be136c4aa832106521a742998ff305ca18ba058c0ad0106200c05885510aae12dc47a40b1922e152c25b8904815b200c0268051015a246c2a58f7f120d02b6028804d1efe155c2a888f68153100495e40a5a0a2421412c408f872a0e34516408d8e021c141c1408588da11a4762406380060f1418a405980060f1488a404994f6000a020c55f00060f1434a86810ac21362004c5730aea46a2002c4110925000e0478c99000613442648041068a22ac002883f001213dc21480490ea201648488b61010a2d5c1d5832116cd01260478009027632640018041068a001441f808d00c6168c019840b007e01240ac821d2256048c39a83f3194902360208c9900061324268811d09ed0216002808f16c20eb45b14063811e00140da850f000601043b78cc080b31d043a881f280830104024c00509f2023a020c5e5000a01640208c990006132426884f70bea11740478009027600cc2148573010a02a402483fd00c614540be8e0d18ba048c7df40498012326400184c9011e32ec046817d00920fbc05240a9800a000c64c85ed0bee15cc2bb8203225602a49238200814b023c004813b03c604e45fb891317b1018e03185ed0bca001402c866113a1023664c80030816023c65181df0161021603180030bda179400280590cc2326426484d1011e1e144e88cac80c7149400140599932000c047840b036a3d0400283108083))))) (q (q (q (ReplayFast.packedGroup 6 0xd0404f889502da1e5c43888110c363c248a988c703ae0ae41c88d0e83af00e401e842a838f019404f807300e20d5c0e381d7111624943cb88111e12454c87088c083af01cc03a81d303ae0d0401e803f1935075e0eb83410d4e1be431d803b007a10cc7a58e6718ee36ec47c88d105fa1af477488170f9e1ffc2738ee683af01cc03a81d39ffa17320e3c0a112520194050894b0682027c447807300e20d5c0b6886f0c36438446181c719720ae486941c780ca02844a5809f111e438446191530f22168c0e384331201071e3e786a30682492a0b6c09f007a092415d81d91c76395a032c0a10102027c0328955111e24a41d782950c3621bc398839f11850196050809f00ca05b41d782950c3209fc46888790e620e7c45a416d810205b2032c6110d5a0284040809f0d96019444a8885075e0a5487083890c3621dc42e82e5217e0764784878280cb475c36580a1010201c4037806500e601d47de87c10b4641d4400861b10e106f604f9325057e2172081cfb1247a0c7c08141278e26187c1bf411f85e60cf206dc03b0072346a050c1eb014102160428d8508ca360a050c7730141029e35a90d081430284423809f110a0204039807100de01d47de80391242441c4688f4d0a82049c30f8ee305b6219c47484b3057a028c2468d028143027c038806f00e601d4050888b106e1dcc2e880a7220e21e2053c09f0ee622242db8883007214dc7a685410c3e3494051885c81431dcc05080810ade2be4301862b121e1bf442991071e9a236c30f841921ba21b2050c09f00de01cc050877305bd028605082bf05761dcc88c886a814315043b9808100e601d42e880a71292213c05085a701af3ff449940a1807600e468280a11b6d029e2db8e9681430604749408b8ade24a2040c0db014202040de81d70d72035c413882310521ddc3c78eff0726047c49080a7011622fc0e3823510d61fbc8f5884e814f047c0eb809f00de01cc04082df014206f401e8f4f10d64a5c05388a6823f075c04f806f00e6020416f80a1037a00f48f9811f11723d3c4339297014e228208fc1bd03ae47cc1c986b901ae20a477f88230f1e209c3bb80a10102477445081c710ce47a442340d783b606f2053c3790185022e35c8081037a22fc04588a68143029c040809f00de00f403980a105be3982050c0a10102251c15f81bc814f02840408947037a0afc0508081128e06f404f806f007600f401f8073014e0b7c1c98db90cf622b417f83b10f3e24a43e8860326120962056c1751c2d029e050894b014202044a381bd23e624a2045c2e520f502060de8081015a1ae40ed88291dfe0aec0459229108d022e0de83930c6a020405686b903b6209c7a38fad0ade183c775808b04620aec14888291dfe1ddc36c8249013e38ec1da825504a6035c01d803d007e01cc03a811f1d1a4c242188e97014e41c43a3411f82f636e2056c1bd015a0e4c04086350576074c0ed88271e8e3eb44148eff0492027c71d803b007200f401f8e611b723a346838c61100e0ed412780d5010e04f40bd8eeb0862029c3a18753023d074e05680a103a61fb44a541d38d7e02b40408249013e185c0e986590cf622920e9c6170e0202b40de8393010208c41248635013e004c00b8925126e22a430785730c72030c1bc88c1048e47f433840ad8102092404f8e3b037a0aec1c982310c6a028437d803d252e074c35f81e70e02185c0f98925126e183c39881d90ae618e405688c11cb2396c20a83670bfd07ce30b8249013e38ec01e86591cc2076448e41e7929624ec494865723ce07bc3b8877b0af9074e0de80810492027c71d82bb0726201c0ed882710521ddc77f91e7076a074c423408183ce06f405081f30cce21bc4a592370c360ae483b80c3047622b404088c283e7079c05081f3060621ba0f9c6170d561c520f3c0a10ee621bc30d81e7052a252a0f3c61b037a028401c803d0d72079c461823b06ee09e4456839303b60ae41a08ee083cf1ae40de80a1073208d494988230f1e0d7c0ae885683a700ec0da83ad19f60bfc6dc41bd8142027c44781bd01860df442e809f03a6092471d81e70142027c4478633255621ea0f3c09f037a19ec44586b90142223c1bc8877046601bc03a807300e220dc871888283a706f404f80a1111e221444481c710ba074c1bc8877071e4c94862867b1115074e06181bc838f027c037807306fa0b7c91b41bd813e06f444480a1013e1dcc44741bd813e21d4050888f110a1bec038806f007200f403980750c9a189c3018263110606f40ec885d0c3e20dc0e9837b05be071a0e9c09f00de01d40398071106e187c44188850ade43a483b8879045e08ec2f08876837b027c326806f00e60b7c04f80a1111e220c131862700e201bc01c803d00e601d40de885d0c3e3d3c41b81c784f221dc11790e2837b00f41628e608297180c01d803f0ca615e46d940e58c42181401c803d007e09d491c82b908be116c299848b23664a9a062c09f00de00e401e80730c4208ec16f827881630e6418b40a1837a03140f180a1018a078c0de853f016103160de86ad018a14fc26588db038e2342062c6ad0d3a052c01d803f09b6039428380c50b3d028601c803f01624c6c05040c58296205c3e781d30d7243ac06241d383a623fa0dec14b037a079c34e92a72602095a0f3c1bd0296) (q (ReplayFast.packedGroup 6 0x1bc01d8039007a00fc039807505da3c1c9858377067e38ec009889510e2216430982bb0462245c29c801511c23ef42b786a50e1e206440e87770fa249ac77f825504a623c485789490c564c9c0a5401580ca1ad401d803d1e0e020400988590022245c29c837710e2027c44a92270eee206481f4013805e06dc032806f00e21ad401d803d1e0e06fc00c809f06ee38ec00a8013002d00be368839f22aa004c04f806f0192006403286b5007600f478383771c7601c40398075106e21041c88d7080330e7c03286d10d6a00ec01e8f0706ee1c8404f9325037a21aa00bc16701b50046050801111be019400c86b5007600f4783837710de215c051809f111e0aec00b807100de00e40df81b719d9006605088c30dfe028400888df003221bc30a808112aa027c447808b213a244439788ec80330194175930b014202044aa86d10cf6005c00c807300ea02144a3863b0c3610cc3908cb911760c7c2e683e320d5005e050809f111e02044aa80650572005c061837711860e2c84e88ed1dca244200bc09f1c750046050808112aa02144a38619018a01d403981d301420194494808112aa02144a38619018a252c081893b0b4e00e401f90af00ea00641f2801700e6027c100863b0cbe23b4009806f019a15bc2148831111e0bec01d802f007a030c71d8ecb1cde36447678d291b9e39fc1bb82490af602fc1dc846b03e202ac461801102ea449a062c0a105290216050809f111e0afc05089290c06027c447862b0c9a019435a808512961a840ef82eb26160cfc0f189710d7a2402042c67b00cb028404f806f002600f40398065038e079c066808505be035c447894711da237c06282bf125221bc0ec80c11ac5035e04280e511a20214072806511b2027c43c82bf01ae01bc03982df007a00fc98440e581ae027c037807300ca0b7c01e803f018a0394435885d10ce0afc98440e581ae027c037807300ca0b7c01e803f01ca2214992930881cb071c07282bd0462079c839881923be3d1c93088e881cb031404f806f00e6019416f81c7014200f44909325070e467206bc065010a071c06b80e511b2031443588011241039606b8085038e028407288df018a21bc4008928818b027c037807300ca0b7c05080c502d903968d8907281af027c032808503ce071c050888f111221ec43c86a70c521f8442e80c507060392042c065013e01bc01c803f00e6035c04282df043902160f3808500ca23ac04f82bf10f5035e0f3808500ca23ac04f887b057e01bc032809f00e60b7c0f3806500de01d421484b31d1d021604f8065010a2224246806f00ea079c21484b303d600647fe83e524da027c009806f03ce03346c54085845e1854118841703d6071c03280a1010a12344a386f91df2206492680d6810b01bc032809f00e6021416d807503ce10a42598013019a071c01c824f04ae09341238ccc849f1854118806f00ca027c039808505b618dc20b807503ce10a425981c7014200ec01e8c591b6a397462a83010fd6488c3fa88190caa1c244a3422f810a0194050886b045e21ba123c03b007200f466c8cf91a060bfc146828b19f90216123824f07120304037807500ca079c21484b303d6004c04f80cd0072006401f8fb107ca021421b84651995093e1278065048e02844a38611038e1e2445f80c1002601bc04f81e7019a0194039826305be0194009806f013e079c0668071007600e491b884f06d206fc0db8dac84c700e401f8d7d086e3322123c0650142093c4a38611038e1a9c37c863700de01d40f38429096607ac009809f019a01cc0608b91048e3e3c40c88110fb2431c16f88bf1ae60e7c1428d7e84af0194037807503ce10a42598013013e033401e8256849f01bc03a806503ce10a4259848d049d095e0608d66849f019404f806f00e60b7c15f8e8e845f181c0e386f90d4e08bc3844247807200fc6c2843b199908be24686070c6e105c037807500ca079c21484b303d6004c04f80cd038e005c0398819102212d43e886550ca2168c117846f17220f4c94e859d050608046b5422f891a181c01d803d051a0a1c145929d187e322c5d98c27063e0bfc63641eb810201940f541f38d4e4a9a0f3c08100ca079c0f5c9490142255404f8895038e0afc839881d1dfe48a442c41e783ce07ac0f98efb013e0afc44541f3838e1b640f581e700ca01c403982bf06820d5c04f807100de01cc03a81bf106a06dc2e88c7b110907ae0f382b9038e0194050809f128e3bec59381eb264a0d0443581f3117e031446c884f25f63ba20f9c1c700ca02844a386a7013e222401c803d0f12476430086110a6609e495188d883d7019404f83911111079e03280a103ce251c04f888f00de01cc16f8647038e01c401c8013007e03241c88efb16960d5c4a588df0682181c7408cff1ade10dc0cd844483cf3bec0e3809f00ca191c0f38b2711120d048698f83117d079e0e386a7013e41cc40b881d0f9e3bfc0f3888b0682494c1d88887071237a20f3c1c720e6204478491532056071c1a088c103af1b447c041c780ca229c04f8875057e01bc03982df002603240e3889d018235d20e3c08111623b8c04086d1116105b61c1923680cb028403288ad11420204458863b013e21d43cb88111e123e0c44c903b113d0196038807300ca0d5c0e38081129a24b4050808112aa) (ReplayFast.packedGroup 6 0x9ae1758f2e84bb09ac12e44e38ff6367c0b88cda89ab05342714141828200da185c7030ae61b3478c830b09a913be706812289d333840bd8d9689cf04e40db84050925138e381812f0da242f217cc2f91c8605f40bf8cd485f333bc17c8da689c316dc2d68ac4880b19344e789d284e310141f4425f84be09c226bd09308b113560a98fd4896b05ec0be8cce894f0bac055449b8bd242621e4c60521e641ca164cb3b168a2cca04cc0ed07920b2406480cf004a02641f392f2892b093c23f4035806600d40188cd2892706440cb8ddc89231204202846c89070254242446f9a96064c6eb446d8c8e11ae24284238902108c1f3436586ca1a6a233c20f042e397a045c08b0e924202232c0a907763cb210dc04f0436020a22dce391aea064c6f644539c72062c6f641d983b2360472681931bed111609e813f1d410f2602583c88883200c84e905487e7110476983f31d9911061fe83ef1d9d10fe297853c88370fac20d44319b16064c6fd42218442089c055442d8c0a1a7c347442b858a0afc4f74137826e3662213ce271ca2062c6fd441b9a5a366c0c98d928253113486a40ff81fe04a220cc3c309c1105e6ff81931b2109e630f918704f110563488687082305240ab84fe881b17942fa845a881707c40e3420b8816082c10a82071ced082e2058e7104163a0a205c209042e084c73944019cf2081c742411d912204721f6c1b71c150fae0c8813987d6069c09c43eb9a8606b46e843038a821b1435583030e250f8e1f183eb1a4e10d468f43eb886e10e476443e39d8e348c21d8ed087bb11a42328d8883c7078c74440ad815a341a1edce5302ee36aa1ecc6b50ae61b5484743bd896e145c26f4001886a0fd407084910f6e1ed43d38741000245a214fc0332271071e0e3917684b7072414f804f081a3cc412d824d07790f5e85e8980879f1aac2a085250f0d0f260768082878f0134027805a8783128c24e8082877315441dbc55913510ebe2a4854d134d0d9e1b38e4082d71b240b543ad93ee057c4ae43ab9c2e389c1ccc64f1c5d0e5e36492890dd50df61528e6d0bfd0dee1a0830910523bfc8ea435f8d964bda1adc35f06b6287a1b3cd0d1b790d7e1af86d91ffa286436888031ede27c450d85c705b216b415f8e9686c70e7c851435f943a475c7d590211df6286c4f88a0906be0e7c4fc435f857e070c508435b8aa228421a8c2eb069a02aa19ac6bd0fc61f3c2b8858b09d21b72189c62704660b141c7847d062619c43f9842c86632044386431b8a6e38b215bc645047e0e740ff8fc502963e3404a82b6844b089411580aa8597031c165900086331b5c36a8e0c862f0b1415d8a32862b276c4d889bd1f1225fa189c2330c4e0b1494c8de486233d34181c5e30e3d0c061c585dc85fb106498085350f010bd610c925a85d307ec2e08ca685cf181438681199032204440e8f471e123bfc08c42df8d5a149436286ee84a300c401a82c504a10b761a98f3485b703d425942c1871e3d64411878f0e561c2c33788148023004436142bd8022452a157c01126410a5600890228523004417a42878022129a142c01111dd0a0e0088f1084ff00447dd427580223c2a122c011048909b60088ef284c7004475d42578022370a12ac0111f8d094e00887f0849f00447bd424d80223db2123c01105b908be0088f26843b004478e402d802200b2041c011010507c6382816883d7149481b41e792de0aec4af41e39a26093473441df86d20e0a0eccf0f035606646f541d391e6071e25b8f38838b184497441c3872e3b920dec5f1078105b634f87b881af04cc06b40cb81de032a0a5c39d0389051e35a9010826b1ad418d4119872e417a08bc6b51041040e37e926a806f00dc1f640e58d06435a06dc011082608a47e340d781fe046206ac0d51c9a06c46b040d5833a066c6c040cd867a0cd408791f6818b1aac81b83791f9e133438b40c389323ecc24091cf213d02fe9a284da814b070c05240ab8d6a0c6204fc2eb013d02860089180813f1b5c81a401380262794596853715a9004e009853b0a6a2722045c03101aa1cca042d1d3016a09b48af4081896e1b2439b407580f601e42e7407380221a2c37591ad04564012038c6b90d7e2c82037c6ad09b9019636486ad0fb500fe6e0817b1a2500f601e8e4d074e38fa01ec3ad25a500ee3ca8faf0e5a207429885d50e1900e61ce863f005f08fc157401987c645941f385930909005e008804d1e1900561068469051642043a6876d232d004e4d18539157d0046008809f002a0194175930b067e004c4428797103a3bfc8ea88348027004c04f8015071a21da00ac391002a004c03288b900221e5c40e8eff107a0bac985833f23a9005600c8065002e00541c5823505d64c2c19f802f108e47545ee929a805f0194175930b067e004434f861b0f2e343c40b881105721f3c784835b0cea1b7c2d18cb88033005c00a861b018a0e2c11a892510a600443cb88111e120d7c0af890e802b004403281470cf6006400a8b2724a2213c0b0890c802b005400cc0650cf600440a38013117e230484488b910321f448f74015857e0e2c008823500ca051c00a870d0e1214cc33792bf1e121e6c1d8833f0269005e00980650142045a00ac065102220747848eff06b60ec4171833f2615004e00886f900ca1ad4040809f00e2))) (q (q (ReplayFast.packedGroup 6 0x8460ba83aa8417164c6c541098422085c10581091cad038e07185848817029420585c089af042c82744d5a1221d3c24fc75b01fd119e7608dfd0356363a148c291066d033634c80cc8627181c18940ff826603fa22dc21308cd1136374918c888f1b2482142bd80960af2183c22b060d10c61cd8ff4884f18949914425982e06445fd441b9ca6064471644178af63af2047c391011d02ce8af80b287530e3496d403d807a0ea47454261998e060469740b384c202ca1f5c46f0a8a06042b743af87d60ebc4d48553136d0fae4e089cd0a8e26d2042c4e101090c468ff83110a9a1524570431195da154c58442719eb63d7c12c42658aea15cc2fa85ed25e1063615f82c513d9062e212919e82a705dc2c1413b827606440cb8dda827738240d18de6821f043c70581a31bd504e60778fea821f06442ce40a599e6394c69381711c5900de84e8036813341cc7f38ee6810b29e45644037806e02148bb80a522ea41fc0c94085814a00dc26684d10c9a021404c8310814b00dc04280f702a606fa042c085006e45d40428037014a41fc8bb8192814b250c042c037099a134404280998af23bd2042c099006e45dc26685251ffa19342e38569010a139c1b18168813314942b0803702a606fc2668079093e13140df864d1ffa01d42b7846f22ee17740bc83ab014e3c92042c40f0b7900de04c8037029a043c0978021010a03cc29f80b4810b19347fe8099006e02142e3855b1166175204cc803006e043c09c90a322b605340978099065a00843268769220a09241328321014904e604c8037021e03cc0a681be814b0f6c05240e98b52389a052ce691cf63a646e080a51c3d026601b814d009a043c7fe864d013202142e38139081e158407a844d0106048c391812f00420c84196822d1e2e3a9a04cc10f0c9a04e4207909d05b5021601b814d0e061b147d4812f0bda466a01bc0850a7e021401b8ffd0c9a03a476b855b013103a6087803701e6421c26b842703250216087803701e63ff404280e9031a3b8a074c64d0a4a3ff42e3803709ae109c20b8ffd080a06dc2c24085821e00dc07984d70e0613a477186470d1202142b440e38336065c6a0403789ae043c29280370ab63ff4381864d01c641fc8e780e9227e3b8c76b82a50d12111c84385c70315038e7fe864d0b8e10c201bc10f027200dc77183eb006e3b8c34486470272103c08784d709aa3ff43819025027500de09c840f021e149426b84d51ffa1934138907f0966116c21485c7089a105c2c280d5042a038c01b90130b2906360c683eb889a048a0c6c4ef227904ee40680b48273135c2b4403788360fac09c818d027600dc28244d79286043a1eec3dd263d09be1c2838304de02aa26ac0f50ad1124e2a2846f02ee0eaa087c703021e124c90486d1021a1c7c2f684d50bda424c26585788927043c29f8493021e3ff432684d7084e3b5c24c809889af19342928ffd0b8e17842e08405082d124e087853f0a4a043c3268ffd0b8e178426b8569095612647fe840509263ed420b45e182ae481432685251ffa171c0ab85610aba15bc2a2846f030217767fe81bf080a03ac6c881ad1bfd176629f8568892710142498e5489af135c2ad85c1a4f24a1220bc4171abd16166f581ad1ac112466ba81b11d15043e3268585021e1244368871f1dc617641884491a13a170204cc49105420b648e690470131170608785c1084f109c7c88e9c8b8316141b18169032513a632683118ad2148c97f410f8b0a17042ad84e924120d8c85186d10642043c0318311014e170e1c18ea689d3427432685c10ab6103c2c284b301de064c274880302d2116c15f83048b8317042e188030da23b8c3eb45c3a13a14947fe864d0b8e16142e0818b02d21c947eb45c18b82170c368871f0bb317b42eac4cb09a9170e7fe85250c9a171c2c284308b8316142b440df81be038474745858aba14942b081571ffa19340df920501d601d42b7854508de06047fe849104e214942c284051da516161ee8439133900fe01f8e4489af161426b45bd81de12ca093c1270d620e0a2ddc02907a1049e09383828b57338c0bd8d9889d316ac90e819709d116ae2d5819b032e05f469545ab99be06046ca45a9834e362a2cec1971bbd16667168dcd02ea349a2cad21b1c8916162b7817b0a8906566f681951d1510c626b841708b6193c21841cb83960cf2218c4311ca10f6e2c283db1b9a05cc6d145938c9e36422c5c16f1c3d098631082610bfd1486099813d1bdd145e26b83ab0a2e05bc29043a99c720ea4742458587b605bc0be8e2c87b70f6c7054583830233922bfc1751a2515f66ff8ded0c9e37ea2bdc64f1d8515e62f192b68ae33b446e581771c4d109e1508e9c8317135c1d5818b084e114c3278dfe8adf341c694864f1a4515166dc8dcf0c9e372a139c0b504e6457a237ced11d2a193c76a418d9ab611bc0c6818b1a7914c61349210832704e42988d530326377a24fc64d0ae6127c4594531831a062c6a044e3a4f2138a0f3c3e303cd14866dc864f1b9d114e2298e1689c7138c72945178756135c0b78dca86e30dc41c244d79e3638e2206c4d709961304264840d0d35135e03184d68907439c67b8167049e120a289c597067114160cb8dd889f3114420244b5896a34ca22bc5e50bea115a22fc5e50bea117a27bc3690709) (ReplayFast.packedGroup 6 0x44c4117838117f20d3c113417b8bea103c0018515010a10ec5b982db22f21512042c017010a4a820b7c0170ae6171c024827d03f105060dd8003194a050463c409d809215cc2ba816f02f601640028003078a115c2f685e5013a304c60684350cba021600b8573010a2b1c39d8acc844f14bc58c409d837605ec02c80030a5a17b42f2865d00060f141fc800508ae005c2b98cc1195e021400b80030ae610d404e8ac7159a1edc39d87a70796328a0bdc049002e17b42f2857304fa198c2e3416f8a2a4bba04ec435092d01660028cbc8093001402c4011809e15dc82d8364800b321c2a08011013a00142ad80170092089c84582b90bda1a2438f848b0a6617940b78acb23560c420b7c01f002e15cc5938627198213a4164409d80220124643855f013a1504187850e813b321c256802122c6143a024c0110ab60122008c011099a05ec2f680110aba005c2f2809d04fa19740b785e9224905be00b827d0aba17b42f2865d002e05bc892409d82f617b4008855d0bca121c6d7809c82f7321c00884cd002e17b434b85e504ca14c4134827d0a8619740bd838684cb005c2b985ed0bca121c2e388b30d121c7c00f851504ca154a008c5410021027600b85730b8e4492008c6890d2a15cc2ba856b0bc210040a4804900220af447985cb09f614a41f24011802205242fa85f708c20272200c5e10092321c00b8589080117862b59345009116267e98227844e41b2200c589061f0c3c2004589802e17b42f285730cc6171c459908b164d14b621a8cae86cb000c1e28573069e0d92200c5f70bca1b9443940178a4a100429686890bda17942b986811f521bac377878b003e001411581511fc622ec25882852356002400b892f11ca153447b44018ad61a0434486ef0dd605542f685e508023c82296c003078a1a542964401a40a198c9a842478b1223ea0bdc22125a101ae036806b0efd05be60a8bbd02de05ec5fc87dd16e502ae1758f3b00b61b5492d80aa834b18648538d690cc9066612384dc82e72fec60b8173197d063e2f0840080ff06940cc818f1aa501f603f807d0b9d1c460ba8d988a071c4428145e9a26a301225ac5e9066d098602d9103040105f625a817d04c10a56011801b004208f414a4725a20e1c92068ce4d1b9205bc71040cf81a24b3406745cd8b9a19920a9c15319aa05e46ce47258d623fc2391c6d7067118be33e862e872f3ca41f240738d9213f437684ff00a20e5c039408182d601940408407002d1b8635c90d90dc11c863d6871d8152020238cc38303c1148631f82cf090d04de290813685231b5c148470f9d4636ec0c08d0a8dfb3adc68981811b811bee70f8dc102ee3ada1dec4b70806102427d867d07790a3e5df8bfb02de305a0b8c171182d0a261448e8b1cea0a3c6ba46f98bd61e8236dc63d1c6e198a0b8cbfb02e22dd2280c4b70db5136628080a909b107462cb81d082ff1bb480b417d82fe05f466246f180a605aa289c51325bd098e27e805104c51bb633e868309fd1b0e68886c31c39187630f861d23f51ba62d685b714991b6e02984cd09fd1b161fd80568d8705d46df46af9b7638640ba8d0a8d43053c7ea468f9b6234040ba8e148cff053c083467b8d3e43ea33ad0570cea0f6a1f3c3e7142d13c627584f11be5154e2a9854d0a922b7a2a9caeb0aa62c1a33ac0b7259a02e2338c2bb1419199e271836919ad0f9e0518ac2805700ac1f34661870e0b6452d8e88892b0f0424a445d8952186422e4659859a18fc963465787263e7232ac7df209640fc502465394d22abc5848a3d0d4e14ec7a8464f8d3e2a2c3538b508c8f038468c46358b82440405246339a3a3b040c08dc885930b2459b462f8d16137a2ecc4990bb1185635c92928a0b1e4c28245f19d5e13b46f845e9a41a0cf22c5ceb509da37d22b7c5ad08590bbe31f82cd23f107866e0858b1c89022e1c1838505de078405540438086022a2a2c5ed1096122222dc2f3205911562f485f10cb9105e2f785f90909015602a8f928213116c0848e65041a3a0a139c4171d1502ce0598273017102ce22a80b284231514108856e88334bbc70684188c27380c0d18de08c1f16f470281af1ba118068eb8fab2149178610482131ce909161798244821308540844245848a0dd22dfd27f1f0916ae111805a8847108c2d591c8884718f424291c90b7e108a2eec4db08124062065c0cb004a46422eac6e70dc61a6a2dec1a30352378a0d2ce0b1ac2069472645ab880e12021dfc3bf1ad10cce07a91d3200e0cca159c64b056516a634584d88b4301ec964459d8d6a423a2c9c5eb05610d56175834d0d5e1b2c94f435386aa0d4a16ec6830d161baa157c2af0dd508e616e8fda805b08e401645858c363df22c1c5e90be2198a049d159016e474c0498484896b12d46ae40bd8bda179405e865c823f0bcc08f83368af705647d0411f82b2448c890822f023d15e6209840f0cc90b4616a8386859f0b3c168808285ab0b4c16a80828a8f186494a450587164afa1a9c35301050d961c0891e854716ac6f5408d811a0d941c1429b85460a6c2d044ef89a20f8a14bc297054617fa274c60523664322273c1a71ab10a267198289051a35b2270c1af036235020d5cdc91a3a05d471040ad815a36e20d0c4e1035606840d28d408357354c0d58dde89c336046fb819f1c41)) (q (ReplayFast.packedGroup 6 0x2cc0b886d709f6140420184b305b64bfc891842f007e404c01e40b3896e128c05984b70d6a12740e24171896e1b5c04f84fb03e2100c16d817081671b5c02f84fb0a0210940f08f3708e202cc21741c5813e05a421240638a7e01942b5848b00c608ac29989c7136e268431386c10582266411689c9075e1a7c21381c5138a052c4bb422d8d5a40dc365898b04ba1baa115c06300ca273205ec533138e091c4e640638ad608ac116823700ca15ac251806300be109408781c7019a3f1413e405f80be07c413281c70216115c01f40638546109408781c7085e078403191d306ee02f2151c2eb00be07c413281c702162d3422b8f2e84cb05a407180951fd6059c1ce8264845b15ac116822a84cb041405041398272038a11bc56b046e08ae961822b084a043c0e3826484bb168c1e442378ad60194299822d09162cac5618b2f0862109c0db8a4b164a49dc1488c171c8a192c76c8237019611c412e82b0814302841514265825e10bc0109078845704b481e80e2825b03bc7da40a1835e3d52032c12d04ca04b42b5806509420ee414a40658a7e1624096856b0a6602840b5836680a30194718822b00a1028605082958a9e26d20b5c16b0e4240dc02940a18916128c95682950d5a1b240b580651c6238040504589825a050a14ac9a513c6279c21389de8007000c14a4585800619fa2bbc0030d4115d60018fd48167000c059433380060cca2b9c0030b09154e001859c811b000c046429780060a5a2a2c00322fd102e001840a84bb000c12e44658006119212fc00304bd0df6001837c87af000c1eb425b8006096a0e3c003038d027e001809e83a7000c0e9454380063cca296c0031e7914a600191e28533000c14c4517800646f20a3c003028d11ce0018472820f000c083447b800611ea287c003206913a600190bc89cf000c77e44c780064092053c003014d12ae0019092893b000c782449780064192247c003101d123600184c68913000c7ae4487800617fa23ac0030d350fb625884af090d04b62a8812c845b15ac24e84a3090d04b6096856b045a153c580422d836e127425084a3169e121c5a880d1255a2d242d685c71ca904b629f812d02d2057c1f6412d8aa208b40af82b50dae3e2c09681b71c16391422bc167202610ee04a80d4845b1544001856b0946128424e8705091614cc243843b096e1b5c876809f1f1613ec2e3812b08ee11c423a83c101aa0e74190832d0cc24a3412f825d045910ee24484570c9e10ec40b87cf05e6057c2a581b705fa2c4c58a8e0b1c8a19cc213843106d22c3c8fa8a408913152c55d44578c22103c0db88191c8a1ec41bb854b08ad121e12b835e88bf000c8724457941e2aec05192648877193c9538ad3203e2a22218d2872191103e82590c9164d10062ac8a9502ba0b042ed930284c704b413143f987120dba1e5d2751c150f1e313862d16810b9e17389b7137a265c33c904a85cf152c4e3899905ce200c4bb43bd800643e21b3c55106cd0e062a889c486cf091c4e34365844220221aec63f232509f62ab865280ff01fc1b340d181a209f21a7cb2b0a962c4a1a3c4310cd219bc1ae4331851e01aa13cd1fb04f10c462a889c8861f0e3c4cc422785da089a182c6bb068616d436f42c9833a3dda15ed003207d0a4632a881b0ec22cbc1f38a170d3e49ec81781b7153a292c931818684fb2c5c2a58b3084f345e405b80b9004201dc0b6416f8aae2b620b6c12f032505160b787ac808f1a7c95388170f9e20643e8860521fa05b4213921724a6011c103848f028909de2a889e284d3153c4d942658aa227a2123c00313921a7c95388111dbe189c35c830903b605041c4839b12de12dc4cc82b71e0a2714202923e845f177c19842278d0a1a3428086f4828b0514362421b82d2086c54e92751c4d086e561848d15e107e6082904c82f715442ab8b0682df000c0a88fef0ba9050e99981418aa2155c4db41379ee60c12068c551256103360b48718817b0bac8bc8193064209bc135409d8a2e02160f08531085d02063098191032e374a00bc0170c1e065c6ea407d89f613f4369807d1fd901fe0ce81b11aad01b60ce860e809f013c03684e71c0901b60c8819b1a9101ae001842f00c645e48bd819280c710bc0689179009d0166001917a800b0fd40024051810238c2027c38900fd01261e382908083103c1de401f867e04da00bc1910b79004634580cc801317f413c400183020002001c0030021001621b80e1230a3f2c24b40038012001400183c50082115a008c0590012000c2f685e500921584008865d0a5a0212008c0170ae6171c0048561082602f2004c005002e000c1e28009009e01440358063002210a422f8c15028605048988364802300240bd816f0006007c21d8b73013a002400b806b0bca17b403380510bea012c244806d0966004432f417b8bda01442fa804b09121a54344931d002e01ac0268bd917323084651416f8d2a1a2498e801700d60144027804d000a15cc65d8c45194224fc123401f802e15cc46e88d70b4e234a004cc1502de01642f68049013a103c2f2817b0962128432f80090a2a149c13b821b0bda1a2438f801f00060f142b98381069e1d9c58c417b800a000c1e285f50bca15cc2ba817b1f360e5c0bd84ab00060f14002845f0852103c2b980630a4e0d1c14382030282) (ReplayFast.packedGroup 6 0x152c05840638a3a0514379822b02aa018c9028664845714740a286c90fce1a0c43f810900c7147436481450fce1a0c43f8062828b1b2411381c125ee1c7425b86ad0d920512113c5250a7e12a42b1422587224b7210dc51925d907b693a8a9c83c300f42b341198232167a0ebc67b238d05ee0268e4682db0bd41a84103846a0c04335866f020614120b1c6250add03b616280ed140e0afc40189ea81db0b142a88a0081871c1404f40b7816e030c55d40b7955e42742a78aa28163030c55d80b70e0e200c05840b781862aec05b90e1156902de0618abb01da02dc55b40ed81da298483988170f9e058c1a0925315660adc8158a2e81db030c55d80ed03ae2a8a076c629133e0bb4302816301862aec2cf8819103a1f4477f9257145e19247ec83a106ee1c9c4ff8ab7058a1f8490b85a301d9058e0618abb0d3e1a9c55b8a61069a0b7a097c69f0d724a42084c03d0ac903b62288ab2819b0e447c340c38aa22aba058ca8f145e2ae4558860b01862adc05880b71575030e3058235211220447848fa7155d02de77d8aa30a9e2aba04ec6c90d5a12dc23a4035806a25d42a58976806b25dc01a8551130500d604e897721b61c0c21986cf12fa181401a82e30a1d02764b790db12da0b944bb8551130610cc4be8605006b25bc3548163201d007e04e86b10a821c5c05b83790e26187c88387730a46149c2928515019a18d42b09205037e030c03c80d3224603ac2d083e303da001c08484d107a202a4387803500523dac1ee83f3130215c4108801f03b9033630f861d0ce9030e04e86b10a821c5c05b83790e26441c3b985270a2a18d40df80eb1c6e05ac01b8abd0a9e2a9a05bc5150a821ac4389861f220e1c0429381690186131c05b9057004205b2061c09d0a2a05a42a086b10e26187c88387730a4e030c07680a50ac206fc0758e37025e03340bd412f806e04bc10d417b956a152c55e40ed81da07845018037140d03b65098037142d030e04e85150a821ac4389861f220e1dcc292850701da05ec0f080c3142507860b4817f8a6e38b40b083ac82f728042a489fe81db1454292817b0aa203b20bdc09d02d2150488387730d7203342a890cb1579033605180cc81db155c58440cd9a4e33ac05281770ac213bc66e40c393ee28541ad839b104902860b0831a813b150435887130bc63bd428a8142812709dc4e340918d460d04370408d893214fc95985630bb2149c2308080810b053c0a4817e810314fc24c841d0186121471b8f290bde17cc232920e80ff01fc39d8a550b6e295a03fca510dd2293a016c23d005900fe01f803d06c61b44381870702d2149c26584c10a8a029c1c18080807f14fc01f406ba4ea266c0af8a9c807f00fc01e87070982133426484cb0a6605bc0a1855b081e204476f808500d605ec04684e70d6e0e547ad406b828601fc38281c500d606dc218815b1ca2393c15e8a34810b00f4291855b010902360b480cd03c210bc147809d05d609bc1ec8306810b1c1c26084cd0996050c03f8085073a456c050407f82d20cc201fc03f007901b636a8338807f14fc29180930a4e133426081430e0a132c036803f0476479416a908300b245e4071403f84f200fa036c16f0ab614fc29180930e0e149c26684c1044a01b428182d1117605aa036c1430996130426684e70daa0bcc382808d04d60c8c8f28f3f012201b4805807e811b139c36a82f30e0a0ddc0b5806d80da0234076822105ad089638282ef1de20b3c04683868127133429f855b0e0e05a404983a502860a3c11340938a46130426685270ab605bc38382ef0a420b3c1c285e70cca02348b88ea6811b199417583d9044a1732042c23f010a0784217816b22f2192c158848108d63d4c049859b24320232113c08503c21be42c183710ae605aa050c14301c645e405041fd8af217320e2c17b069d05c672681971bed018e25884af00c505be292803c80db18f4235401780da005a0b5c2b502de04be2a882b481eb0bbc059c5291cda3de2006c00d1b8901963218fff21da0f840fe84bf049d017e2159266807b150401e4041836e0e34133403d807a188c02f80b300a215ac01e810f00ca1c0c0e3909d21460c8429f87030a6603d404f804107064bfc75340f585ce09a44e54065a042019481b83210b8502ce02f816880fb13c42f8406581f61802028c0510ad600f402f853f0c4605a44018f7125861c0c0c981c7085e03d405a82db00420104097405f86c600f2028d09d007b00f4032856b00a202cc02f807d0ab22bba03ec53f0916128425b92ad165a2b045948b23078e181c2d692bb0fee1fcc3f18edf249e0c2416483d30352395403e8e0a8167017c29f816a80bf00f40684051807a0194598403d8ad600f42508065038a15ac01e84a100ca14cc02881710166017c35c904b10223c24200417182e215ac01e8705094212bc25b86d7013e3e2c28084fb02560a1417483e5004a3dac256842e80bf1564576405180ca01440b48a9d036e0f2a028c1710ad600f425484a109620194245853300a22bc45978ac3036e412c3088e451032207414887b11dfe0ddc8db8a75078a4c5c113805f07f107161db89cc82e315ac01e806509420ad40b7c55902dd02f67b882ab06f902ce2b583ed007b14fc01e406384ae1bca01ec03d00c601940b580bc807b018c2b584b702d6)))) (q (q (q (ReplayFast.packedGroup 6 0x15a007c10d01fa0524644855f041e387c0e9810b1fda413c68986fd1d6a157c6e0813f09b602a425b844b08860f342148287093213ec1cb8203234e161c0fd8d7b1cf646643a187530eda046c00781f4841f157c644815b041e071c37d420f8abe043475b80fd1d6a3224107811523861d640548799085210fa086c8f31c3e04340d38d7a821b45dc6e088f31c3e32242208143098e15fa07ec55d1d6e14544798e1f0ac23acc644898122ee03f408686fb042e3ab425586d10285085e8bb8dc10a5e10d429e81a90f9a3aac3a98321023604f474c420f838e370204dc09b06d908260a4846083ef3a641078e691d3232241048213042e39ec74481f71d71086e1928e7a83ef3edc12d82f102423cba0edc3f107ee3ac41dd8eac83a31b3c7c540a9896e02a20ddc29d089d06e634f86050c6219420cdd2c30f5d05ee2ad82f48283012c4e640d78c560972030d07310221cac76f806080cb01941ca862701ae3d62032c3951eee019401a871b048e0592032c14100ca0ee20a0c1db01af1b041a840658aa20e4c0bd406181ae018403287f500960e542a883091eee050401a92410c0a06ea0a0c55708c60a04198845f0629035e03287f50c4e05040cd839501ad0506302804b03710186313806102820e3c03287f50096035c0cd8605037306e42a681bb92ca44644e541b98b1a25820cdc65124820b020a0c559132901860308551028205ee7bb8309138a272410f83e102f64712030c62706a21b0403041418e360ea206bcf77135a15344e240658ab215442ab89b713520e547bb848b0702087c03240618a920c3c7ac404b8282012c06b8587080a012c2d180d70b4a018422389d480c3189c1ca80d71eee209c3e88f570fca16444148eff10461cac3bb804b0b5e16c42ac85a300c21824162870710261f7c3b2825107621a740dc81bb067e346410d84290025035e1ca85590096168c03082c50c4e066c0e880d703ee0ed41d881b5067e0b4410d848b0d3a46d20fbc6270f3a1e6c3958edf203a3fea0e8c04b0b4601842ac8447033726c481989da81af26cc81989dc809715641ca80d70c120b1412c87f31dbe012c1388f770d820cc41238995056e26b206bc609058a09643f987fd1dfe1dec3138035072608c4149819b0cad0186030824903a2168c36c84f880c31ae430482c5072a09c2005c045041e0bfc14f80d700c21d5400581f686a30cc44e086d11dc6269c2a789b681f7193415f80ad208e4294902803d01f615b21a7c24903a10cc62a889b6860f07c40358bfa86034b847f38ee885eb157c01e42ef8c8a08fc1ce81ff1f190ba62db842c848b1dcc76e8fc505b202b476e8fc500be1ac4122855114b50206040816a848b0e7c12283bc85cf4894902426587ea099211ec5510479039626e80e509b50b9629a804683a3193416281d085c7199c0bec1b102f90b2e32582ca85bf0554790920501d644cc800407f8c9a0afc03f4219843216aa16dc6d70aa50b561ca837a85a31474084404b8c4e012a167c05f03a10b26395859e8583168c2288034843f0f8410f42bd8be617ac077848e83c30afc056401b80360782084c01b021100b600d802c80cb006c032403f803600fa028c01b00a100f600d803c82df006c0b7419980360662122c01b04890ad600d92a48473006c11c42af80360aba158c01b06a50aae00d82ce8547006c16a42958036463a06dc01b01b50a1e00d828684ff006c13f42918036455a13ac01b04e909b600d826c84af006c12b425580360952129c01b04a5093e00d824e849b006c12640838036020a147c63b090d081630192c0809711f43f982048037012c00d40a9a142136c05484fa850b15642a78b3084fb39340c88e20843f40cc7ba821f0da6190c9349053255212fc28f849482f740cc7ba821f02f604ac1e0806484f30b6452d80ac84ef0aec4b3426f8ce228fa134c2bf0069099e53885511516153c2a58a651e9229aa132c4370c8d090627e86ed096e4abc120425d900600d2123cf89070108ae3588f450e023f740e385410d62007c1154237939215444f3422b8dae12dc26c41d185b202b2034c4b70dae11d2033c7c70e1101363059088803b19f42d4401b809a01a4033801d003606fc0b38192832b0fec85941658772037e14a89cc8057101c0e88597005502b60b2822b1d2214540ca8ded015a3a544798e17046e36e40bb80de847b29a42ab8a74846f06548bb8dec8457141c0b280ad0ac603e40ca911b1bd902b60568e910aba0592056c1951bda01346328507007a02b427281c7032a37b44798e1718ca36e411b8d07098e08aa11bc1951bda23cc70b817501bf06546f688f31c2e037c115c1a71ae9037e2208142815b06546f6804d0a0e00f42af8e8f0292319405681d309ae341c06f84611b7204fc01981951bda001c2488321065a063c36240ad815a06546f6804d0a0e00f42af8c65038e385c74783fb020236e2056c1951bda319405684c71aea135c0d38e16815b06546f6804d0a0e00f40a484611d1208ac0569013092108ae0ca822b1bd908b63a188c50a1906560ca81a31c2d06560b481af1d120da474541659c7206d40b28453032a404c7444165833606440ce8d751c2e3a2c085832102c908ae63281c6820304043df4165812a06d40b28ea68007186c001414582561b5c28d84fe8163) (ReplayFast.packedGroup 6 0x2c2808140813b00440df80f901d633c402b829106ae481404e800b0de205062f785f90e0612140b5409d8282027481c80e50ac6113428e82110389050618192d90ac638dc0a0409d8706054a008c05706ae000429281bf01f200440b4836b03e21b2c24685628023015c1ab81bf01f24b54000920501d602dc2ae816906d240841b581f10d960f3c356809d00221f041c38161005612040b54161a04e05aa0a8cd01030236c2072c0e5089a19920a0c51d02d504de8648a7c820f0efc26d40b1820e02c4561413585d604d2091c703051d02de26d81230ac214544a1845907c602dc083854b0aaa2b0c7718aa4820f155c05b40e581ca018c08384a11e4203dc0758422820f475c031816a81cb04dc084401d803a03946aa401d803a0d7c2928533096212bc32d82b505ba01ba072c35f003a149435680f702aa1b2c157401d86be149435685330382089c083801d0dc603940f58576803b0d7c29285330382089c00e8664820f0d7c29285330382089c2b6801d896212bc15886ad01ca054408382390b76007209bc4b1095e095a08bc021004e1b5c131410d874a192c924833901ae11aa062c10d018a2c2a086c143161a04340e286270c0a0d1c54b81170cd21afc2cf8b05103a0adc77f92571479045e586810d038a045c092c3952521045e3528b02821b2c341ca8b03028600040b584a1021a06d431e87070f2e206c40e87611dfe0ecc1da833f057230c48fc8665016e03b41c283870b4614ec0c482ed022a045a086c03f0ad1031606287730389031688c80c5021a46bc05b86cb161a19341ca870101da0b141a78313015a2a5c2e4839d020e050c90392111ea9031608691af016e2c3481880c501da0c4c54b410d961a2c2435c810d206203b48658142821b2c340fb82d5028503b6076855102fd03b650b854b141d035e153914e814b0e14000406581ae01942a7896080cb01944b580d70932371c2a5896303a21454104810880cb441c4b4835b0d4a03b44b380a500c903b629f80d70a9a1f244b040d781ae441c4e540d781da271c09289c912ca035c16282e91385035e07689c7021a035c4e6412581da271c4b28141220e03b400081f90f660e12086c0ed138e012c4b240ed8a7e1f240b286191e9a0004870838481730e0c00040a58592208a051c499256502864c580a10aa2264a050c98b0142152c4c440a19ed2178c0508f4d13210286219898f1f4600d415f8f491316261c38d8605020602b44c2904701421474902801a8143264c13386d11f060e7c40181370c82263432681f9057e49f40b1899080531ac402087010aea00a4204801c80bf33c400f85be80530104092802909761c92020c6b5256a0cec35983790e26185c0fd805f008227ec54980a3036e043454d81690a6e339c82b8e08808302942a880a503f61ad4389861706761acc02f8041140614dc0b092b506f24b8a020c0a500be07ec35a87130c2e4ad41bc86b302d201040508803213a0c5c51981c3154d01060b08ad30a6e0102052c05f0d6a1c4c30b82fb14de017c0fd86b50e26185c2f192b506f21acc19d870104662af40868169014606dc94087950ec2060c00f8115014a16fc67884e2814b0ccc05c80f10ad9017e0fd86b50e26185c95a83790d660cec076805f02d2029416280bb1c5a14dc115817f8aae282a02fc33b040603b40fd86b50e26185c95a83790d6605a4052820702fe200c02f420782d201ac18d8a16840707ec35a87130c2e4ad41bc86b306760b1410140ed8d660cec07681fb0d6a1c4c30b92b506f2080e0b480a5815a17242989205014907ee0fd8701013e050a0fdc33b0d6a1c4c30b880303f30b64056803504d209da0fbc71b047907d60a582ee831b063413741e3898a0c2a042c1570109076e2fd82bc828b12dc0a2419f85ee009c08584b4832f1b1c28940db81b609d42b141958d061a4434c868b096e0f5c19b401189be1bd4008415382a61b0a070c0e1197e131a094c5150481038607080a4823711e41be82bd08e504360af815d153504063ad819481c317142cc40bb82ba0eb202bc0790c19003e0ba9254801748ac365858480030004007858b0016015c0008eb5001e37d407e8dc10266143424f87bc80af000475a80fd07f60fdc1ff81db1d663ab475c90d50252112437e400b8016003c6fa80fd09aa3702005c001001e162a000c057001e37d407e8dc1026600cc0228c8902ae15842ae8eb31d6e4a0c0d181af01d6387c75590f7098e469c05d82a71a261bf423180ad1cf6038421c8001040e346475683ef07fa3ac475c90971a123a6473481e3001503f602b800f1bea03f470f810101d6067c6bd410193c2015a07ec00f1bea06b40fc8d7a80af391400781971be9003e02b80fd001e39140c8915b1c3d03f600780878a2a006a02bc01b001f32240e3800f1d66015c6bd846901f9015e02b8dc11912131c043857f1c3d03f607e8eb51b8204fc0078eb307f605240df920501d603c40568d7b1a260404755828d0086084c103821b1d3104060568321065a39ec0c7828b0085015e07e810d09ca3ad40078eb307f6370402b81011c3d015e07e800f1d6a370409f8eb307f60434272810b209e344c043822d00ad021e87b8ef125cd015e0078eb301c203f475a813f00660fec08684e5000e35ec04381b1230a3aac756832103ee)) (q (ReplayFast.packedGroup 6 0x15c678800b0aba055c0088295037e1bf40a880eb02d223cc1b484670a760204561400b81622c340058b2f0d7a07dc34f8cf1036a02d407385a3009a292c0668a17238e075c40c8817102220743f287cf1e123bfc97086df14ea0cfc01c82b905560ed40528149029e0e2415b8f3b094e1084317403980720e9c056403981b2092c01c8b2503de13ac2c740d9953a01ac3f740cd809a292c0588b0d00162cbc05a80e70b46193435e81f70d3e06d448a89190492033440b8811103a1f3c3b18eff0dba4b8436f85090a1629d41a1922d153a01ac1c683b5058e036427681b2819b002c07e8b2e809b02c4586800b165e02d407385a30d7a07dc34f81b5019a285c30d804d03ee1a7c40b8811103a1f3c7848eff25c21b7c94d922914ea0cfc54e82b906ee486411d826b22ea09ea073c1f70d3e06d407e8811103a3c2477f80e714960e44066929b1dda285c54e81c114e9039e07e881708a22c9407385a7163903f60fb804d809a2c72073c451164a1af40fb869f036a1f8c3e783d5060a1b7457885090a1612841ae8a17238e206c40e87611dfe039c1da838d153a1c1411f8fc50a2e056c561853b1db5039e50b8af10942193448a891905720b0c2a381dd20ae0f9c69040b581622c340058b2f0d7a07dc34f81b5122a24641198b2b0b3e206440b881d0fca1f3c77f8225149602d42288b250c4a16b492c8163060a494c19a81b901ce1b7205accf100ae1742005c6cb0a4a002c97a40b182821ad425b81450f5e06fc075809f093a07c420b806b15e22df42348bf080f706dc0fb82490002029460b804100f22cbc34f80cd14963f141ce8e4d00f602c40ec84d7081502c626380950b8204840b3407b982e00f401f8183035e37aa03cc525003500464f0807b0a4a133426880eb01ee03c407c807901fa0f8c8369177099a134422c80ad016a0e9c0f1801102a60f740e78aa9154e04bc01b8aac8023004405841e389a61b6c0b581e303f902d66f781ad1af102c605880d0804b05441ed80f1016a009405b92b902a20f6c07880b5004a17742b1415182a216620e1c23f2015056620981590105007e00f81c280a3007c02840d1803e0342045c01f011508f600f84f68473007c1b74013803e004a119c01f1c9508c600f8384845b007c524422b803e272a114c01f12d1087e00f89be8437007c4d94217803e2cb210ac01f13d1084600f8b50841f007c52f420d803e2d22103c01f1621080e00f8afa83ff007c56b41fb803e2d3a0fbc01f166107ce00f8b2883bf007c54641d1803e29ca0e7c01f1555072e00f8382833b09f40ce81a91c1506460c8819d0352380a0c8ce410322386a0e2c5150079060636784331ed23e8c7a48ffd0bc617cc28a84b721ea029c00f838319e2485405284bd04f603c488d4173895218ec96382291f2905460a88da3030233aa0b0c4d7024f05cc0b040e3890213d4071411b882200c2052c01f014902e600f80b8820f13a4904406580ca257a05ec11b0179017e98c8a228077204401d4041803e0e1a014c4a11596462c3ba401f803e010402f401f8d623d140bd801f0052041c26e405f8a82007c883856d0a824574093805f0489036e2b485630b0611540ab80da80bf4b5402f40c58aae154406241c3850a2bbc2a88b008083150402041c186ee0002051c53f014506ae67880570b9d06360d7819d1bd500ee385870d0cda19bc2eb803b06c1062e7bb8559163e4ab457541898346069c69f4029803e15042b18567029e00a20c1c4f305b505fe29c822e82f31c8c1a4834b010505de1568289006905860e383da82a70fa47fe816a82830514018400982aa0022005c155206e002a072c1a30292338a029c52b20b244dc150861b0a8500c602980310a82441c02f403180a6002c0df8cf100ae0a44004920501f203ac05680e500621c3c6dd80011d3e35e4685855d088a077c7508e9b08d20fec1468043031e08541068ea51f6e399a018c0e501d60504056800103be00c41d38d80806302b407c8031074e3af2018c0ad042603ac00380f908d20e9c6e4813d006218cc1fd855d1d7d00c601880d303ba19342d08272828302b400081df074e3472072c0eb0d5e03940d3814082a305e40bb8cdc828334d40ba8cd081cb02b410980f922e603ac00380d31b46354c6758033027a06042cc855d1c5611a41fd81dd0c9a1684108405380a64b540df80eb01ca04de6ef81ad1aa50396029809d834e068c6a0408f8dae418419b407d9f4a0e9200ccd51035a376a008cffd1e9211b2006c1511d0d002e36592f7001348146788057037e0d5c14880f901ca004404e855d001600243658cf11006408481c871f213a0c0c7fe83210bc617cc1c18dc507d209ec347807d0319002607580f9003202e42ae80eb01f2002400c80e5088e003409b808f035504de15681ff269d003635580eb19e20c8418f83a5026e1c541bf82cb001904de2f185928033117c004c53301ca1b2c678833f036a07140b582110902168c37380090e0a3f1417984e707ae00ac1e1833d00320e241a783b301da1e7c3ce904109361bdc39580d1039e16040f98136801303940e282110dce05ac71b86cb01721c0438a83d706fe062c004864b074a0682004c6e70d961c041eb91af090233c4242846b05be00242cb83a50395002e04e805706ae1b2c0df80f901d6) (ReplayFast.packedGroup 6 0x704005817701ba00bc00f40f58e0a03d2017c363042207040ef86a306820adc10687050a5a192c0ff80f524a6181c017880a81bb01241b1800b0382153c15b80dd15fe2bdc53381d515e5037602483630016070404685390e16152c40b87cf056e1c1406e8a6d01fa2c3c1a086bb24a61b7c05985a303f5037632587050a5a08ec0e0808d00920d8c00585390e16206c3b0925d022a20643e887b1056e0bcc1ba809f091602cc06e81b9040a2cf206ec48b15a210f41e2817b01b905de515820f14ba153c2a58a3b14824ab452c81d514a50126179823b06ea3dac1b181c1044648ac0bb8095041201240a141778446015c0e0922b05e608ec1ba90e706c608942dc88f302ee059495690270401089619b86d70285088e06a82f304760dd404a8167021602ea0c5c5230a4e062a0dcc6250b5a06e20bec17d19ad086e1cc80a8843305240184207834e06b46e9420382ae00c20fec04b045103ee14080fa83d70b140f580ac833714e465f40478c9a011a08bc64d033500b608b802c83f70d74016417382e600b20fcc64d242907de32682ce835719340d54029805200b206dc0db0059007600e802c807700ec01641f3a58a00b20f7d2e5005907b632681f883d7193490341e78c9a09e20f1c2270059018e031802c81eb03d401640b3816600b20eec64d06c9075e22e802c834b06940164003800600b20e7c5cd0059072e3269242836b1be401641b38cb200b202ac055005906362b9802c83170a8c01641898c9a0b820c3c64d14b506161a2802c82ff475c0164179894a00b20b8c8bb005905b67b7802c82b719342e741598c7a00b20a9c63b0059051e31c802c8283186c01641398c3200b209ac64d0b91048e254802c823f1284016410385a600b2073c65d005902a6332802c811b1a7c3538266808f00b405480e70aa2156451b808d255a28c45218035045a2204272853b008e117c52340e7815213941b1802d041e224c0738a5d1496153c51d808d255a28d41728a5881cf117c054c363018a292c2a8854b1481028e1cf806785e608e202fc2eb02f100ee31d92c6805b039c02f802d023e057c073853900be019c01d80e70c162a7a033c11f01ce14e4051805f045e152c0338a988147017c09a811f01ce2a844f1813902fd017e09a811f01ce0d8c09189e3103606dc29c815f0ec2152c2a78185030e2c4c57e8115096e1454051805f015207140008377020504e609a80e70c162ce209ac551023d048e07387971671047e09181351046019c08f8b2a82472c1c091881102722a6c1b181408247048c07341399e1204e40a0c557165504e61ac80e721460e8c522929b005904d6073872b02471e5c58d411f872a062a078c5f9049a43340de40e783e6039c0f980f10aa207ea078cf49040e03c40fd86d11dc61554101411b90061b4417580a7206e0d3419c84c502d903c62ab8206807f00fc06840b785fe3592055c4e5260a0caa052c0ab0432129a049c3eb2346124a008c0010a4a00442ae815700ae41b41ab837700f6250c0b4815080eb428c1cf807a8023048c008822302ae0d5c186800080231454091801100ea0c74191855d0ac2055c9028f212456029409a80f106b21c141ce8369081a12ac0a8811e80eb01d407b852304fd01d603a8349016101d6851856100ea19940ac811b02d501d6091815706ae0bac008855d0ac204e404987a9037e250c0f880b7098612ac1ec8319064e01d424083dd05120ab41f58a388273428c0a14123869a02c2090c5ef0bf616ca08fc1e70159046e07b80eb0db5046629c80388077177c01d4117a24222ec25082530af60422081c6d7023502fe29f89d923a2042405f845881db3f1403d40bb831a05c2039c0eb00e5027e36b8483097e042c08b8147023d021e04380ed096e02c435a86d7013e127406f81f1005a02ec5f440df8462051c020409387b63c4c0a84087a1460e7c05240198312006203dc02d00f6086c2a7822a80f7427401682150aa208aa016c02d03d602e2016c02d00f615444d4855900f7021c06f802d805a029404988030072040c03d89a482070c1c2964093820602940168121071e04bc049861b059a22ea049c71b0125040e11b8087900600b609c802d06a2019e0c08086805b04e484e8121006a029400081cb014e12e425d802d00ce182c2a589c280cf019c4d881031391019e1c582350dfe1a7c2a590890232019c4e389a9103219dc30d81230c6e48d209cc121006a04e44f389d70c1601ac9284139806a0c44090838b0c2a208c2a8872b0f2e270a090c121132a153c4cc4121a13a266c2a88998805f1f943e89259242e07bc15c802e80cb2594114853500c903f606288031629031638d80c481cf153c10140d983260da42ca40cd8272043a05ac1c31fae0dd2058c041000102661ce803480f708544f3869f2602207477f86110a6a08bc4cd854b138201ec0ad8fc5006a02640e2841a81330e440da809905720ed204cc0ad057e0aec4f1896b0c3622ec0b2407b842a184429a822f13360bcc4f3869f0a96270436b870505fa19cc0b2850f255a02849968300809b0bcc05c4039939a002e005801b0a4a2cbc28381b70016000403d8a170072404c70581ed06ee29d41a08e3f0642043a01ccc1703ee39341c68391153a292c1bb82b701ea29d45928b2b0d760262005c1f70162))) (q (q (ReplayFast.packedGroup 6 0xa401c803b240a1ebc01285630016060c6a04039800a00540d181a7002e00e4902803b8292350201cc005002a06a40d38d81002e33c402b803102f600940da8005000600e40a3807d05da001400186b5002a068c0d38029002e1b546a0850f07ad00e600b8cf100ae00c40bd81ce804b3ff40e740058062005c02b8cf1000a428c7fe8053039e05ec00c4005802a00e400b80eb037e055c10484fd0052131c07280890b8a015c0d481a3004a37dc6cc817b00a605d46fd81b502ca001423d83df034a37e201cc00b002900c601880148007005401880150346069c0148017005a0824001403182fe018c005402d8172015c9158013008234ec85c8d77038e08640f28d31016e0282005c143018a057c005402b810e08a200cc0170b8a00a426380250032054403a4025802e03ac0df81570ac617141048029098e060427e847702a2059200cc1430042038200ac01719e2015c00c81490522481414182090052071c6a980071c4e368c056802b19d606c423480331c420c841968e191c26063c09e828b002a099484080431c2238943a583fb00ba38ac2ae81508033006409b401d8da205b200cc017003215740bd803100ae00a426380eb0b8a1ea402981bf026238ac0568ddf19d638647138da309da011407f82130201006600e8031002e015c678801901d61104012814302ca017c95680d6804b005c07581bf08820384042802181a2031408c4019803a0bac35a8029003200b401080691ffa03140408024805b0bac35a802900d2008e03a81428043006400e82eb0d6a00a400b8069018a008401286d10236200c84e816d035607e408b83aa8043020408d923b005a200c0d581f9015a01fc717401d805202e4001802100261b2c00b85851f8a00740d68dde803b1b6400b8d371a5a008c00c801d03f2011c15f8d44804704cc0bd855d1a9a353c1fd84ed0a21008602082071a8d000e05c82f31f8a028c018801700ae00a407587a920aa03240118021012e0dcc020801300061b2c023833901ae4ab41368621018a03440a18025086100c60188067017100c600b81a10f5203ac0df8157011e016c2e290a300520bac13584a7014a3cec0e48fc505521a2c118811304be093c0b5402b9c4e086c0564029807600c401487030d261a1c382801719e2015c0158077082a05240aa816b01a20314086803902f6066a015c70501721a4490281bf01d600ac5be81ad178500ee01487050e06005c035815f02ba1c140628559082a2a543d781bf01d6105a018c017006206a40d381a3179e08245c64031802e2fac0d781b1178608245be40298e0a01ea00bc4250036005c0278193005202e4292801e8053053435a8183065e151200fc0130161005e00b81c7021d005e00b801f01721ad4014803d202d00a628a8016803f043c00b801f0a3a004c014401f803e05ec2b3402983060bcc27a804100520dca00fcf67002f043c00f80170172131c0188191023a0ca41b982a5201642740a14031817201046aa8012803f005c05c80cb00523d8c0268373017a178c73680b9008205ec00984890a4a136c1df806e802f00c42b38031098e138c03d82ed0d6a005c0838fc50daa0cbc20c801f06e9005e01884c70a4e148c00b80ef0ad1005e271807b243204ec032801705da020c110845305760262018c10f007a1ad4083832f033900b609c812303c614fc381803b02a600b400981b303160a642b680b902d248140a781550d6a02bc0cc808b04d500b60b981f30076428c381812303c6416491d802d05ae03cc07b81090a7e27640eb81ef0d9a130c26784ab037a0734078402d807605cc8519059247607cc38181390246078c14b841f23c202fc366829a8057029c35a8059065a048200fc5f30bfa007c80540298be617f40e1823f003f076c23f4013803e00bc009836302ca004c1b181c1005200c40a2816a8053007c1b180130e0a07041ce8029032605ac0e281268053131c82a80cf085d009600585390a6e07fa009c1c105e6007c1ce801304761c140c6811f02b205040b8817901b6039c0168103092e12040c5821d007a05240a28029005601b2009c01f073a009401a801303f20782009c01f005e006c009801f0e0a043c19781c50996041a009c01b0a0e007c1ce8025006a18ac1b183890382028402485690932033401f841b0122004a01fc51522b5009600f839d038200fc24c817b004a006c06681610c69009641d802f004900fe00f839d038200fc01881f90292000480981cb00a30eac0d1857c807f007c1b18705003615a4266803f01c6131c017842e8093279c8ed8214805f0da4000401f805e007c14082f304760dd403880490dae4ab40cf843b02cd0126038804905e608ec1ba808d22b601442b3408d817601c600f828100920704915805700620524046402f8382007c017807100910236121826080e303141798281016a01c406a402f85e6007c02481c1005e01c40db83911c9901c636b922b006204ac19b402f803e0d8c1c8802f15ca152c01c402f85e60a0405a80c11b01007e00f802f00e2154411640718092007c2a8802f03820e5452385d3145100be0e082b7005e023403880f50c0a0e544098559025e2bd2038c02f0aa2070404682b700e20494179823b06ea192c38280b3013e0312017c0490382154407a81d105aa085a00fc04906c6) (ReplayFast.packedGroup 5 0x59c088810501be0be2005c00302d2003c00181f1038e15a400181690002482c00540118002061c2a8842a800f001c001400f81b20762005c2e305f1001e0b4802f0016439c0b4800f0026015c67880070022047c8d380168023158c0ab82550022118402a8260800f33c402b81f104320a0c0038562802707c40008569023e482c096817d038e0762007c16905e607c4000800f0036004c003810b0082026a009c0bb001f05a40bd800b00ae33c40078017012a1ea497c81f500b606ec0e7400f85e607c410c801d11e5002e0b4836303e200040078015073a0adc0098057031206ac00580ad02f609cc0d781b10afa082410540138036001c05d400b82d20d8c007839d0002015c8d28189015a002c07c883b1e4218cc1d3870e801705a41b1800f056e06ac02b8001031208fc1ce801503e2158c0058025000e04a4010400f8002079c2a881f68017015c000818902960acc06381ab0b8a024a000c001001e004c005400f80f2003c001800b06d223cc1bb800908b5003e00783770015007636b850e800f060c8ad4005804601ec06180b1000a00740a1807b08be004a002c00700f60d8c002821f0aae0852002c07b000200141b4801f06ee03b40f6401f80f600040028369002a3f1401a852501f5001603d82f300f60d8c00f8029000a028400a823920e6149440c80fb0fca00d436582b70f82277c2d1862501550016003807b201207b40158005047e0b141ba80ad026a40f401381d88053001c03d8363003e2702003c07b08be01ec00981ed005201ec01680071de100a603d801306c625ac4f3802d03ce0b140b18028805b01d410a802d03fa004c03d402d88be01ea014c2b713bd009e826810503b9009623780a8803f001c0004019a06e02c200bc4e11b0206b46fb4015803e02e2005c1690005001e03d804b00c202841bb8086800b07ac0434003802e00540d181a9000e08246fb80150346005c02b8003000a05ec0038029098e08242e280eb037e0394388855d19e2014c03a80510016059403992ad02b5001e00a81a3034e350400c8017000a157402b80150352068c0d38029038e26040038027206e08640508d811a6a47c40f49110803300540d181a71a82005c002855d000e40dc007c45f0171001e00b8149037e034c67880570522481401481c7000a15740bd80150352068c0d3802d000e36040748d8d1a6a02b466882fb06420fec019813f001e35e43aa82131f2d001600b805719e200540d181a700520064002809d0506158c28e81830059001600c8003002a005c02b8cf10346069c00580370ac60a0c6a04003800a00c4001801700ae33c400a81a3034e)) (q (ReplayFast.packedGroup 2 0x5a4005800903a64b54861836906a9002600180010016001c3658009008208f406f834d0329002600190e7001e000400591a500ae001c365816906c60bcc7788fcf05ce080c0048219001a0ce4100801300220612009c6ad032d003e00580070002157400c400b800e05bc00180070d960004005809522b2) (ReplayFast.packedGroup 0 0xa0004003800303e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26855 : (runProg 6 (evenMask 217) (s26855,get4 s26855 0) p26855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26855 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z5130 u109 109),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6302,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z7295,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4221 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨(R Z2025 u111 111),(R Z6550 u30 30),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2932 121),Z7635,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1308,Z5752,Z1308,Z1308⟩,⟨Z2239,(R Z6819 u30 30),Z2239,Z2239⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z670,(R Z4782 u78 78),Z670,Z670⟩,⟨(R Z1548 u96 96),Z6043,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,(R (R Z7008 u64 64) u128 128),Z2582,Z2582⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z6364 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z243,(R Z4290 u114 114),Z243,Z243⟩,⟨Z1163,Z5583,Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z6638,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2948 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4678 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1373 91),(R Z5829 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2278,Z6872,Z2278,Z2278⟩,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z717 15),(R (R Z4841 u78 78) u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1594,Z6106,Z1594,Z1594⟩,⟨Z2665,Z7066,Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨Z88,(R Z4006 u78 78),Z88,Z88⟩,⟨(R u117 Z1065 117),Z5284,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,Z6426,Z1949,Z1949⟩,⟨(R u117 Z2843 117),(R Z7444 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4410,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1193 32),(R Z5685 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2163 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3011 57),(R (R Z7793 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4706,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1407 32),Z5864,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z6916 u64 64) u128 128),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3373⟩,⟨⟨Z811,(R Z4875 u78 78),Z811,Z811⟩,⟨(R u65 Z1698 65),Z6170,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2699,Z2699⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4142,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,Z5354,Z1110,Z1110⟩,⟨Z1976,(R (R Z6489 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2908,(R (R Z7511 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z347 4),Z4510,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1234 u96 96),Z5722,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2187 106),Z6760,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3075 u64 64)⟩,⟨⟨Z609,(R Z4757 u78 78),Z609,Z609⟩,⟨(R Z1472 u30 30),Z5982,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2498 112),(R (R Z6945 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3456⟩,⟨⟨Z895,(R Z4898 u78 78),Z895,Z895⟩,⟨Z1808,Z6238,Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z7192 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5142 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7303,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4238,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z5414,Z1134,Z1134⟩,⟨(R Z2029 u111 111),(R (R (R Z6568 u30 30) u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2936 121),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4626 u109 109) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z5793 u109 109),Z1317,Z1317⟩,⟨Z2250,Z6833,Z2250,Z2250⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z678 u30 30),(R Z4790 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2623,(R (R Z7021 u64 64) u128 128),Z2623,Z2623⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z5200 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z7390,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,Z4302,Z251,Z251⟩,⟨Z1174,Z5660,Z1174,Z1174⟩,⟨(R u112 Z2070 112),Z6654,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2955 57),(R Z7739 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4686 u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1379 91),(R Z5833 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2282 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3317⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z4851 u78 78) u109 109),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 Z1612 32),Z6122,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2669,Z7073,Z2669,Z2669⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4027 u78 78) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5290 u109 109),Z1076,Z1076⟩,⟨Z1961,(R (R Z6446 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u117 Z2847 117),Z7457,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4470,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R Z5695 u114 114),Z1209,Z1209⟩,⟨(R u106 Z2173 106),Z6722,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R (R Z7814 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4718,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),Z5868,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2413 47),Z6923,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3382⟩,⟨⟨(R u65 Z840 65),(R (R Z4880 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z6182,Z1724,Z1724⟩,⟨(R Z2714 u114 114),(R (R Z7144 u64 64) u128 128),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4170,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R Z5382 u109 109),Z1116,Z1116⟩,⟨(R u47 Z1986 47),Z6502,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2914 57),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4530 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R Z5727 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2191,Z6777,Z2191,Z2191⟩,Z3098⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4766 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1476,Z6002,Z1476,Z1476⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R Z6958 u64 64) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,Z3495⟩,⟨⟨(R Z914 u114 114),(R Z4903 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1816,(R Z6256 u30 30),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z7200,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R (R Z5166 u109 109) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6334,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4248,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,(R Z5526 u114 114),Z1151,Z1151⟩,⟨(R Z2052 u48 48),(R (R Z6598 u64 64) u128 128),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2940 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4642 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5812,Z1328,Z1328⟩,⟨(R Z2267 u48 48),(R Z6844 u30 30),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3204⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4797 u78 78),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6077,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2639,(R (R Z7036 u64 64) u128 128),Z2639,Z2639⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3967,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5250 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z6400 u64 64) u128 128),Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z7400,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z270,Z4310,Z270,Z270⟩,⟨Z1178,(R Z5674 u114 114),Z1178,Z1178⟩,⟨(R u112 Z2076 112),(R (R Z6672 u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z546,(R Z4692 u114 114),Z546,Z546⟩,⟨(R u91 Z1387 91),(R Z5837 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2320,(R Z6891 u30 30),Z2320,Z2320⟩,Z3341⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4856 u78 78),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6142,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2673,(R Z7108 u30 30),Z2673,Z2673⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4035 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1097 u30 30),(R Z5300 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,Z6462,Z1966,Z1966⟩,⟨(R Z2880 u64 64),(R (R Z7478 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4490 u114 114),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1218,Z5701,Z1218,Z1218⟩,⟨(R u106 Z2177 106),(R (R Z6730 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7839 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4728,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1430 91),Z5872,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6928,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3413⟩,⟨⟨Z871,(R (R Z4890 u78 78) u114 114),Z871,Z871⟩,⟨(R Z1761 u114 114),Z6206,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2718 u114 114),Z7173,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4186,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1120,(R Z5394 u109 109),Z1120,Z1120⟩,⟨Z2004,Z6514,Z2004,Z2004⟩,⟨(R u57 Z2920 57),Z7567,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4550,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z5731 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2207 47),Z6784,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3102⟩,⟨⟨Z654,(R Z4772 u78 78),Z654,Z654⟩,⟨Z1497,Z6022,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6973,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩,⟨⟨Z924,(R Z5067 u114 114),Z924,Z924⟩,⟨(R u4 Z1827 4),Z6272,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z7250 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5178 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6350,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4258,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,Z5555,Z1158,Z1158⟩,⟨(R u112 Z2058 112),(R (R Z6626 u64 64) u128 128),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2944 121),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z461,(R Z4647 u109 109),Z461,Z461⟩,⟨Z1338,(R (R Z5823 u109 109) u114 114),Z1338,Z1338⟩,⟨(R u106 Z2271 106),Z6852,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3209⟩,⟨⟨(R u15 Z713 15),(R (R Z4818 u78 78) u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1568,Z6094,Z1568,Z1568⟩,⟨Z2658,(R (R Z7052 u64 64) u128 128),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z5264,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,Z6414,Z1939,Z1939⟩,⟨(R u117 Z2833 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4398 u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6688 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4699,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1391 91),(R Z5859 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2358,Z6902,Z2358,Z2358⟩,Z3355⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4870 u78 78) u114 114),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u1 Z1663 1),Z6154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R (R Z7117 u64 64) u128 128),Z2680,Z2680⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4046 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1102 u30 30),Z5306,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,Z6471,Z1972,Z1972⟩,⟨Z2895,(R Z7502 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),Z4498,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u96 96),(R Z5717 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u106 Z2183 106),Z6742,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3052⟩,⟨⟨(R u68 Z592 68),Z4732,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6937,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3420⟩,⟨⟨Z882,(R Z4894 u78 78),Z882,Z882⟩,⟨Z1788,Z6226,Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z7181,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4206,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R Z5404 u114 114),Z1125,Z1125⟩,⟨Z2013,(R (R Z6530 u64 64) u128 128),Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4598 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),Z5747,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6800,Z2235,Z2235⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z661,(R (R Z4778 u78 78) u114 114),Z661,Z661⟩,⟨Z1533,Z6034,Z1533,Z1533⟩,⟨Z2576,(R (R Z6991 u64 64) u128 128),Z2576,Z2576⟩,Z3534⟩,⟨⟨(R u91 Z948 91),(R Z5109 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z5134,Z970,Z970⟩,⟨(R u68 Z1851 68),Z6306,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R Z7297 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4222 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,Z5409,Z1130,Z1130⟩,⟨Z2026,(R Z6554 u30 30),Z2026,Z2026⟩,⟨(R u121 Z2933 121),Z7641,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4616,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u30 30),(R (R Z5790 u109 109) u114 114),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2240 u111 111),Z6823,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z673 u30 30),(R Z4783 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6046,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2584,Z7009,Z2584,Z2584⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5189,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z6366,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z7375,Z2806,Z2806⟩⟩,⟨⟨Z248,(R Z4291 u114 114),Z248,Z248⟩,⟨Z1164,Z5654,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6646,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2950 57),(R (R Z7729 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4681 u114 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1374 91),(R Z5830 u109 109),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z6873 u64 64) u128 128),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4846 u78 78),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u91 Z1597 91),Z6110,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R (R Z7067 u64 64) u128 128),Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5287 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨(R u117 Z2844 117),(R Z7449 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,Z4414,Z304,Z304⟩,⟨(R u32 Z1196 32),(R Z5686 u109 109),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2164 106),(R (R Z6712 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3013 57),(R (R Z7796 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4707,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1412 32),Z5865,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2388 112),Z6917,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6172,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2709,Z7137,Z2709,Z2709⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4154,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,Z5368,Z1113,Z1113⟩,⟨Z1977,(R (R Z6490 u64 64) u128 128),Z1977,Z1977⟩,⟨(R Z2909 u128 128),(R Z7512 u30 30),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4518,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z5723,Z1235,Z1235⟩,⟨(R u106 Z2188 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3087⟩,⟨⟨(R u15 Z615 15),(R Z4759 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1473,Z5986,Z1473,Z1473⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z6947,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,Z3460⟩,⟨⟨Z901,(R Z4900 u78 78),Z901,Z901⟩,⟨Z1813,Z6242,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z7193,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z5157 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4242,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1135,Z5416,Z1135,Z1135⟩,⟨Z2030,Z6577,Z2030,Z2030⟩,⟨(R u121 Z2937 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4630 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,(R Z5794 u109 109),Z1320,Z1320⟩,⟨Z2252,(R (R Z6838 u64 64) u128 128),Z2252,Z2252⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u15 Z706 15),(R (R Z4791 u78 78) u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1555 32),(R Z6062 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,(R (R Z7026 u64 64) u128 128),Z2634,Z2634⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5207,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,Z6382,Z1925,Z1925⟩,⟨(R u53 Z2810 53),(R (R Z7391 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z253,Z4303,Z253,Z253⟩,⟨Z1175,Z5661,Z1175,Z1175⟩,⟨(R u112 Z2071 112),Z6658,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2973 121),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4689 u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1381 91),(R Z5834 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2284 106),Z6884,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3331⟩,⟨⟨(R u15 Z722 15),(R (R Z4853 u78 78) u114 114),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1614 32),Z6126,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2670,(R (R Z7081 u64 64) u128 128),Z2670,Z2670⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4030 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5291 u109 109),Z1082,Z1082⟩,⟨Z1962,(R (R Z6448 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u117 Z2848 117),Z7459,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4478,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z5697 u114 114),Z1211,Z1211⟩,⟨(R u106 Z2174 106),Z6724,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7817 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4722,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),Z5869,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6924,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3384⟩,⟨⟨(R u65 Z845 65),(R (R Z4881 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z6190,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2715 u114 114),(R (R Z7162 u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4174,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,Z5387,Z1117,Z1117⟩,⟨Z1990,Z6506,Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R (R Z7538 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4538,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5728 u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u47 Z2194 47),(R (R Z6778 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4767 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1479,Z6006,Z1479,Z1479⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z6965,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,Z3498⟩,⟨⟨(R Z915 u114 114),Z5061,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1818,Z6260,Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5168 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6342,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4249,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1153,Z5528,Z1153,Z1153⟩,⟨Z2053,(R (R Z6600 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u121 Z2941 121),Z7683,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z436,(R Z4644 u109 109),Z436,Z436⟩,⟨Z1331,Z5813,Z1331,Z1331⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R (R Z6847 u30 30) u64 64) u128 128),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z710 15),(R Z4798 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1562 32),Z6078,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2645,Z7037,Z2645,Z2645⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3971,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z5254,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,Z6402,Z1933,Z1933⟩,⟨(R u53 Z2820 53),(R Z7401 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4312,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,Z5675,Z1179,Z1179⟩,⟨Z2079,Z6674,Z2079,Z2079⟩,⟨(R u121 Z2979 121),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4694,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1388 91),(R Z5855 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u15 Z726 15),(R Z4857 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6145,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2674,Z7110,Z2674,Z2674⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4038 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1098 u30 30),(R Z5302 u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1968,Z6466,Z1968,Z1968⟩,⟨(R Z2881 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,(R Z4492 u114 114),Z334,Z334⟩,⟨Z1221,Z5704,Z1221,Z1221⟩,⟨(R u106 Z2178 106),Z6734,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),(R (R Z7842 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4729,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,Z5954,Z1435,Z1435⟩,⟨(R u47 Z2418 47),(R (R Z6931 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3415⟩,⟨⟨Z873,(R (R Z4891 u78 78) u114 114),Z873,Z873⟩,⟨Z1765,Z6210,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7178 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4188,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,(R Z5395 u109 109),Z1122,Z1122⟩,⟨Z2007,Z6518,Z2007,Z2007⟩,⟨(R u57 Z2921 57),Z7576,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4552,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5742 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2219,(R (R Z6792 u64 64) u128 128),Z2219,Z2219⟩,(R Z3103 u128 128)⟩,⟨⟨Z656,(R Z4773 u78 78),Z656,Z656⟩,⟨Z1498,(R (R Z6026 u64 64) u128 128),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3528⟩,⟨⟨(R Z938 u27 27),Z5072,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7252 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5179 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6354,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),(R Z7353 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4266,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R Z5562 u109 109),Z1160,Z1160⟩,⟨Z2059,(R (R Z6628 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u121 Z2945 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4648 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1339,(R (R Z5824 u109 109) u114 114),Z1339,Z1339⟩,⟨(R u106 Z2272 106),Z6854,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3211⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4825 u78 78),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u15 Z1569 15),(R (R Z6098 u64 64) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2659,Z7053,Z2659,Z2659⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z5267,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6418,Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z7436,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨(R u32 Z1184 32),Z5679,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6694,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R (R Z7775 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4702,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1392 91),(R Z5860 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R Z6907 u30 30),Z2368,Z2368⟩,Z3357⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4872 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R (R Z7127 u64 64) u128 128),Z2681,Z2681⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4048 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z5309,Z1103,Z1103⟩,⟨Z1973,Z6474,Z1973,Z1973⟩,⟨Z2904,Z7503,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),Z4502,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R Z5719 u114 114),Z1231,Z1231⟩,⟨(R u106 Z2184 106),Z6744,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3072⟩,⟨⟨Z599,(R Z4751 u78 78),Z599,Z599⟩,⟨(R Z1469 u30 30),Z5970,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2491 112),Z6938,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3422⟩,⟨⟨Z885,(R Z4895 u78 78),Z885,Z885⟩,⟨Z1790,(R (R Z6230 u64 64) u128 128),Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z7184,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4210,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R Z5405 u114 114),Z1126,Z1126⟩,⟨Z2016,(R (R Z6532 u64 64) u128 128),Z2016,Z2016⟩,⟨(R u57 Z2929 57),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4604,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5748,Z1288,Z1288⟩,⟨(R Z2236 u111 111),(R (R Z6805 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z663,(R Z4779 u78 78),Z663,Z663⟩,⟨Z1535,Z6038,Z1535,Z1535⟩,⟨Z2579,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2579,Z2579⟩,Z3536⟩,⟨⟨(R u91 Z952 91),Z5111,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),(R (R Z6292 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z5135,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z6310 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),Z7298,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4230 u114 114),Z175,Z175⟩,⟨Z1131,Z5411,Z1131,Z1131⟩,⟨(R Z2027 u111 111),(R Z6562 u30 30),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2934 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4618,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R Z5791 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2241 u111 111),Z6827,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z675 u30 30),(R Z4785 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6050,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,Z7010,Z2585,Z2585⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5191,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z6370,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,Z4294,Z249,Z249⟩,⟨Z1169,(R Z5655 u109 109),Z1169,Z1169⟩,⟨Z2066,(R (R Z6650 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u57 Z2951 57),(R (R Z7732 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4682 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1375 91),(R Z5831 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6879,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u15 Z719 15),(R Z4848 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6114,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2667,Z7070,Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4018 u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5288 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z6434,Z1954,Z1954⟩,⟨(R u117 Z2845 117),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z310,Z4416,Z310,Z310⟩,⟨(R u32 Z1197 32),(R Z5693 u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 Z2166 106),Z6713,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3026 121),Z7797,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1413 32),Z5866,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u106 Z2391 106),Z6920,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3376⟩,⟨⟨(R u1 Z823 1),(R (R Z4878 u78 78) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6174,Z1712,Z1712⟩,⟨Z2710,Z7141,Z2710,Z2710⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4158 u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨(R u47 Z1982 47),(R (R Z6492 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2910 u128 128),Z7520,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4520,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5724,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z6769 u30 30),Z2189,Z2189⟩,Z3088⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4760 u78 78) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1474,(R Z5990 u30 30),Z1474,Z1474⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6949 u30 30),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3488⟩,⟨⟨Z911,(R Z4901 u78 78),Z911,Z911⟩,⟨Z1814,Z6250,Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z7194,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z5161,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z6326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7310 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4243,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z5417,Z1137,Z1137⟩,⟨Z2033,Z6582,Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4634 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R Z5795 u109 109),Z1325,Z1325⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6839 u30 30),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u15 Z707 15),(R Z4794 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6068,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2635,(R (R Z7030 u64 64) u128 128),Z2635,Z2635⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3950 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z5234,Z1018,Z1018⟩,⟨Z1928,Z6394,Z1928,Z1928⟩,⟨(R u53 Z2817 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z254,Z4306,Z254,Z254⟩,⟨Z1176,Z5662,Z1176,Z1176⟩,⟨Z2072,Z6666,Z2072,Z2072⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4690 u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1384 91),(R Z5835 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2287 112),Z6885,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4854 u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u32 Z1623 32),(R Z6130 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,Z7086,Z2671,Z2671⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4031 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5298 u114 114),Z1088,Z1088⟩,⟨Z1963,Z6450,Z1963,Z1963⟩,⟨Z2859,(R (R Z7460 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z330,(R Z4482 u109 109),Z330,Z330⟩,⟨Z1212,Z5698,Z1212,Z1212⟩,⟨(R u106 Z2175 106),Z6725,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),(R (R Z7822 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4726,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),Z5870,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2415 47),Z6926,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3385⟩,⟨⟨(R u65 Z851 65),(R (R Z4882 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1743 106),(R Z6194 u30 30),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2716 u114 114),(R (R Z7169 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4178,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,Z5389,Z1118,Z1118⟩,⟨(R u47 Z1995 47),Z6509,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2917 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4546,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R Z5729 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2196 47),Z6781,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4768 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨(R (R u112 Z2506 112) u128 128),(R (R Z6970 u64 64) u128 128),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3501⟩,⟨⟨(R Z916 u114 114),Z5064,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1822 4),Z6266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5169 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R (R Z6346 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z7333 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4250,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1154,(R Z5534 u109 109),Z1154,Z1154⟩,⟨(R Z2055 u48 48),Z6606,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2942 121),(R (R Z7684 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R Z4645 u109 109),Z440,Z440⟩,⟨Z1336,Z5815,Z1336,Z1336⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6848,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u15 Z711 15),(R Z4815 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6082,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5257,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z6406,Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z7402,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4374,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,Z5676,Z1180,Z1180⟩,⟨Z2083,Z6682,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4697,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1389 91),(R Z5856 u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2356,(R (R Z6900 u64 64) u128 128),Z2356,Z2356⟩,Z3352⟩,⟨⟨Z758,(R Z4858 u78 78),Z758,Z758⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6146,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2675,Z7112,Z2675,Z2675⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4039 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1100 u30 30),Z5303,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1970,Z6469,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,Z5705,Z1224,Z1224⟩,⟨(R u106 Z2180 106),(R Z6738 u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7851 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,Z5958,Z1436,Z1436⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6932,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3417⟩,⟨⟨Z877,(R (R Z4892 u78 78) u114 114),Z877,Z877⟩,⟨Z1782,Z6214,Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z7179,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4190,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R Z5396 u109 109),Z1123,Z1123⟩,⟨Z2009,Z6526,Z2009,Z2009⟩,⟨(R u57 Z2922 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4590 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5744,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2224,(R Z6796 u30 30),Z2224,Z2224⟩,(R Z3104 u128 128)⟩,⟨⟨Z657,(R Z4775 u78 78),Z657,Z657⟩,⟨Z1499,(R (R Z6028 u64 64) u128 128),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩,⟨⟨(R Z941 u27 27),Z5087,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),Z6278,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5180 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6358,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z7358 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,Z4270,Z225,Z225⟩,⟨Z1161,(R Z5565 u109 109),Z1161,Z1161⟩,⟨(R u112 Z2061 112),Z6630,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R (R Z7711 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),(R Z4674 u114 114),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1368 91),(R (R Z5827 u109 109) u114 114),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 Z2274 112),(R (R Z6855 u64 64) u128 128),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4838 u78 78),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u91 Z1590 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,(R Z7058 u30 30),Z2660,Z2660⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5277 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,Z6422,Z1945,Z1945⟩,⟨(R u117 Z2835 117),Z7442,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4404,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1186,(R Z5683 u109 109),Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R (R Z7786 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4704,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1393 91),(R Z5861 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6909,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3359⟩,⟨⟨(R u32 Z770 32),(R Z4873 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1692 65),(R (R Z6166 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2692,(R Z7128 u30 30),Z2692,Z2692⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4122,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,Z5311,Z1104,Z1104⟩,⟨Z1974,Z6478,Z1974,Z1974⟩,⟨(R Z2906 u128 128),Z7506,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4504,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1232 u96 96),Z5720,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2185 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u15 Z602 15),(R Z4754 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R Z1470 u30 30),Z5974,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2493 112),Z6942,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3427⟩,⟨⟨Z887,(R Z4896 u78 78),Z887,Z887⟩,⟨Z1796,(R (R Z6232 u64 64) u128 128),Z1796,Z1796⟩,⟨(R u53 Z2732 53),Z7186,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4218,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z5406 u114 114),Z1127,Z1127⟩,⟨Z2022,(R Z6542 u30 30),Z2022,Z2022⟩,⟨(R u121 Z2930 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4606,Z387,Z387⟩,⟨Z1296,Z5749,Z1296,Z1296⟩,⟨(R Z2237 u111 111),Z6812,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z665,(R Z4780 u78 78),Z665,Z665⟩,⟨Z1544,Z6040,Z1544,Z1544⟩,⟨Z2580,Z7001,Z2580,Z2580⟩,Z3540⟩,⟨⟨(R u91 Z958 91),Z5114,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z6294,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R (R Z7289 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5137,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6314,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7299,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4234,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,Z5412,Z1132,Z1132⟩,⟨(R Z2028 u111 111),(R (R (R Z6566 u30 30) u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2935 121),(R Z7648 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5792 u109 109),Z1316,Z1316⟩,⟨Z2242,(R (R Z6828 u64 64) u128 128),Z2242,Z2242⟩,Z3158⟩,⟨⟨(R Z676 u30 30),(R Z4788 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6054,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2613,(R (R Z7015 u64 64) u128 128),Z2613,Z2613⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5192,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u109 109),Z6377,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,Z4298,Z250,Z250⟩,⟨Z1172,Z5659,Z1172,Z1172⟩,⟨(R u112 Z2067 112),(R (R Z6652 u64 64) u128 128),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2953 57),(R Z7733 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4683 u114 114),Z493,Z493⟩,⟨(R u91 Z1376 91),(R Z5832 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z6880 u64 64) u128 128),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4850 u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 Z1611 32),Z6118,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2668,(R Z7072 u30 30),Z2668,Z2668⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4026 u78 78) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R Z5289 u109 109),Z1070,Z1070⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,⟨(R u117 Z2846 117),Z7453,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z317,Z4418,Z317,Z317⟩,⟨Z1205,(R Z5694 u114 114),Z1205,Z1205⟩,⟨(R u106 Z2167 106),Z6716,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z3027 121),(R (R Z7807 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4714,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),Z5867,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2412 47),(R Z6922 u30 30),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3378⟩,⟨⟨(R u1 Z825 1),(R (R Z4879 u78 78) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1718,Z6178,Z1718,Z1718⟩,⟨(R Z2713 u114 114),Z7143,(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4166 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z5372,Z1115,Z1115⟩,⟨Z1984,(R Z6494 u30 30),Z1984,Z1984⟩,⟨(R Z2911 u128 128),(R (R Z7521 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4522 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),(R (R Z5726 u109 109) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2190 47),Z6775,(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3093⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4764 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1475,Z5994,Z1475,Z1475⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6953,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3489⟩,⟨⟨(R Z913 u114 114),(R Z4902 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1815,(R Z6254 u30 30),Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z7198,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5164,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),Z7318,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,Z5523,Z1146,Z1146⟩,⟨Z2046,Z6594,Z2046,Z2046⟩,⟨(R u121 Z2939 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4638 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z5810,Z1326,Z1326⟩,⟨(R Z2266 u42 42),(R Z6842 u30 30),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u15 Z708 15),(R Z4795 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1557 32),Z6074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2637,(R (R Z7033 u64 64) u128 128),Z2637,Z2637⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3954,Z35,Z35⟩,⟨Z1023,Z5249,Z1023,Z1023⟩,⟨Z1929,(R (R Z6398 u64 64) u128 128),Z1929,Z1929⟩,⟨(R u53 Z2818 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z264,Z4308,Z264,Z264⟩,⟨Z1177,(R Z5672 u109 109),Z1177,Z1177⟩,⟨(R u112 Z2073 112),(R (R Z6670 u64 64) u128 128),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2976 121),(R Z7749 u30 30),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4691 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1386 91),(R Z5836 u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2299 47),Z6886,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3339⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4855 u78 78),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6134,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2672,(R (R Z7094 u64 64) u128 128),Z2672,Z2672⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4034 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1095,(R Z5299 u114 114),Z1095,Z1095⟩,⟨Z1965,(R Z6454 u30 30),Z1965,Z1965⟩,⟨Z2878,(R (R Z7467 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z332 u79 79),(R Z4489 u114 114),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1215,Z5699,Z1215,Z1215⟩,⟨(R u106 Z2176 106),Z6727,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R (R Z7832 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4727,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1429 91),Z5871,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6927,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3412⟩,⟨⟨Z864,(R (R Z4889 u78 78) u114 114),Z864,Z864⟩,⟨(R u106 Z1749 106),Z6200,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2717,(R (R Z7172 u64 64) u128 128),Z2717,Z2717⟩,Z3749⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4182,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R Z5393 u109 109),Z1119,Z1119⟩,⟨Z2000,Z6510,Z2000,Z2000⟩,⟨(R u57 Z2918 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4548,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R Z5730 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6783 u30 30),Z2198,Z2198⟩,(R Z3101 u128 128)⟩,⟨⟨Z653,(R Z4770 u78 78),Z653,Z653⟩,⟨Z1496,Z6014,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6971,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3505⟩,⟨⟨Z917,(R Z5065 u109 109),Z917,Z917⟩,⟨(R u4 Z1825 4),Z6270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5171 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R Z6348 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4252,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R Z5551 u109 109),Z1157,Z1157⟩,⟨(R Z2056 u48 48),Z6622,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2943 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z446,(R Z4646 u109 109),Z446,Z446⟩,⟨Z1337,Z5816,Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z6850,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4817 u78 78),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u15 Z1567 15),Z6086,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2649,Z7049,Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5260 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,(R Z6410 u30 30),Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4390 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z5677,Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6686 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2999,(R (R (R Z7765 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),Z4698,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1390 91),(R Z5858 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2357,Z6901,Z2357,Z2357⟩,Z3353⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4868 u78 78) u109 109),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6150,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2677,Z7116,Z2677,Z2677⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4042 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1101 u30 30),Z5304,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,Z6470,Z1971,Z1971⟩,⟨Z2892,Z7501,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),Z4496,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),Z5707,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2182 106),Z6739,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z590 68),Z4731,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1446 u96 96),Z5962,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6936 u30 30),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3418⟩,⟨⟨Z879,(R (R Z4893 u78 78) u114 114),Z879,Z879⟩,⟨Z1787,Z6218,Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z7180,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4198,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R Z5403 u114 114),Z1124,Z1124⟩,⟨Z2010,(R (R Z6529 u64 64) u128 128),Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z7586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4592 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5746,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,Z6797,Z2230,Z2230⟩,Z3105⟩,⟨⟨Z659,(R (R Z4776 u78 78) u109 109),Z659,Z659⟩,⟨Z1531,Z6030,Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6982 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩,⟨⟨(R Z942 u27 27),(R Z5107 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),Z6286,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R Z5182 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z6362 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z237,(R Z4282 u109 109),Z237,Z237⟩,⟨Z1162,(R Z5573 u114 114),Z1162,Z1162⟩,⟨Z2062,Z6634,Z2062,Z2062⟩,⟨(R u57 Z2947 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4676 u114 114),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1372 91),(R Z5828 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2275 112),(R (R Z6862 u64 64) u128 128),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u15 Z716 15),(R Z4840 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u91 Z1592 91),Z6102,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,Z7064,Z2661,Z2661⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4005 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5281,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,Z6425,Z1948,Z1948⟩,⟨(R u117 Z2836 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z297,Z4406,Z297,Z297⟩,⟨(R u32 Z1191 32),(R Z5684 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R (R Z7790 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4705,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R Z5862 u114 114),Z1394,Z1394⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6913,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3372⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4874 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z6168 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,(R Z7133 u30 30),Z2697,Z2697⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨(R Z2907 u128 128),Z7510,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4506,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),Z5721,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2186 106),Z6749,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u15 Z603 15),(R Z4756 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1471 u30 30),Z5978,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2495 112),Z6944,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3455⟩,⟨⟨Z888,(R Z4897 u78 78),Z888,Z888⟩,⟨Z1802,Z6234,Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4220,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z5407 u114 114),Z1128,Z1128⟩,⟨(R Z2024 u111 111),(R Z6546 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2931 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4610,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z5751,Z1302,Z1302⟩,⟨(R Z2238 u111 111),Z6818,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z667,(R Z4781 u78 78),Z667,Z667⟩,⟨(R (R Z1547 u78 78) u96 96),Z6042,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2581,Z7003,Z2581,Z2581⟩,Z3543⟩,⟨⟨(R u91 Z961 91),Z5129,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z6298,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26855 ok26855)
