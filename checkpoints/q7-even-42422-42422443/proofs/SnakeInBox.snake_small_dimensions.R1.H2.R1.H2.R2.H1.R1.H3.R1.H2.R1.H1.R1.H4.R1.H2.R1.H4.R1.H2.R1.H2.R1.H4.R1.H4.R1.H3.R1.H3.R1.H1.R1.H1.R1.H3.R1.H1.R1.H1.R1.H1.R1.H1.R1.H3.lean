import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 104463537258516) (lf 90117)) (node (lf 125905424130211) (lf 102265185058860) (lf 14496284760) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 7896044232040197341236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 1035953265466703962) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3424627) (lf 7674674281662374150170) (lf 10403045515)) (node (lf 3154436111) (lf 116558836662356) (lf 3154436111) (lf 3154436111)) (node (lf 114912858267791) (lf 13691191372) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1022408385884373028) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 15435874311) (lf 127554087092256) (lf 10403111059)) (node (lf 66524279119913) (lf 17046683692) (lf 66524279119913) (lf 66524279119913)) (node (lf 9002984002601856041108) (lf 8265069188806141919290) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139654554501334) (lf 6936669403027247153164) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 18143888236565) (lf 13690830876) (lf 127555697705016) (lf 18143888236565)) (node (lf 69823216705583) (lf 139649654702126) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932668993614) (lf 9371900865823608832078) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244301) (lf 7305739393590442262542) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3473749) (lf 140747421237268) (lf 1204363)) (node (lf 127005338427555) (lf 927837191353778222) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 9371873829932193398836) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 9298194966416557129828) (lf 909387) (lf 909387))) (node (node (lf 112159649513604) (lf 3506557) (lf 118757591285786) (lf 112159649513604)) (node (lf 925741) (lf 1035951070201561184) (lf 925741) (lf 925741)) (node (lf 62128917192781) (lf 126458065109076) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 1044959920468590648) (lf 974899) (lf 974899))) (node (node (lf 117110136316053) (lf 98966650126364) (lf 1153035864822644772) (lf 117110136316053)) (node (lf 94905178124558541550600218) (lf 954876376337989676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 102262098313274) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756220) (lf 7010510422517748121612) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 105014166282391) (lf 1144016568389681180) (lf 8560226102284798001212) (lf 105014166282391)) (node (lf 4094107681) (lf 927837186790375470) (lf 4094107681) (lf 4094107681)) (node (lf 140752589619360) (lf 1008919573745631310) (lf 140752589619360) (lf 140752589619360)) (node (lf 3277079) (lf 114358739402766) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3244383) (lf 6936804516513626652694) (lf 122887)) (node (lf 7046897705) (lf 13825720398) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1008905280094470196) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 1022425976460066828) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 229383) (lf 1153012774809681952) (lf 7600770206283894702214)) (node (lf 29140480991253) (lf 837765192095219756) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322190992) (lf 983130) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 15235416144) (lf 2056371) (lf 2056371))) (node (node (lf 963857191877664902) (lf 360476) (lf 118758396592166) (lf 963857191877664902)) (node (lf 9224227823600260169882) (lf 1135024762163740716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103971162662587912732344344) (lf 9371873843126332932172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457101795695841518534718) (lf 108861046964236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 53328528777233) (lf 116554273030172) (lf 127556100358206) (lf 53328528777233)) (node (lf 55531042086981) (lf 95665028546606) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 116555749474388) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 6936669407425293664276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3424615) (lf 1153035863883120662) (lf 1253509)) (node (lf 11745452195) (lf 927853684028194892) (lf 11745452195) (lf 11745452195)) (node (lf 936861435992506508) (lf 116560715481146) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 1022435872735952918) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 10604306522) (lf 8560145022098342395936) (lf 10805715087)) (node (lf 103916265447573) (lf 98963563118636) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 983152) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549861) (lf 7674485122781442850828) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 1008901980485435420) (lf 8560145035292481929272) (lf 10805780629)) (node (lf 8389107757) (lf 6862999539014284247086) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 8486529206778466173004) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249042656) (lf 7305586271203111387150) (lf 17249042656) (lf 17249042656))) (node (node (lf 3422871587) (lf 139646433181724) (lf 114362497499206) (lf 3422871587)) (node (lf 56630151028807) (lf 1144009971320422446) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1144031961552732246) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440955) (lf 7231862348601457147924) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3490125) (lf 8560172037099036901396) (lf 90119)) (node (lf 1026913085091496068) (lf 117658348077100) (lf 1153049062452035672) (lf 1026913085091496068)) (node (lf 5973286983) (lf 9371783757939645825076) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 138546787516506) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3408249) (lf 7674692296060883664922) (lf 13624369291)) (node (lf 105015105904783) (lf 1008923974879150166) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656582) (lf 117661569302606) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913489) (lf 1022435873675477028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161240211) (lf 963883579015348302) (lf 91270471270436) (lf 14161240211)) (node (lf 101716906541208) (lf 963872580610506796) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775721031) (lf 9371873833230728282170) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466033208) (lf 6789122472035066576908) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025429) (lf 737308) (lf 7305766440476973973564) (lf 33537051025429)) (node (lf 140200551768223) (lf 8412553062806469427246) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332689952801) (lf 8486466157483194499150) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 1153022669206519822) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3424599) (lf 6789122477532624715798) (lf 1597587)) (node (lf 1035923583082487942) (lf 1035923582410866734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 954862084565925940) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1135032458745413732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 140747823890458) (lf 9961593089371192508422)) (node (lf 1466419) (lf 125354929750116) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 139652204838996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 1022435875286089788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087250813060) (lf 113260301500444) (lf 140748494979108) (lf 954862087250813060)) (node (lf 105016045559979) (lf 1035941170838618156) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108004270019068054) (lf 1008908578629353530) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653501) (lf 7674674273965792755724) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014032031887) (lf 112156226453532) (lf 127555966140476) (lf 105014032031887)) (node (lf 1597507) (lf 927837188266770478) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 1026933972792016974) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171591) (lf 3408225) (lf 7969822184643240591382) (lf 1171591)) (node (lf 12416524453) (lf 15033679968) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1026919679140855860) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1022407284896333838) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 126450682527751) (lf 828750298675085344) (lf 1187857)) (node (lf 33538661720085) (lf 95663551791148) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 15033303136) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 15235481688) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 117653515894812) (lf 7010609525898806263864) (lf 3825410071)) (node (lf 4094124061) (lf 7516930092) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509781) (lf 9371900864724097204300) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388927) (lf 118756651761676) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123705863954585) (lf 1144030862041055260) (lf 7674737355146901635140) (lf 123705863954585)) (node (lf 125907840311491) (lf 1008901981559586862) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 1026937271326900308) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440941) (lf 1153006176934510612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384601) (lf 3391851) (lf 140747555454998) (lf 1384601)) (node (lf 12550758539) (lf 1026932875830526028) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 126456320278586) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523751535) (lf 1022407285701640218) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027071633) (lf 138549069406332) (lf 8560172043696106668064) (lf 14027071633)) (node (lf 134702591025301) (lf 12482723884) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 17046683768) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547829) (lf 6051198665889813790732) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1135002771930857500) (lf 7674737348549831868472) (lf 14563942553)) (node (lf 68723570810909) (lf 102266258800686) (lf 68723570810909) (lf 68723570810909)) (node (lf 12765696388194831515674) (lf 1035940071998275660) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 84671925010446) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 125351842578460) (lf 13288325190) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 116560312827956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1026938370301657174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 6936804515414115024916) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 936830092662407188) (lf 286731)) (node (lf 1368103) (lf 126454441230380) (lf 140753058463838) (lf 1368103)) (node (lf 7047028805) (lf 918833287546896436) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 1144052852273938522) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3506553) (lf 104463939911706) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 1135024764445753430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071971074416623758) (lf 126457662455886) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584161873) (lf 1022425978204897318) (lf 7584161873) (lf 7584161873))) (node (node (lf 29139004497941) (lf 1035945568885194759) (lf 8560118002699601379364) (lf 29139004497941)) (node (lf 12416516248) (lf 1135009369000722476) (lf 12416516248) (lf 12416516248)) (node (lf 103367511432038939215151174) (lf 954865383100809274) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 87970325725196) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477261) (lf 917532) (lf 855787289602146364) (lf 33537319477261)) (node (lf 139650795946142) (lf 9371783754641110941742) (lf 139650795946142) (lf 139650795946142)) (node (lf 1585320401457250336) (lf 9371909873022863589454) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 1153024868229808142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3277145) (lf 87970996813846) (lf 172037)) (node (lf 335911) (lf 12080889908) (lf 335911) (lf 335911)) (node (lf 6107537483) (lf 8265105214304626065460) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1144040757645934694) (lf 1941707) (lf 1941707))) (node (node (lf 96217938927759) (lf 3539327) (lf 7674584212968361459744) (lf 96217938927759)) (node (lf 12148170915) (lf 10604183664) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 14362214486) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007251) (lf 1022425980218163268) (lf 2007251) (lf 2007251))) (node (node (lf 1252047977019793414) (lf 123155906297884) (lf 103365233573926) (lf 1252047977019793414)) (node (lf 103916399583387) (lf 1144027563506122796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1135009369001230394) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 7674692288364302270476) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 855771900802187414) (lf 112157702848540) (lf 107764890763326) (lf 855771900802187414)) (node (lf 14161584323) (lf 954858786031042606) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1144027563506401358) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 5903633724897170210836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3514795) (lf 103364159832086) (lf 598033)) (node (lf 1400875) (lf 1294456) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9298194940028278063156) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501029) (lf 1022399588717477908) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 95668115922990) (lf 7969840204539308245024) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 1135002771930857516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107586579) (lf 15301738596) (lf 6107586579) (lf 6107586579)) (node (lf 8121131093) (lf 15571116136) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972893717) (lf 8053424156) (lf 7969840217733447778360) (lf 5972893717)) (node (lf 68723570860085) (lf 123152819290156) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622493385) (lf 9298122895628379537484) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153061709118554302) (lf 140746884366348) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 123156108132504) (lf 117655261069340) (lf 7969930296323065118788) (lf 123156108132504)) (node (lf 125908377215173) (lf 1026916380605972526) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 116556286525524) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 7231844334202947633172) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3285391) (lf 87971265249306) (lf 1138699)) (node (lf 4094009381) (lf 1135019266887614540) (lf 4094009381) (lf 4094009381)) (node (lf 44535523106831) (lf 139650460008506) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1022407286104293408) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 95666571690028) (lf 8560181050895361425440) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 14362001452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 8412634134196832010298) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224881745549475850) (lf 963869282075574300) (lf 114361557975096) (lf 10404224881745549475850)) (node (lf 138551150198964) (lf 117659421818926) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701915) (lf 1135019264605814860) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 87970459942926) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 8053981212) (lf 118761215164496) (lf 1351717)) (node (lf 118211393151171) (lf 125356405981236) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 1035945570093285462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 8560117993903508357140) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 9932881940) (lf 1138821)) (node (lf 10847144904496058220550) (lf 139648580960300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 7896134304032744914996) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 123153356292192) (lf 893027) (lf 893027))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 114359544709146) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 10604118106) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 139651802185806) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 1044959919260631078) (lf 958547) (lf 958547))) (node (node (lf 83418980840614172431630340) (lf 1035953267681312868) (lf 846766896207855652) (lf 83418980840614172431630340)) (node (lf 34638576115739) (lf 112157702848556) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311441748119) (lf 963872582355566650) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 7231862344203410636812) (lf 2056379) (lf 2056379))) (node (node (lf 88521357615255) (lf 102260621656092) (lf 1153030368875036732) (lf 88521357615255)) (node (lf 516153) (lf 918829989012013102) (lf 516153) (lf 516153)) (node (lf 141302345441441) (lf 113257751461966) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293461) (lf 1153025967741452302) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3440987) (lf 6936714444521079078934) (lf 1220741)) (node (lf 3825541157) (lf 98966650683444) (lf 3825541157) (lf 3825541157)) (node (lf 99739700883462732043010058) (lf 9371909858729212428340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958091) (lf 1022401787203895308) (lf 1958091) (lf 1958091))) (node (node (lf 113810124955787) (lf 10603429893) (lf 6789149504627947126816) (lf 113810124955787)) (node (lf 837768498751226002) (lf 139648580960376) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085556881) (lf 15033172058) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 15235334214) (lf 2023635) (lf 2023635))) (node (node (lf 118208171532435) (lf 10604183580) (lf 8560145025396877279270) (lf 118208171532435)) (node (lf 9224227824150620029098) (lf 1144030862041055276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769431) (lf 8412643151291691417676) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 104463000387596) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 1008919572671741980) (lf 8560226103384309628990) (lf 1318945)) (node (lf 8338874188302428700867) (lf 963865985822670894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 963886876006727764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 82473304375316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187975) (lf 3457381) (lf 104463671476246) (lf 1187975)) (node (lf 3959808043) (lf 1008908581716361274) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 1135006070466347060) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 15234924564) (lf 8389500973) (lf 8389500973))) (node (node (lf 270353) (lf 102265185689658) (lf 1153024869437767712) (lf 270353)) (node (lf 103915996995749) (lf 927840484519739436) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 15435956326) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 140753059471464) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 918829986595848220) (lf 1153024871048380472) (lf 10268893333)) (node (lf 4094074925) (lf 138546787516460) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905638552) (lf 112158239834188) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249059068) (lf 7010429358823966933006) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 123151745499164) (lf 127556503011396) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 95665565597742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563297027211302) (lf 1008923970718351446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 87970862596116) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3457393) (lf 7010510430214329516058) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1008919576832639054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 13690945612) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 1022431475360464928) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 13825531982) (lf 1153035864554209312) (lf 10134659219)) (node (lf 1515577) (lf 15435874348) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 9371864826031473524794) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 5903633720499123699724) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871821664394) (lf 98964099989532) (lf 118759604551736) (lf 86871821664394)) (node (lf 1564735) (lf 126455514972206) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 7896161339924160348238) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 1144052852273938460) (lf 127557308317776) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 138550545711156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 1144031961552978006) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 103364025614356) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 855765299369590804) (lf 155653)) (node (lf 125906229436579) (lf 112160789856300) (lf 127557845188696) (lf 125906229436579)) (node (lf 1646665) (lf 837768492777685044) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 125351842578522) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3539315) (lf 101165404979226) (lf 11476787339)) (node (lf 4228243471) (lf 116558836727892) (lf 4228243471) (lf 4228243471)) (node (lf 131405666967695) (lf 138552156323916) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 1022420480512458788) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 1089648) (lf 17181179936) (lf 12013723795)) (node (lf 8120639529) (lf 918836583665713196) (lf 8120639529) (lf 8120639529)) (node (lf 1098995421161226388) (lf 8412643141396086767674) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66527500640313) (lf 7674539165976971395084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236557) (lf 13825064988) (lf 17181376568) (lf 18143888236557)) (node (lf 105015911243935) (lf 7822257252446690033710) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843297) (lf 963883575995449422) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 7674674275065304383502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3490133) (lf 1153049057888632852) (lf 1335435)) (node (lf 783718705347707014) (lf 963865988372807726) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 7896161325630509187124) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 9371981942711529554020) (lf 909355) (lf 909355))) (node (node (lf 112159850864772) (lf 3539325) (lf 10335535130) (lf 112159850864772)) (node (lf 925737) (lf 1144037461258649696) (lf 925737) (lf 925737)) (node (lf 62128917192721) (lf 14227996756) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 140749837197368) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 1294364) (lf 118758262374436) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 963883575726948396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 102262635184186) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065690684) (lf 91268860657676) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 105014166282383) (lf 927853678659469340) (lf 118759872987196) (lf 105014166282383)) (node (lf 499745) (lf 8265069182209072152622) (lf 499745) (lf 499745)) (node (lf 140752589553824) (lf 9371954909019137376334) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293463) (lf 1153035863346249742) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3318163) (lf 7231952421693516349462) (lf 188423)) (node (lf 11342766245) (lf 14228373588) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 9371954894725486215220) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 1022435872064864268) (lf 1663147) (lf 1663147))) (node (node (lf 7600842263877932630150) (lf 1105948) (lf 6936804522011184791584) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 918829986595848236) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322158224) (lf 16912449626) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 124808529166416) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 102258474057756) (lf 17181229094) (lf 1253401)) (node (lf 1548349) (lf 1144031961552699436) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297584173080) (lf 8412670172889455689804) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 141304358953199) (lf 114358605185036) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6509830173) (lf 116555749425180) (lf 17181425726) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 95665565417518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 1144030862041104468) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227943) (lf 7674539170375017906196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3457383) (lf 118757322850326) (lf 1253521)) (node (lf 12550791339) (lf 963882481047224396) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 117660227125306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 138554371768524) (lf 15234940950) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 14026940559) (lf 126454441500774) (lf 1153025968949411872) (lf 14026940559)) (node (lf 134702859493557) (lf 98964099989548) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369429) (lf 16912449648) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549845) (lf 78074720927756) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 1035923578652311580) (lf 1153025970560024632) (lf 12416393365)) (node (lf 8389107741) (lf 7822230230848925761582) (lf 8389107741) (lf 8389107741)) (node (lf 12765696389844703002698) (lf 1026932872743518284) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 82472901722126) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 123152819290140) (lf 8560226107782356140102) (lf 11208532131)) (node (lf 56630687948871) (lf 102266661453876) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 1008923971792142422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473723) (lf 7674584206371291693076) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 108861583835156) (lf 155655)) (node (lf 8412526037914533249156) (lf 10603937836) (lf 15570108510) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 7600977391653600460852) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 139646433362010) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 103364428267546) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1026938373388664918) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 13825163342) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211049) (lf 15235055652) (lf 7584211049) (lf 7584211049))) (node (node (lf 7748434236364146507923) (lf 1144027563506122759) (lf 6936804524210208047140) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 102260621656108) (lf 12416614568) (lf 12416614568)) (node (lf 52232775720983) (lf 7896161328929044070458) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 6936696424625011425292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537051025421) (lf 15033171996) (lf 7674701321951836094524) (lf 33537051025421)) (node (lf 105015844126878) (lf 837765195719196718) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 963883577471844430) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211535) (lf 103363622961166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3490135) (lf 6936696430122569564182) (lf 1597603)) (node (lf 1035923583015338118) (lf 95668115734574) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 954862085102796852) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1144039658134372452) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723237347941498886) (lf 3441023) (lf 1153049058291286042) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 126454441312358) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 14362034262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 15235252284) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 116558836432924) (lf 6936804525309719674918) (lf 1237015)) (node (lf 105016045559963) (lf 113257214492716) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 1026922977138868282) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 101164465455116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014031999119) (lf 1008918473160097820) (lf 17181409340) (lf 105014031999119)) (node (lf 4765294659) (lf 927837188803641390) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 9371972923417646891086) (lf 843875) (lf 843875)) (node (lf 3522845) (lf 17181032462) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3440993) (lf 101165136543766) (lf 1237127)) (node (lf 15637749925) (lf 15302115428) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 9371972909123995729972) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389533805) (lf 1022435872199081998) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 7516422151) (lf 8560118000500578123808) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 1035923578652311596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 15033368672) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 124809066037336) (lf 2007157) (lf 2007157))) (node (node (lf 5972893719) (lf 6040158236) (lf 7231970454783723536440) (lf 5972893719)) (node (lf 8389107771) (lf 8053801004) (lf 8389107771) (lf 8389107771)) (node (lf 119311441764553) (lf 8412679180088710447180) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153061709118619886) (lf 9396011020) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 123705863954577) (lf 117653784674332) (lf 108864805060676) (lf 123705863954577)) (node (lf 125908377182403) (lf 1008901982096457774) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229092) (lf 9371972926716181774420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 6051252713483388846100) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3457387) (lf 1153049058022850582) (lf 1646745)) (node (lf 837765199679471754) (lf 1035940075085283404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 12483166266) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1022435873004388378) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155233932) (lf 139648581017726) (lf 1153029267484344352) (lf 936836693155233932)) (node (lf 103915996881045) (lf 13690830892) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 139654889193596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 6936642381429482881036) (lf 16443416757) (lf 16443416757))) (node (node (lf 14564139161) (lf 12080021532) (lf 7969885253729721565240) (lf 14564139161)) (node (lf 68723570745373) (lf 112161863598126) (lf 68723570745373) (lf 68723570745373)) (node (lf 104576584825607806998102042) (lf 1035940072535146572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 6125039686479826386958) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 125352379449372) (lf 17181491270) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 117659824472116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1026938370838528086) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 7010591491709087449108) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 8560226080294565445652) (lf 548875)) (node (lf 56628003282983) (lf 10604118060) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 918833288083767348) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 8486529217773582450784) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42334217805837) (lf 3187075) (lf 855768597904474138) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 1144031963700510806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071970524325265550) (lf 13825343566) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 1022431475763118118) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801187861) (lf 1035945571099918422) (lf 1153022670682914852) (lf 46732801187861)) (node (lf 101716906541208) (lf 1144016568389681196) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511432038939215151126) (lf 954865383637680186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 720652912501719052) (lf 1007675) (lf 1007675))) (node (node (lf 33537050976269) (lf 983068) (lf 107764756545596) (lf 33537050976269)) (node (lf 4228358201) (lf 7600977388355065577518) (lf 4228358201) (lf 4228358201)) (node (lf 1585320401054597152) (lf 1008919572671840334) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 104463134605326) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3342681) (lf 8560009908611962896406) (lf 303109)) (node (lf 3825541159) (lf 918833290633904180) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 8486466143189543338036) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1135033558257041510) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 125353386082309) (lf 90170691190816) (lf 113810124972175)) (node (lf 12148170899) (lf 138549069316208) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 14362280022) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007219) (lf 15235317828) (lf 2007219) (lf 2007219))) (node (node (lf 1252047976952643590) (lf 125354929586204) (lf 1153024869840420902) (lf 1252047976952643590)) (node (lf 105015911276715) (lf 116554273030188) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 9372080998813587701818) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 103363488743436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771900802187406) (lf 112158239719452) (lf 1153030369009254462) (lf 855771900802187406)) (node (lf 13624729795) (lf 963865983809404974) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1144027563506466894) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 6789077440436839301140) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3375461) (lf 846759199626461206) (lf 598041)) (node (lf 3154485291) (lf 16912728188) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 98964100481076) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1022407285298987028) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 1294341) (lf 103364830920736) (lf 2214731789)) (node (lf 103916265447603) (lf 1144009971319816236) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430150867) (lf 15301804132) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 2097251) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825475609) (lf 138546786959388) (lf 103366441533496) (lf 3825475609)) (node (lf 33539064438813) (lf 125351842578476) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622493337) (lf 9371909871923351961676) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148555360443678910) (lf 1153049057351761932) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123156108132496) (lf 117655797940252) (lf 8560226106682844512324) (lf 123156108132496)) (node (lf 125908377247941) (lf 1035923579323858990) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1144030862041284692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 7305631310497920057364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 8560009910810986151962) (lf 1006739467)) (node (lf 3020201997) (lf 1144026466142371916) (lf 3020201997) (lf 3020201997)) (node (lf 52232238784527) (lf 113263388508236) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927727) (lf 1022418281220735008) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 1089580) (lf 114359947362336) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 737324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 918836586081779770) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147479) (lf 81373255860236) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 98962086723612) (lf 936849883871707192) (lf 102815008776339)) (node (lf 138551150198964) (lf 11677679662) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690001999) (lf 1144026463994773580) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 1153009475066789902) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 138546787516444) (lf 8560262142076933308496) (lf 55528894308389)) (node (lf 127007486173379) (lf 126455917625396) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 117655798153302) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227973) (lf 1153022669609173012) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 127553281785876) (lf 1204357)) (node (lf 10847144907794660253702) (lf 810743601041932334) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399367) (lf 927840485325258804) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1144037459111051360) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 936833391197290522) (lf 81000834017453136398098436)) (node (lf 385069) (lf 10604183642) (lf 385069) (lf 385069)) (node (lf 62127843434569) (lf 117661971955796) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 1022420481854636088) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371656237060) (lf 1144040757645852679) (lf 1153024869706203172) (lf 83418980840616371656237060)) (node (lf 32439015923739) (lf 112158239719468) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415303) (lf 9298122885732774887482) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 90169349013516) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615247) (lf 102262098051100) (lf 7969930291925018607676) (lf 88521357615247)) (node (lf 4228325409) (lf 9298077843139431333934) (lf 4228325409) (lf 4228325409)) (node (lf 141302345375905) (lf 1135020364117262414) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162391) (lf 107761669537806) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3473755) (lf 90170020102166) (lf 1351813)) (node (lf 7046766629) (lf 1144013272002838580) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1008905279020679220) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 1022405085738827788) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 10604306460) (lf 7305658338692754096160) (lf 113811198697611)) (node (lf 1482805) (lf 1144052854421438588) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 15301640282) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 124807858077766) (lf 2023603) (lf 2023603))) (node (node (lf 711652314142883974) (lf 139648580960284) (lf 1153025969352065062) (lf 711652314142883974)) (node (lf 9224227824150620029082) (lf 117653784674348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769429) (lf 927853680941187148) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 855760901323079692) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214830105) (lf 113257214492700) (lf 118760007204926) (lf 2214830105)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 963886876543598676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 8559964871516177481748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3506533) (lf 1153025968278323222) (lf 1253511)) (node (lf 3154468875) (lf 102265185501242) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323533) (lf 1144013269855305780) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1044959918052671508) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 112160790339660) (lf 7674701306558673305632) (lf 5436088337)) (node (lf 103915996995733) (lf 954862082686615596) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134419) (lf 15436021862) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 5903597691702104670220) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 927837185984806940) (lf 7674701319752812838968) (lf 10805780631)) (node (lf 4094074909) (lf 139646433361964) (lf 4094074909) (lf 4094074909)) (node (lf 977398781112287384) (lf 1144026463994593356) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304291885280) (lf 81373390077966) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 2885984291) (lf 125351037190172) (lf 17181474884) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1135002771931398190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 117655261102166) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309881) (lf 720657310548230164) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 91269800181786) (lf 10403029131)) (node (lf 1433647) (lf 113260301779022) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 125358016593996) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 15235022880) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403094675) (lf 14227767301) (lf 118757993938976) (lf 10403094675)) (node (lf 3825639465) (lf 917548) (lf 3825639465) (lf 3825639465)) (node (lf 1098997070630109380) (lf 7822347331036307374138) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 6789077436038792790028) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265185853586) (lf 1135006070465789980) (lf 972878680890736696) (lf 102265185853586)) (node (lf 4228341807) (lf 11677859886) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451415) (lf 8412670173988967317582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 747675609777618958) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 95668115193900) (lf 17181573200) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 139650057355316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 123152819290202) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227975) (lf 846758100114833428) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3440973) (lf 8560145015501272629268) (lf 286725)) (node (lf 125906229469349) (lf 113260301500460) (lf 17181638744) (lf 125906229469349)) (node (lf 4899528773) (lf 837768494254080052) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642281) (lf 1144039658134208602) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3252619) (lf 1153022670011826202) (lf 13624270987)) (node (lf 105015105904807) (lf 1144030864188883028) (lf 105015105904807) (lf 105015105904807)) (node (lf 113813078204559) (lf 139651667968076) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1022425978070679588) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 1106032) (lf 140748226543648) (lf 14161207443)) (node (lf 8120639513) (lf 927843783054671916) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070629994644) (lf 927843785336537146) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872496543863466164312) (lf 84671790792716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537319477275) (lf 14227767324) (lf 140749837156408) (lf 33537319477275)) (node (lf 140200551866543) (lf 7896044228741662457902) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 8265105228598277226574) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 101164599672846) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3539285) (lf 5903651740395191353366) (lf 1597579)) (node (lf 8486285992611741450374) (lf 95668115554350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 954862083089530932) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1135032458745348196) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3359103) (lf 127553684439066) (lf 1171471)) (node (lf 925713) (lf 1035953269224816740) (lf 925713) (lf 925713)) (node (lf 101553310987325458780586000) (lf 14228062292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 1022424880169648188) (lf 811059) (lf 811059))) (node (node (lf 954846693886673028) (lf 102265185058844) (lf 127554355527716) (lf 954846693886673028)) (node (lf 94905178124557991190806554) (lf 113255738097708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1108004270019068102) (lf 1135009369000984634) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 6936804511016068513804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 87421577519247) (lf 954875276826345500) (lf 972880879913992252) (lf 87421577519247)) (node (lf 466977) (lf 8412643134799017001006) (lf 466977) (lf 466977)) (node (lf 1153045214162190496) (lf 8486529207877977800782) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326231) (lf 118756785979406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3342687) (lf 7305739397988488773654) (lf 319495)) (node (lf 12416524455) (lf 14362591318) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 8486529193584326639668) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023323630321834) (lf 15234859020) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842271574581174406) (lf 123151744991237) (lf 7674674284960909033504) (lf 7600842271574581174406)) (node (lf 33538930286613) (lf 927837185984806956) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229187940496) (lf 17046683738) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 1044959922079203408) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 112155286667292) (lf 140748629196838) (lf 1677910037)) (node (lf 4094124085) (lf 125351037190188) (lf 4094124085) (lf 4094124085)) (node (lf 103972048137830297584074776) (lf 8486457149184428113996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358953151) (lf 936825694615896076) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6509830169) (lf 116556286296092) (lf 1044939574134685758) (lf 6509830169)) (node (lf 97926681115943860034904068) (lf 1135002771931217966) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 8486529211176512684116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 84672327663636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384593) (lf 3309929) (lf 10067099670) (lf 1384593)) (node (lf 11745452171) (lf 112160789971020) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697804) (lf 12482986042) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 124804636852246) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 10604306544) (lf 7674728328156437577760) (lf 10805715085)) (node (lf 101716973625493) (lf 1135006070465789996) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 17046683760) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 5682263784414951669772) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 95665028186140) (lf 107764488110136) (lf 14563877013)) (node (lf 33538661785629) (lf 810743596478529582) (lf 33538661785629) (lf 33538661785629)) (node (lf 12765696389844703002650) (lf 1026932873280389196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 6125012664882062114830) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 1144037459110920220) (lf 1153035867104346182) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 112162266251316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 9371954913417183887446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506491) (lf 8560027921910960783380) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3440975) (lf 8560181044298291658772) (lf 548871)) (node (lf 1026919682161262724) (lf 123155906297900) (lf 2097246) (lf 1026919682161262724)) (node (lf 5436416069) (lf 918833286070501428) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542568) (lf 138546787582042) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1155085) (lf 3449251) (lf 846761398649716762) (lf 1155085)) (node (lf 131404458745999) (lf 117658348290134) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 123159127523406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211025) (lf 1044959919126413348) (lf 7584211025) (lf 7584211025))) (node (node (lf 1220629) (lf 116555749425157) (lf 7674674287159932289060) (lf 1220629)) (node (lf 12416614552) (lf 1008908577555300396) (lf 12416614552) (lf 12416614552)) (node (lf 48934106488855) (lf 954865381624414266) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 7674566187574735667212) (lf 1024123) (lf 1024123))) (node (node (lf 18143888187405) (lf 15301640220) (lf 7969849227131725791292) (lf 18143888187405)) (node (lf 139650796044462) (lf 837765196256067630) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315920) (lf 963883578008715342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 846754801579950094) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 1384489) (lf 95668115800110) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9371900851529957670964) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 126451891175526) (lf 1941731) (lf 1941731))) (node (node (lf 9961593105863934074886) (lf 3473791) (lf 6789140497428692369440) (lf 9961593105863934074886)) (node (lf 11289668610479358230546) (lf 126454441377894) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 114912858317001) (lf 125358687682646) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056437) (lf 1044959920737026108) (lf 2056437) (lf 2056437))) (node (node (lf 1252013892092182534) (lf 117658348077084) (lf 101166210285606) (lf 1252013892092182534)) (node (lf 103916399648939) (lf 113257751363628) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108004270018969750) (lf 1135009369001164858) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131196) (lf 1153022669072302092) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7010483411371519295630) (lf 1026932871938015260) (lf 140750105591868) (lf 7010483411371519295630)) (node (lf 13356277955) (lf 9298086850338686091310) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 113257751642190) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 140747018584078) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3473761) (lf 828744801116946454) (lf 1368199)) (node (lf 15637881001) (lf 15436333158) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 1035926877858742324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 15234875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 10604306476) (lf 1153022670414479392) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 95665028186156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 139653010145376) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1044959922616074328) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797333) (lf 126450682658844) (lf 7305757431078695960632) (lf 2214797333)) (node (lf 33539064504365) (lf 138546787336236) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441764505) (lf 963882477960216652) (lf 119311441764505) (lf 119311441764505)) (node (lf 9445881521099734106302) (lf 127552744914956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521290481808) (lf 1008923970718318620) (lf 8560181070686570725444) (lf 88521290481808)) (node (lf 117111747322053) (lf 8486529190285791756334) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003056068993060733092) (lf 1035944470044786772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162419) (lf 6789122476433113088020) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1646761) (lf 3506539) (lf 6936696432321592819738) (lf 1646761)) (node (lf 3020251173) (lf 112160790151244) (lf 3020251173) (lf 3020251173)) (node (lf 44535523139655) (lf 12483231802) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 15234973722) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 139648580960263) (lf 7674737335355692335136) (lf 1204243)) (node (lf 6936804533563976614036) (lf 13825065004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 7600977394952135344186) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 837768490630152220) (lf 108863999754296) (lf 1269787)) (node (lf 139100906021045) (lf 113261375242286) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034775) (lf 9371981929517390020684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 7305631307199385174030) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 126451354222620) (lf 140750776680518) (lf 12013887651)) (node (lf 118211393167559) (lf 12080332852) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 9371972927815693402198) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 7674674278363839266836) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 1153035863748902932) (lf 286739)) (node (lf 10846892702916925472774) (lf 10604183596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 9371864822732938641460) (lf 7047094345) (lf 7047094345)) (node (lf 128108407095464) (lf 1026943867859796064) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 107762474844186) (lf 80999653353768227677749252)) (node (lf 1071961176664260750) (lf 123155906297946) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 13825409102) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1022435873809694758) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 117656804786262) (lf 7674692301558441803812) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 927853678659469356) (lf 1531963) (lf 1531963)) (node (lf 103367511432038389123694614) (lf 9371900854828492554298) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 8560009903114404757516) (lf 2072827) (lf 2072827))) (node (node (lf 10478020867438799962124) (lf 16912449564) (lf 108864268189756) (lf 10478020867438799962124)) (node (lf 516157) (lf 7822338317239982850094) (lf 516157) (lf 516157)) (node (lf 141302345441489) (lf 1026933971449757774) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227925) (lf 855762000834707470) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3359067) (lf 1153009475603660822) (lf 565253)) (node (lf 7046766631) (lf 963869286907691060) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 963869283820683316) (lf 5302214667) (lf 5302214667)) (node (lf 1958115) (lf 1144040757646000230) (lf 1958115) (lf 1958115))) (node (node (lf 113811198713999) (lf 126452897726469) (lf 8560027928508030550048) (lf 113811198713999)) (node (lf 12550824099) (lf 139648580960368) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573265) (lf 138552827412566) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 1022431477910601798) (lf 2056439) (lf 2056439))) (node (node (lf 118207768879251) (lf 126454441230364) (lf 104464745218086) (lf 118207768879251)) (node (lf 105015911276699) (lf 116555749425196) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 7896134317226884448332) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 846753702068322316) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 954876376337989660) (lf 114361960628286) (lf 855771900802154638)) (node (lf 14161600707) (lf 8412679163596036030510) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 963886874530332756) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 7010438369321756573716) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3391845) (lf 8560136009401529499670) (lf 598057)) (node (lf 3959791659) (lf 17046945918) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 1135006070466281524) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1022425976996937748) (lf 7315693613) (lf 7315693613))) (node (node (lf 139277) (lf 1294343) (lf 846764697184600096) (lf 139277)) (node (lf 101716973740197) (lf 12080021548) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916739) (lf 138553766936676) (lf 14295916739) (lf 14295916739)) (node (lf 8389566565) (lf 2097379) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 139646432804892) (lf 846777891324133432) (lf 5972959257)) (node (lf 68723570860077) (lf 126451354222636) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008925627905638600) (lf 1026932871938129996) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304359002337) (lf 5903624714399380570126) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1008894837821472912) (lf 1135024762163740700) (lf 8560262135479863541828) (lf 1008894837821472912)) (node (lf 7822338331541218279556) (lf 1035923579860729902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 1135023662652391508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 7674566191972782178324) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 1153009475872096282) (lf 1812045835)) (node (lf 4094009357) (lf 963883580558852174) (lf 4094009357) (lf 4094009357)) (node (lf 52232104501263) (lf 116561923440716) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 1022420480244023328) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 95666572230702) (lf 936836689732173856) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 15033172012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 918836586618650682) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 666609716973174796) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008776331) (lf 1026919677798285340) (lf 8560226100085774745656) (lf 102815008776331)) (node (lf 16912982202) (lf 123156980039726) (lf 16912982202) (lf 16912982202)) (node (lf 69825498701911) (lf 1135019264605880396) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 90169483231246) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 139646433361948) (lf 1153040265822011472) (lf 55528894341157)) (node (lf 127008023044291) (lf 12080513076) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 1144031961552912470) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 7010609506107596963860) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 17181081620) (lf 1138823)) (node (lf 96218610196643) (lf 11678236718) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 927840486801653812) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1144037459111116896) (lf 892971) (lf 892971))) (node (node (lf 79174300680324) (lf 3441021) (lf 8560226083593100328986) (lf 79174300680324)) (node (lf 7583686701) (lf 139648580960346) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192783) (lf 14227816532) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 1022435875017654328) (lf 974947) (lf 974947))) (node (node (lf 117108257235091) (lf 138546787581957) (lf 8560145024297365651492) (lf 117108257235091)) (node (lf 94905178124558541550665770) (lf 1135019264605519916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441649815) (lf 9371909862027747311674) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 738667311011233804) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014166282395) (lf 102262634922012) (lf 114361826410556) (lf 105014166282395)) (node (lf 516129) (lf 7822347324439237607470) (lf 516129) (lf 516129)) (node (lf 140752589619408) (lf 1144027563506221134) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211543) (lf 108861181181966) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3490139) (lf 7305658333195195957270) (lf 1613957)) (node (lf 466985) (lf 12483543098) (lf 466985) (lf 466985)) (node (lf 13758980291) (lf 98963563429940) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 1022407284762116108) (lf 1859787) (lf 1859787))) (node (node (lf 113811198828687) (lf 2953019399) (lf 91270202834976) (lf 113811198828687)) (node (lf 31339638579237) (lf 810743593928343596) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 15435874394) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 1044959921408114758) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 95660598984732) (lf 114360350015526) (lf 7895918115861830975622)) (node (lf 9224227824150619963546) (lf 117655261069356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865689) (lf 927853681478058060) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902398014) (lf 8560145011103226118156) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528777241) (lf 1144027563506122780) (lf 1153040264614051902) (lf 53328528777241)) (node (lf 55531042021443) (lf 9371909855430677545006) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 9371909876321398472788) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 1153003977911222292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3359079) (lf 108861718052886) (lf 1384583)) (node (lf 3959775267) (lf 1135009371282964538) (lf 3959775267) (lf 3959775267)) (node (lf 130305886822541) (lf 112162668904506) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 1022425977131155478) (lf 16980484325) (lf 16980484325))) (node (node (lf 663569) (lf 113260301967438) (lf 104464342564896) (lf 663569)) (node (lf 99517816152213) (lf 963869282075574316) (lf 99517816152213) (lf 99517816152213)) (node (lf 963886882651390098) (lf 138553901154406) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7852564533) (lf 6124958620587021942796) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 954858784151683100) (lf 104465953177656) (lf 12416393367)) (node (lf 8389107765) (lf 139646433427500) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905540248) (lf 8412724216084984234060) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304291885280) (lf 8559955861018387841038) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 3422855203) (lf 7516930076) (lf 140750642462788) (lf 3422855203)) (node (lf 8412670172896167501956) (lf 1144009971320356910) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777095) (lf 117655797973078) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 8560009907512451268628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3359091) (lf 6936804518712649908250) (lf 11476770955)) (node (lf 3154468903) (lf 113260301844558) (lf 3154468903) (lf 3154468903)) (node (lf 114912858300559) (lf 126457528238156) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 16845635616) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 14362001413) (lf 1153040262600785952) (lf 12013707411)) (node (lf 3825639449) (lf 983084) (lf 3825639449) (lf 3825639449)) (node (lf 972894631594852500) (lf 7896134307331279798330) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783959) (lf 82472767504396) (lf 17114783959) (lf 17114783959))) (node (node (lf 102265185853578) (lf 1144013269854748700) (lf 1153040264211398712) (lf 102265185853578)) (node (lf 8523341883) (lf 11677925422) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 954876378217087054) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178765) (lf 1153012773601722382) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044227608580) (lf 98966650126380) (lf 140751447769168) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 7527109350565335220276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 123153356161114) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260743) (lf 8560136008302017871892) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 107762072190996) (lf 548869)) (node (lf 810740302977712260) (lf 116558836432940) (lf 140751984640088) (lf 810740302977712260)) (node (lf 5436416071) (lf 837768494790950964) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 8053981274) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 3375481) (lf 7010609509406131847194) (lf 11476885643)) (node (lf 96218744414351) (lf 117658348109910) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 116562057658446) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712428351662) (lf 1022431475628900388) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013756563) (lf 17046683655) (lf 1153049058693939232) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 954865381221548076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1761367) (lf 9298086856935755857978) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 1153006176397639692) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944730714125) (lf 14362001436) (lf 1153049060304551992) (lf 15944730714125)) (node (lf 140200551866527) (lf 837765194242801710) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690018337) (lf 8412679181188222074958) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326221) (lf 828740403070435342) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3408215) (lf 84672461881366) (lf 1335443)) (node (lf 1035920284480454790) (lf 1008901984646594606) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 8412670159695316156468) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1144039658134306916) (lf 614443) (lf 614443))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 17181130778) (lf 9961448974183116652550)) (node (lf 11216124825265393434640) (lf 125354929684580) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 101553901283135817486237712) (lf 138552693194836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 1022431477239513148) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 112160789856284) (lf 17181212708) (lf 954862087049461892)) (node (lf 105016045559987) (lf 1008919572671741996) (lf 105016045559987) (lf 105016045559987)) (node (lf 972895731106496662) (lf 1144016568389943354) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719037) (lf 7231952416195958210572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031895) (lf 963882476215304220) (lf 12617236540) (lf 105014032031895)) (node (lf 1441185969646010400) (lf 8486430111093989425198) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1153045214162190496) (lf 1026933972255146062) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277083) (lf 9530228750) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3375457) (lf 7674674279463350894614) (lf 581639)) (node (lf 15637749927) (lf 1294426) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1026919678603984948) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 16845471756) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 125351036682247) (lf 101165807632416) (lf 7600842271574514024582)) (node (lf 31339638464533) (lf 963865983540641836) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 140752723771472) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 113254932512796) (lf 1153049059096592422) (lf 2214797335)) (node (lf 4094124077) (lf 126450683035692) (lf 4094124077) (lf 4094124077)) (node (lf 103972048137830297449857048) (lf 954875279242330188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304358887615) (lf 1153035863212032012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756950164750401552) (lf 1135023662652096540) (lf 140750239809598) (lf 10625756950164750401552)) (node (lf 117111747289283) (lf 1144009971320176686) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307497435301) (lf 1026937270790029396) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309863) (lf 8559982885914686996500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646737) (lf 3359083) (lf 17181098006) (lf 1646737)) (node (lf 12550758563) (lf 1008918477321011276) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 125356808634426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211047) (lf 1044959918186889238) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 10604306552) (lf 107762877497376) (lf 14026940557)) (node (lf 134702591025317) (lf 1144013269854748716) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623812) (lf 16912449656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547861) (lf 5903624713299868942348) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416458905) (lf 95665565057052) (lf 1153029269094957112) (lf 12416458905)) (node (lf 68723570810925) (lf 810743597954924590) (lf 68723570810925) (lf 68723570810925)) (node (lf 12765696389844702937114) (lf 9371972922318135263308) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3416479) (lf 7010456380421731205134) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 1035953265466703900) (lf 1153040265150922822) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 113261777895476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 8486529212276024311894) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522875) (lf 7010510426915794632724) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3457359) (lf 114359142055956) (lf 155659)) (node (lf 1026919682362613892) (lf 125354929586220) (lf 17181769832) (lf 1026919682362613892)) (node (lf 5973286981) (lf 8412634130898297126964) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 139646433427546) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217674763) (lf 3473785) (lf 1153024869035114522) (lf 42334217674763)) (node (lf 855780147877691534) (lf 117658348355670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071971074416656526) (lf 125358150811726) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129722695761) (lf 1022424878693253158) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801122323) (lf 116555749425159) (lf 101166076067876) (lf 46732801122323)) (node (lf 101716906541208) (lf 102262098051116) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641372183) (lf 8412670162993851039802) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7969714092754625363980) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477269) (lf 15435874332) (lf 104466221613116) (lf 33537319477269)) (node (lf 139650796044446) (lf 9297996778346138517550) (lf 139650796044446) (lf 139650796044446)) (node (lf 1585320401457315872) (lf 9298122896727891165262) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260687) (lf 8560136005003482988558) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3227993) (lf 7969714098252183502870) (lf 106501)) (node (lf 2751782949) (lf 1135002774213197870) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 963869282344288308) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1135033558256975974) (lf 2056429) (lf 2056429))) (node (node (lf 96216999387275) (lf 3506559) (lf 6936714450018637217824) (lf 96216999387275)) (node (lf 12550840499) (lf 1144040759793533030) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 126458199326806) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 15235268670) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 10603937820) (lf 8560118003799113007142) (lf 10256777027746147745798)) (node (lf 103916399648923) (lf 1135020364117164076) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108003719927611542) (lf 1144016568390123578) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975676) (lf 7010609501709550452748) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720663361889681550) (lf 1035940071326973980) (lf 1153049060572987452) (lf 720663361889681550)) (node (lf 13624713411) (lf 9371873826633658515502) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1135020364117442638) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 1153049057485979662) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1153022669743390742) (lf 1630343)) (node (lf 1044936279962468516) (lf 1294448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124496039062568972) (lf 1035926878395613236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 1044959917650018318) (lf 7584194605) (lf 7584194605))) (node (node (lf 139279) (lf 95668115193861) (lf 7674692299359418548256) (lf 139279)) (node (lf 93091568025196665124454420) (lf 95665565057068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586627) (lf 126459138850916) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 1859678) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410069) (lf 7516553244) (lf 7674692312553558081592) (lf 3825410069)) (node (lf 33539064504349) (lf 139646433181740) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509721) (lf 963882478497087564) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153061709118619838) (lf 17181016076) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1008894837821472912) (lf 1026938369496236060) (lf 1153030369411907652) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 1026916380069101614) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1035944470581657684) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277107) (lf 6936696429023057936404) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7379454317793767374980) (lf 3539307) (lf 7674566195271317061658) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 112160790216780) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784583) (lf 138550948364346) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 1044959918455324698) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 139648581034110) (lf 108862389141536) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 14227767340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 8265060181606887161914) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523817079) (lf 7674512144379207122956) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 927840484519739420) (lf 891813887597920312) (lf 50031738724379)) (node (lf 12685099188) (lf 116559910174766) (lf 12685099188) (lf 12685099188)) (node (lf 53332690034767) (lf 112158240014412) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 7674566188674247294990) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 126451891093532) (lf 1153049061244076102) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1035945569556414550) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 118757188632596) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 138549069316140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 7822347327737772490804) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1035951067114553440) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 108861986488346) (lf 81000833945388945089052676)) (node (lf 1071961176664227982) (lf 125354929586266) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 138552290541646) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 15235072038) (lf 958563) (lf 958563))) (node (node (lf 83418980732527781374738436) (lf 1144031961552699399) (lf 103365099356196) (lf 83418980732527781374738436)) (node (lf 33539064487963) (lf 112156226453548) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441748167) (lf 963872580879171642) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 1153009474932572172) (lf 2089211) (lf 2089211))) (node (node (lf 10478020867438799912972) (lf 17046683676) (lf 8560181066288524214332) (lf 10478020867438799912972)) (node (lf 4228358177) (lf 8265060175009817395246) (lf 4228358177) (lf 4228358177)) (node (lf 123709622460577) (lf 113257214591054) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 8560145012202737745934) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3391835) (lf 6789140491931134230550) (lf 1155205)) (node (lf 335909) (lf 98966650617908) (lf 335909) (lf 335909)) (node (lf 6107521091) (lf 963869284357554228) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 138546787582064) (lf 2056431) (lf 2056431))) (node (node (lf 96217938911371) (lf 9060614149) (lf 1153011675298037792) (lf 96217938911371)) (node (lf 12550824083) (lf 138549069316216) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 139652339056726) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 1022435875957178438) (lf 2023651) (lf 2023651))) (node (node (lf 118208171548823) (lf 10604118044) (lf 855775194974240806) (lf 118208171548823)) (node (lf 105015911211163) (lf 116556286296108) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348809) (lf 927853679464792140) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826438225983) (lf 1153024868095590412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771350710796430) (lf 113255738097692) (lf 936853182406590526) (lf 855771350710796430)) (node (lf 14161633475) (lf 963865985285799982) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 8412679184486756958292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 7969669061156398088212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 1153024868766679062) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 918836589168787514) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323589) (lf 1144013269855240244) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1022435872601735188) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 1294471) (lf 8560136014899087638560) (lf 5435957261)) (node (lf 101716973740181) (lf 837768490630152236) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 139653278580836) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 2097403) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155865) (lf 11677319196) (lf 8560136028093227171896) (lf 5973155865)) (node (lf 68723570860061) (lf 126451891093548) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265118743802991411352) (lf 112157702963276) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304291885280) (lf 6124985643284297842702) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 123156108083344) (lf 1144031961552699420) (lf 13154107460) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 9298194936729743179822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 1144030862041350228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 7969714097152671875092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812062219) (lf 3441009) (lf 90170288537626) (lf 1812062219)) (node (lf 33538124849165) (lf 113260301598798) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 117661435084876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 1022424878290599968) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422773267) (lf 1135002771930857477) (lf 8560226086891635212320) (lf 3422773267)) (node (lf 9002857885867424645268) (lf 15301640236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771093) (lf 9298077849736501100602) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800663) (lf 1153002877862707212) (lf 8523800663) (lf 8523800663))) (node (node (lf 837756402512576650) (lf 98963563118620) (lf 1153035866164822072) (lf 837756402512576650)) (node (lf 16912982196) (lf 125356003328046) (lf 16912982196) (lf 16912982196)) (node (lf 69825498701903) (lf 1144026463994839116) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 7305658328797149446158) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 138546787581980) (lf 13959413840) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 12080578612) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 1135024762164019286) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162439) (lf 7674692292762348781588) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1044916484390502420) (lf 1204359)) (node (lf 127004935774371) (lf 918829992099020846) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012103) (lf 927840487338524724) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1035953266674679908) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3473789) (lf 1153035864151556122) (lf 918813498284261508)) (node (lf 925743) (lf 1026943870946803808) (lf 925743) (lf 925743)) (node (lf 62127843434513) (lf 125358553464916) (lf 62127843434513) (lf 62127843434513)) (node (lf 974931) (lf 15235219512) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 10603560988) (lf 114360215797796) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 1144026463994478636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415255) (lf 1026922976333479994) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 1153011673955860492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88521357582479) (lf 1135009369000722460) (lf 936852082894962748) (lf 88521357582479)) (node (lf 499769) (lf 7896134300734210031662) (lf 499769) (lf 499769)) (node (lf 123709555343520) (lf 8412724217184495861838) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227927) (lf 1153030365788028942) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3539291) (lf 91269531746326) (lf 1105927)) (node (lf 860201) (lf 13691502668) (lf 860201) (lf 860201)) (node (lf 13758980235) (lf 1144013269855060020) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1022420478901846028) (lf 1859755) (lf 1859755))) (node (node (lf 6420178585566483398790) (lf 229381) (lf 8560036935707285307424) (lf 6420178585566483398790)) (node (lf 33538661834773) (lf 11677319212) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 917594) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 1022435876628267088) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 98959536521244) (lf 1153035864956862502) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 117655797940268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297584173128) (lf 9298086866831360507980) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 14093884496544365527102) (lf 107761535320076) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214830097) (lf 963886874261880860) (lf 12751454270) (lf 2214830097)) (node (lf 55531042054213) (lf 1026916379263713326) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 1008922871206723668) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326245) (lf 5903651739295679725588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646727) (lf 3408231) (lf 114359276273686) (lf 1646727)) (node (lf 3959775243) (lf 1144016570537721914) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027697860) (lf 113262180548666) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 1022431474689376278) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 117658348478550) (lf 855771896439357472) (lf 9731956877)) (node (lf 103916265447589) (lf 98962086723628) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 139653412798566) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7010402336126691033100) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877015) (lf 95663551791132) (lf 855785090578890808) (lf 14563877015)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627771322520) (lf 9371954907919625748556) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17249059040) (lf 6124994650483552600078) (lf 17249059040) (lf 17249059040))) (node (node (lf 2886000675) (lf 8053800988) (lf 1153049061109858372) (lf 2886000675)) (node (lf 1630279) (lf 1135002771931463726) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1135024762163773526) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 1153009475469443092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624254603) (lf 3391859) (lf 7231952423892539605018) (lf 13624254603)) (node (lf 4228243495) (lf 1144027565653999694) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967751) (lf 13691125836) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 1044959918857977888) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 15435874309) (lf 10738188320) (lf 14161191059)) (node (lf 8120639541) (lf 16912449580) (lf 8120639541) (lf 8120639541)) (node (lf 1098997070630109332) (lf 927843783860142138) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 5903651734897633214476) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 12482723868) (lf 12348801080) (lf 102264984453258)) (node (lf 8523341871) (lf 138550143057966) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418639) (lf 954876378753957966) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195149) (lf 6936804512115580141582) (lf 3195149) (lf 3195149))) (node (node (lf 99517145063587) (lf 1294380) (lf 1153049061915164752) (lf 99517145063587)) (node (lf 8486466157489772093574) (lf 7822257255745224917044) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1144037459110920282) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 1153024868632461332) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p37019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f760c0818d1e011c9639287dca58f1c34963871ea68f145c364534585560b2a42cc2b90d911f5e165885910f61f5a9a1c1f51d054d061178e989bcb379402b409b80ae379404d4835906a229c423858c8f1321ec42c40a98082224c3c480a8a67f0104054533d8cde17523bac8850eea015a3dac81b038e1fa43da533b89524c7e98f8056a673215c446889ca66f14740da482d905a1e6e449879a90ff226c43f86a8a657071c995879e8f2722543c94de5a64e1dca6ecc0ef025d36166c2856d0ade15c46c84d859b0a368c2bc8de49b0b15ec2be8d849b27364c2bf8dd8a66b37842b98d9ca66715d42bb8d82a4eb057c09d477fa4ea1dfa998c3fd09252b961ad835f15c9220644688810d511f4e44d87d2905f2214417532f8f5a4cb64498788a65722143d8531ba6564c6c6ef532b8af615fc6cd532986fa31ba409c813264f22543bf532581d201ba991c77f112a1e720fcc05703f21ee43b9477780ae1ddc418532180ae12ac98fc775110a205298ec049053120f6071806e82fb1bdc2bd84cd0aca20f442887e5115e0c84311874082f705f4010817aa63715f46c75319a42e1b5c30d871c8a0b0c84988856a89fb13f43588504a62f0ed41d684faa62b03a40ea931380d6130a988c7e70fde20fa987c7170df619ec3a6530d8b22490e9218834a5071c54941473f8e2215c41be873e90532234414480b8cd61264314880b08ed4af6334857b0dee4af23e4c71302de1f22985c7ef0fcd4c26213852690c721ec43153078c6218ac24485950a4d229645287dd0e771c3c39d86a106394c16424858ea607491444b53018b061d8297fc4cd0ada158a97ec8470b214bee44d8848a51316ac94452f98dea19bc39c52a587c61752427c84f25494bde04983c1089d4bd621d845ea5e71094037523f8e321cbc39886b3247d4bc63bb805690d3092c309480b90d2226c40547db90861f6a977c4cd0a254b762a492dca5db1c641c28750a5d71dbc39c52e98cd21ce2435c86b0c514b9e37e874a8ecf1d9c44c528781263d2a3b7c711114a22a43b78767112e20dc943861b0e454a6e38884310cae4a6a972c2630c894b8e38c8263070a1a0c3a986bb06814b8605e848ea5bf0f4c22f52dd89a614a296dc6b30d8e13fa96cc71904c60e1434183390d761d4a96bc8a710694a9638885670aca188495252d58e1e1cfa969c8490b214b4633a873ea4771c6491d484f8e1a2294454876f0ece225c41b92d08ed71dac42752d18ace159430d86990e394b3e37184fe8ab314cc28945558aaa01ac2ac52cd89aa135c016452d8e320e1c3a945278a5a1ae429352cb8886110401652c98e1e1c74963d28b258b1c3c37a866f0e7517662d585d8a58716bc33e83f70dfe17a2960c2470486172a95fc5af0b66089295ed21d0e71219e3b788670c514aee3148897114e219a95cc76b10794ade2a9806ea56b195c959c57d0e1e4ac438e88970ede20d445287eca56315f421986750e1e1a5434c87390982158a957c89b106d4ab621f843d00594aae39c84c1898220da954c02902f10ede04483b7021200b2953c5ed0bad4a9634f8738a54716c42d9802ca5431bdc2bf8738900f21ec403529f8cc21cc294ed21310e54a6e4548767106e22943b788970e3a1a642b152998cd24a5e387873aa52b197c32252938b5a1b8432e85caa52307ac115528f817a098c1c18294a51b098c14a528ba4fa2292430c88d10c10c361868628a5130f8c2ec52878e22158c34c87208e731c3c39c5285892a1a4a941c6e30e554a062b1844d106a229c401527f906a49f64538896a4f7088c33f8226a4f30134111867f24951dde438877685ef0eb41fd42ed85da1acc17b52778f2649d644a87aea4e703fc07e86c8a4e30abc19c526f8d761b1c292526d847a08fc86545e38b5e178c322526b83c60822874c04f076610ec1fc50e5a1ca43a420690f6a1cb105420890e4a4d3106420d845ea4cf05ac215925ea4cb19f4931c43b0c894986008800104e207da92fc04d048a01ba92ec0fb0245496e1c58683071d49660088001047207da92bc0fb02c6048a92ac1670399494e027841f00dd4946883869121f1493e2d787170df61b22926c0fb05ca048a04ec03701391ee644a87b8a497090c02681e3044d1fde44987f6900b12dc03747258ede225c39247c986461a9c2b4427983ea0d9413c47698e2a1974370872c84f30f0436d80930b5216f442b87690f92201413c8627089d49260318556a48f1a142495245914e1f72921c8a7108d13063b388a8897712ec03384c0a4830fc401647df8e1e1f7c3f287670ed622a441e87390c42159a13cc65b04f148a62d486dd0caa48a291fc633067148f615782f48b9316b42e4523b86760cf435986330e6548e63cf88850f191fb6387867508661ce434f85628edb1db43f65237a426211a91ac7230c3a0c72919c3c9005948c62d683d30b9d489618f869b244948be454922d91361f7a13cc09304f148ae155831ca45307d42de522786164332912c3210c3a1c7a911c4250c2548863878835106e1dbc3b3889711521c7430b8738a43f1e244498810a43b18a4454830d913621a2185c30d00d20c2a90dc5390de6486636982ff0e11485e38884cb0ac548563f59213914e2292306c6e30e65074e1af8093032907460e8806303a5182e305806d0c19) (ReplayFast.packedGroup 6 0x20e29e2c16302454f0e1318338a78316b41e98501277f49cc09153bd8bde48d63299234a54b4a9444d53bb895e168a8a3d14724214ee693f871ea76f0f048ed4883a55e1d9c44153b5825e4ece3cd8764a7631b9c2e453af8dc217229d6c3d309a6152437384faa75712bc9d4c43b25bf197c96f53a7810203029d2c4af087612229d1c6cf0bde16e2432c43110c94e8634192e6a73f1a0c3a8539da486163a9cdc5b92733139c411885aa72f195c38e53958cbe1b9c1e985c8a72749fc39053918cba4a0a9c7c6cd2663195c998938da4fe1c729c5d30306414e2607180c4a70f198439653858d024b9a9c1c6610e554e0629d858ca6e303a40e7533d8ed61632998c4cd263310c42b152ff87be175295ec4330ac54a962739281903e20e293ec10102754986368853b0e094936293852509b604ea91ac3c10b7148ae340874a901b20344148510a44b094c42b448b8c72122a8a3d1850e06481a6ecc3ad07f9229e29a8704913710c490b409b805e026a282c7130a09225638792bc901710bc40548938e224a02446c70d2469222e0249146910b007499847c988621f220bec71302f9220e386931890fb1c34912487b8df24a923f6c57d0fd921e62d593708fbb063c3ee48718e2648aa437c0431bb121b62d5933c90d71c3c93e48658e224bfa42ec23724c121560b1924c86431c4c19045b98b5216e208ac031022917562d585d483f700cc0fd41f7806607da1e1c035078502660178098812b00bc04a4097805e025a097c043025d04ce02181328263010c098412d808604b208cc0310231029e02080a68157010405540ad808202b210bc045042d08660228218842b011410a411b8062046a1e2c035078907f601981fc8437011410d41178062045a1f3c04707cd0fa602383e887cb011c1f243eb808e0faa39ec70f0e79175e2d585d690a3226c42a47cd914e1f3240bc8a710b91f1643887c48f7721c43dd478390e21e0a3c7c8710f1d1ff643888168ff721c43fe4017910a005a3f9c8850fe51f0e44287c28f3f22143cf4795910a1e523f7c8850ff51f663f787d88f571fbc3d5482b90a220aa411c8511045202642888088f5321443d4485790f621aa422c87b10f1210e446888a8fab22343ea481f911a207a419c88d10ad1fa63f488448feb1fa43fa481b8fd220ca400c7e910351ffe3f487fe8fe3210c43247cb90861f2a3e3c8430f8d1ef642187bc8873225421c47cf912a1fc23bcc8930ef11d8e44987628f83224c3e046a991061aa23e6c87d0d5118a643786288ef721b43144439900210e2156c7cf05591de63e682ac80af1dec02b47738ef2015a3b8c77300ad1d963b88056802f1d9400b47e78fce1fbc4588740a54f199c2d592a6906f22a444d88370ad54b4638792d0863b1c4c18e43258e260c9218fc713063d0c8e38983228e3b1c3438e47238e1a1c8a3a0c70f0e81159e38885668ad71c442b545638e22158a2b2c7110ac915a638885688b7716a42dd45bd8b5216f213cc65b04f111ee027847aa6db01249b65275809649d2976c68325d94b9e38b92e6a52301349485279848649e293dc04d24f5183638a860ca58316b496042f7809e0bda947c685251d4a7e38a929ea54319d495052718e3249c2935c24324d5495e01c9256a4bb00e492e4223809a088a112c04d0449089e02682268457013411543fd809e0ff2200c04f08010fee02783fa87f3013c1fc43ff809e0ffa3a7c7170e9d1d3638b874c8ea31c5c3a8474b8e2e1d2a3a9c7170ea508a60268228841300ec10443418e320d02397c7150e5d028601b80a083df16cc0f743b98b620ee2093c039024d049601c8124824700e409140c38092030a063c049018d17a62d785e8827b012c09e413f809604fa0a0c04b0281031602480c4817f012405f40c18092030204fc037013d028e01b80a28277012c09d4129807204a22e5c5ad0b9517362d685cc8bcf16bc2f345e58b5e1792103c03b040d083e01d820e841700ec105420d807608321ebc03d07ad0f5601e83d487b700f41ed43d9807a0f621eec03d07b90ce638c833886771c6419d433d8e320cf219fc719067d173e2d685ce8e671c5439947318e2a1cc2396c7150e591cae38a872aa6df01249b753698e1a4da295fc04d257d3c7e13a82711e3d1d8e3b18016a6ff0a6c57d5147817e020c5edc0850c892d668a38691227d2b465ac829f05422b425accbdb05362d62812c3fd0b620ed43644ef99df23ec40c39024a6fb1b240859376a6f718fc13482670d924de626c84db00594dde31f863d01164a8a9bad0d9074a45629b9c029004211128cad1950ba644c29b8c66f0bad4dbe071847d26d911ee23d83b307f54db604280c0a6d701240268292a6d31c443898d24a6cf013c2935365a30a0e94882513b834616927cccf99050244ea9b1cff303024212998c02508864cc29b0cf392002063486e535f888602e4045535d82d2075a9adc181031a3c129acc43b091d4d5e80c818d1e954d5600e801f02f14d4e8039095030e3cfa392c70d0e494bee909885291334bec44c48a58e1a22929a8c6d50ca21c7e386871ea69f446c7ff82c722b14d362199216a42b48541d347218e1a1c82915c25924554d2e7ef8f17030e41d293ec4cd0af61592452c71f24fa2292407c87b101d4d262bd87389e031f74785818720d9)) (q (ReplayFast.packedGroup 6 0xa8c14f93a128421df487e9103038a070c5d58245049a09245ac81f9224347f4348921083f301142c491ff224207644b180330be617b40fc55678f82085287ec77d2842559c87c910524a2161487e956f8856184aab3c77d053e4e849c281c3175655bcab391fcaadf16242c391f52adb05ac188556b8f3621baab3c49d12b52eae1d291770b124d923bec2a1054a0a7c9d093850b0612ec22395692ace2eac26180e301ce3dcc78b807301321df499680a697574414214841b084e441c87e85272a0a43343818bc30ade2eaaab4c06d00ca130aab3c1c305420a7c9d0893c815301dc0545565820249d2ab1c0e526b95586205877488a7114c22d8644aabf116c25f555d847200cc021814925e1556e12694aaaab313b427986c8aaaf11640738025013d5556083807b065e05fa10bc7c1042d1e563ca878caaa7041c364555181de045aaa7c1e704150b7616e81228f33090c11147858b8a185202ac4f502490146029805100aa07dc3de87990f0a04540078094aa8f014c0288011002a551aaa6c51d027d552e07d8124aa9317843095547812a1e0c08b554580f6027aaa1c3ad28c20fe2aa0c5c30c2954fe04381788433076410c553d80e64cfc04b878ba64e1e2aa9dc11529c204baa9cc3f70c2554de03980aaaa6b130ca99c0630ab954c603c80df01811cee90992450e7554be34e86a52a5b4a5c917d22f063949069bc95010a4a04e4920552ba596537aa94c2490411549e0a3951101ea1e343cf812ea5e700f497955258826162c06d933aaa470e3405e838eaa43210c383541f8af6507aa8fc6db0dba1b3c615551d8de614e42b68510a33746948cd858921a1546e37592cd0a01546630b9296aa2f1bcc65a55158d420c72a89c16305c20c4aa88c077267d543e3cf812c9fc300c401a80331fc120662098ec48fe31fc440c550d82c60bd2a85ceb71d2a174c766550980d601b418854ff80ca53faa83c06500c60c4aa82c15d0621540ea818c5b0dbe375aa81c6d10da630b23f4c5810fd21e92a80d3790a5153fe0318310a9fb01ac1884dd988323762a7dc843115553e61a2835906b6250aa7bc025013948de91b8590a9eb19643914197832e1eac41254f382ca04a2a78c35b21b153be6e98d7318ae389c13c8b5aa9db4a2c39154eba5161c82a74c5330226132427454e781ca028a0a0c15b0281539607080c4a9c70454a70c7930f39537e33e8644a9bb01ec0bc54db810205e2a6cc6e506da0abc39694d78c660cfaa6ac1130599534ea5d8d56a9a3125c6a654cf84764bc2a66c6cd0e41524632994908f071e0c3cb54cb85560d1418f54c986920d7c58754c784c60d02227c431089d531608984eaa9870d6c61454c18dde1cf2a5fc84b0b1d52f6a5e8db90a7637caa5ec5390a663742409c813013152ee32b8722a973040409e54b78d3e18842b154b59a0a125c67954b38c760d02a58c6eb0d9152be049844ea95b19f437f83f70bc952ae2158614a953044c4fa54a783ea1b742dd54a58ca234aaa51c35110e1528633b92d4a93f1b5c390549d8dca1cb2a4dc6f1110152660fa82caa8fb195ca3e54978ca219645a9549589961592a49c683070a1d4aa48c3c10b79523e19786c8a91b1c74945873ca8cf1d3c3a886bb28cd522e25794898876508e33e9422a90f1ba42e454858cee2f4aa41c35702fb05bc0be54818dfe17a2a3fc159027551f632c8b18a8f70abc19d52258cf24892a3cc269067934ee21984311a7551de1b486d90e4151d64218708a8e71f3444b54718eea1e32a37c06d00d2157a2acc4c90ab151b626684cb1b7151ae0af814098ab51ac62a834f1a5951ae1b48357180951a61228228a8cf18ec19c54658dce10641eb546389fe13f437383d6a8c3134c27f545fa4fe159aa2ec1670621516e1e384faa8b30d8c39154578ed62242a2ac0630989514e15782f0a8a30cac0bd544f8dfa1d4aa26c15b0275512e3c98770a893018c2af54478cbe0f62a22c61b0e39510e1b68732a8830d1ca1fc255064150f63428644a877210c3f054398dee14cc39e92370b1d50de195838ea86b0abc3645433a63e129aa18d2b9115e1cf2a0fc6ef283d50be3b3871ca85b194436a871ca857099ca14c2692599509e03e809ca84b132ca09542387ee1222a0cd4190b1d508637d867b0e95507e3669221a442158c30d86210e3a4a2c39c54138dae220c91085631152504aa0ec5390b1d506e3f78814a833212442387672426505e38e86170e71505690985632827188439c541180460ae2a07c5eb07be1792a06d2b90ac9502e2f594098a621c12a03d28b0e3d50160f38206a807198c322540185fe45f29ffc3ad07f14cf69cb8497267a22829fec71f26060c7a9fdc3c109ce112c410c80710414fe69f38888a7ef1b3c266853525494fd633d86fb083a10ac2f253f38cf61bec2f485e527e3091c30a53ef89a613ea057c265015e0a529f6c3d709f54fae1238222a7d30b5c09153e7a55e158a9f2c3c30fea015a9f1c65d0dc21caa9f0c6cf0b714f7e43d870527bb205c44343cf8cbe0f3c2e453db85f20bba9d7c65d275d4a961e092a4a7b3020405f53d78ece22229eac24906214936926802907f54f4e0b5855ea7a3093430753cf8d9e17bc38353cd849a184a982c53311064c129e5c84310714f2614a829704c2089a9e3c5111052) (q (ReplayFast.packedGroup 6 0x61477556878a1a399aa93c0cd2a4d5a161be8a3c9cf31a4473c4dc58be237129a0c1451d1b03bc0964d47908a20ea623c5af188e351c1e08d6f1ad717b46b54c478bf217bc6b483c11b9931162d685af188a31242f88c46935f26bc9a08e8cad074bc43cb8116ad0301e405f556baad61d9274dc3a507463a6a87ec06b2ae537ae2d685af1be643f46f5415982b203e4092567f8bda338273ac16103ad314e1c48752989f314c6274e739ce60e7c73a54fd8b5e16b412694fd0c215436185950d062126be11d82351d0126b64d785ef135959f600e8059013d59eeb258e6e9c2f0b9470b567980f2030a74cc23f04623a6272ac7a1025d394672a850d1ca159d60359674acef1a447604de78b5a16bc6f38df10bf237ba94ec6492539592e2d685af2c95395e0a3814d1cc250cc72b567580da0c4ab39c15b034207326e7c1610251351e2d685af1ba235166e485ed1b9d350e6a38d450bde350ab38c14b0a1659be097966d905a1502b15c5092c55597e07d8126ac97592cb2f89e78be217e44f34c538bda314ab12c8310a8d1dfe0c1877ea8670564b12477f81a601d404a877f038d3b2e23794329c2f16b42d98eca9c2b385470985f91c2d38562f785f11c291f4692287d0acd7008404f4e778b6e39dab34c147025d599e02380431cb9599635b86c30a51598e76487031d3d59862158610acbf16b42d789ed93da17bc4f4565d8166123ab2dc5af0b66089ab2cc5ad0b5e182ab2bc42b0c225956126963eaca73b042c58ec8aca3189c2b4539b8ca60f049cd564f8ada59362668564ac6b10841eb4ea1807258d272dce8d1cb60b1c750564b8b5a16bcb24c9eb13e217b44f75535884e54d23fac16302510f1602b87f50789591e21080e708b21312b22c8a9245a0c7ab21ce45031a3962b20c3a51d4158fe73d963d874a3a7ab1dce7b1c8a06340c18e592c1239b2b1cc22705213b2e124820a9b271cd46c28d929ccb3aec765850d1cc958de0d4849286130934184563581f601ec95156338b5a16bc03580690c1d58c603281d6ac5f1b84399562d8cd21bbc94b47778eee1502b15c4130b0a11bc1f2941b094958a631586330529589e0f582b8aa9b057caa6562581f2048ab11c4d7027d587e0af851d2c3d58861d683d8ac3f10742ad561d8a42148c364561b8f5e1e4c08a5619848a089ab0bc0f902b204fab0ac1e3040d584e3719382aa3b1334a8e5611856a099c19c560f8bd24fac2f2560d8b9e092c2e4560b894212745c9560982ca4972adbc6cf2b6d446679a82732231581e07093d8ac0b012c02481b6a8eb51d44555413899615f4a0955b1ab62221ab01c249041d58062d786ff296152761b6949ca963134ca5855ff8ad64ae445792a0abfb1334afa55fb87361c22afcc4cd24431bdc910487b8b5621ea09ec15b027957de93f8568abeb1c7493f92bcabe71a042965381a4864e02af8c76127094bfe97f8488abdf1c74af6d3d70e0949d61fb94ad2bca14bc2f49275048e009c11150dba1b60e6486255eb87be125424453df8cd616ac2f893deabd3205c44b55e7913e211434955e587ee1bfc29253498dee4d22af1c5f90e0949962d79264abc34c2c4589296a4631b9c91855df90be21843b388ab0e3e0e4c94b55b5ab6a16eaaeed5b50e09576e38293dd0ba9576634084888fa71f4c44455d7a52e188c18e44e38faa210c44082cd09c61c22aeac84310ed4d1617f9344aba71bfc2f255d18e06139aae7c80910b5573695c88a10e45572e12a831cab93095449e55c78eaa4a0aae2c24d06214a7633486ef0bf24a7494b54298d8e564ca14833ea5eb12bc97a53db915a22ac3c488430b761c1c0f893daab871aec17755c187a6197c2e782eb0a0556fe157923d05de058c09255bd8c965162428c85110e95486a9088aaab7717e42dd95b9ab6a1c1aadbc5f90b7156d64288888a6e305a49b855b3a4264a5aad8d2130e7156be36c83510e3d56b61e98502a53b4a7434955ab8dae1c72ad4c4bb098a038c2494135804e008409a9500a9bf0ff41fc90e929bd569e09f95a5820a040c36455a380f2037c04e55a187ca567e3ff8790ab3b009c0cf944cab3703840cd81ccab1b56343b2559989ca565e0778118ab2b18ac31c846288d311a431884608f6b036c3da84a4ab270ad4133833eab230584092558f87b20f5432f9262ab1b1e6c09654818aaa157c03494810c25562e01780d70ec95626319864308c9561e013802302fd56160c68116aaff03c40c0811692bf1ba42e744918ffe1e92245c48b09211f2e33d8752854f1dcc3e582a68f6f0dfc1bd8c7083f307e49064217842e1eda3c3c3c30fea1e1a3f5d57f0c2507e60fc87eb220507e60fc81c305420a7c4af9571123d257e5b8856d12bd560e07384c2ab0301b4abfc0690ab955f60968015042955ee0b381d6aaf3068c24753598d024d62abbc6ab0d7213fa3f5c1f90b061facabac169261255ce03381d68fd707e42c181d12ae20a7c1508ac7159e14e43f59206aae31a0c1c48750a62b18ac31c8464a61305a42ae50fd8bda37c25d5c4c300d6075a5accb590ada15cc5d04b59976615bc5cf47eb958e15b456441f98b064e1437e874f03f21fac98a80e90342130c20d93088fd70a7c9d093850fd647f45b6856f16e51fae14f93a1270a12745b6477d8fd60e9a0fcc2a1054a) (ReplayFast.packedGroup 6 0x54a6157977901f648f4a9482f0aef30abcadf820900d2092409282f0ab871aacae14c6198c20df4654577784c649c2bbac0b309155dce3778ca4aee3194436a85baa8bf10c4a2f942caedf5434177576d805a013cbaf480589722012bb5c6ef073e4d12baed5af2b254d162fc95212c591f461a281f5069a1f449a24dc19a22270c0b78dc0ad77225c311975cab97107c1fc55af8046009c0bc54a3a9f658b2a03d407252d4c0ead7930329450d36155834d2b9537162fc8dc4aa87106caa155e186925782a40c42b290154ae2d7952aa7831b9c9e0521d8e1e4872a32c4d328c95a6611c9698ad170534b455685880a5aea183c149060d001e0238006ab1b5a1452a5539883e54e2a92c1552a4950e62ba9438a6f71c649bd5025809e4092405c64d1015224e21888928fe7104c3f9532b81ea4caa09ac0f52b1901860308134a8ff03e4a3f55c18dd25702ab7c24d2add1fae21587eaaa83106caa0552f8c3e54ba982c56d26094a9636d92a4aebf19ecbaf574782965d1ab9fc14f2e7d4c960259324ad5b0344b56409981aa0262b57c0d12d5d5ae620c96b885d3058c1744e5782aa395a3bfc1470efd56160a69584aa7b032ca9e559982965662aafc0e72abd4f3e37893ce8a87057c2a1571586da5c52b64c1692d91006e08f801a80ab059402a478584961e12bb4c6fd292556de32495b690f719c443d5537819654daa3ec64b28f9525e325949690f31bd443c486f828a21ba436c6f510d9215601c8854ae8b037cba2576782c2552abb2c0411f55588620c9620acf3037cb3c47cb8df61f2abb1c6610c194ffe20c93fe88f7106c23d527983c649e217bc41905ed49ae01d926aaec31a1405e8298aebf1becb07521d8b564874962572985665ca29a2c6d326895d76922831caeb705bc2b357598afa159ababc61b0acd57861be816f2bc20c82baac6170c3a54b2ba9c42b0abd150e28f813e8a7f0f54b8083d880a714fc0298542aea3104c06e8764ae9f039c051574d8dce1732ba5c4270ab55d26330873289e313c427c86c8ae8f143407a812eae8b01e4a988685017d5d0e021814b0ee9521e1039487041102ae00980aa815b11cc05657418c62123a3f9c58508e61292006c0350fe61dd400683c2aa8f18ec321849280a3551c028573f858e046ab9ec0e903ad5cee9f9860aae730a24322573783da09aab9ac0e926b95cce0b2855eae63038c061572f8112021c322493d850224f2b96c0e909895cae0448444addf039cb775729856200b23ccc1e30f315c9e07184bca8cb55dc27f84fd28ca14aab92c6570862112a992c15b264950d638c9434ae471a0c1c4874cae430ac415992caae3f10bc225571d88360feab8dca9314fe15e454e571982c20732b73d51101ea5b9aa99d32d0f364cfc007812c852f019ca99428f852e18ec14757178b56199c433562f8cba58bab8ad2710dca5c4e3198732a88f511c232446188c2119432f9620ae2316c42d683d8ae1f03849d3570d81ca5b1a9efc6f90a6a4f7ab85c09d08d15c2690992a0822f03bc08b5551828a5542b83d2f110621512874c48b1bb25b7c874867d091d1f6e1ea96df075e1222183c3070fb604b2aa9c1092aa55c0e0399702ae0b182c918c65f246158c60349630ae07032c04b57018cbe172ab7fc46f2dad5bf6034806503995bee01a840d25e15be620e806ead5b01dcb56558d805e036c0a3958cadef1ebc0e356f181ce5bc2b7ac41b09020fe2b79c3eb0ffe015ab78c0212ddf116404f5471a8e25442ac6c0432b195bb697896eb8f66071ab74c18700ea035c6f296dc861305ac184551b82d2157a00dc021003e006c013951aadcf48e409656e580420272b0dd61b038d5b8e0b5842b0ab55b86072809cadbf0eb420c83d4adbb035c2248096adb701d404b56d98dfa5a8ab6bc40707c94cae0a3932b025d3a36126806e83ab03840ea47db8fb61e8a08bc145022e3a32b6ac63109255b4e0cc94b8ada301cc065933ead9f10741fc49a9820204fa4d3c0792d9d1ed62068449031a26a43da8579134d5b3e06f809ead9b092c92948ef81f204fa475c8ef11d601bab65c6810ea15b2621385970ab95b1e03d809caac3011cab056c58036007c03756c383ce0ae200cc019003a01ba173d27302490b5617382d50d915b06203846f09495afe03180670aba134c2af56bd875e0f5ab5dc04707564f92b5cc3ad1bb20fe433e85e6ad6f0b849e2557f829a55fab5ac10902fd5ace1709256ad6301f403f8644ad5f11cc99f561584865852b56c471267d5a0e018968280ab03ec02a56ab8dc61cbab54c4d30a5d204e01b80e500dd129e20680d1089201cc40984a688fb11f42418644ad4f109c2ca84c4ad4b10141d583e50ff30f0c3e787f8ad471a043a95681891610ec24493150d0a5a02438c34506f621c2b50c38904455a7e366871eac6f1a04b1b8750ad3b12142438644813309cc04c531380c64c4aaa4c06900d655223c2c4250f095a660ec87c70f7a5a62b4dc1d9008a1dc43b987b90f8e5a660fb829b04295a5e015820aa99f00cc0a58043082e533ab4ac3ff0802019cb49c025018549260339248ad2308bc0ec81faad1f093412485ca822f538408b568d80c6019c2ad40078ff64bc400383e4ad17071c93b811685d30ba41895689806a103c9784ee580ee029a3eec7dd1dca)))) (q (q (ReplayFast.packedGroup 6 0x4712c2cc341067a0abc1bb58578cbe118ac2ac4152dd9614e20a8774b007061c788571f87825c7abfdc685091d5f3625797ccafef098c1c1833c86330abc3e441e1aff61c6c0f08758855b053c27441e1aff60ab40f097f719c20dec1a586d70e1a1c8444e889725ae32fc26583790f96293c5bd8cd90d0616ac378888106325f4cbf68c7f3006324ac26c57926995fde65f86d706961c8444b98511321230633c885683c35fec156834b03c223041bd86d70c961c7c44b889d06f21f2c96b86d70e1a29445be8cdb0d061d4c37e8cb309925fdc18c8cc12fda5f4c64a98031901535623785d491831b5c1a5864b0e3e225c4c9985119810786bfd82ad118207825f9c16f2fd9230636b864b06961c7c44e88432ace0dec1bc86d70696192c38f889d10861f5440f83150e361f2c5bc898f0d0653543a98bf30d561aec37e8caf099214d4bdc84e905f204341ba82f0917f1c1427095b683c35fec15686d70696192c38f889d1086225cc2987cb03c20a7cc288b730d061d4c37e984c83c31b5c1a5864b0e3e227c4228863113a230445f829f131e262426581e0b0a71b5c1a5864b0e3e225cc2983891246614452358538dae0d2c325871f112e613c14f8b7330a3491496b84cb02de608ac27c29f12ad559e1cc983c8f8b013402785e8860b0854181c7c50f410786421864b0e1a16ac33385f10de260f4c1f88810e0a1a4c181830503c2559cba8584d997a32ac2f888a6855b0ab467082ad18d60ab4bfd871b309e0ddcc26830b3092454ac27d84f112e4b5c1578a4f30a21f240b6928f19265fb465f5851a6fe2deac27d84d293d284e509829b145561361b08363129d612e5b3829b15c1612617f8bf4855b0ab4c2258478dd250d2c22c2a115f90ab61569832b07f199c2f886f10bad60ce1508af2ac570d8c4a0542fa85e2222997d32f038d0ab6c179833088e5fec36b864b0e3a225c44e8843113e218c265829f2c560ab4c1f584387320e9486e583f82da4b8c5bc867b0df660fab15c6d70c961c7444b92d7099615a42b28621086e58ac1508abf15f21beca49561b81e20534b0d5277a4ee071ac20c031006a13aac1fc52d14390ab638685ab0cce17c437885d7307a0a7c3e681e105fe0c0c07b82150f8a0ab2b15c64b0e3a2274421889f108a218c2f886f10baa1a4c38282a52c5560f62f886f10e0d60cebfd9833305e05b49719838b0770a8455f5839854260de14f8abeb06b0a844a058338dae192c38e889725ae5f4cc18c2a115d560be1508ae890572ba414e8b688ef71be42d584330af20f8c415877aafef16acbfb4859805200ac42c468987821b6c2d484310c9a1e244038857246a1a24225582d82de60161bd825906415feebfd980519c9535617f94d4a8830d240499441073a0652ae7d5cf089d60ae1a4837b04b205bcc0d9311064160a63388866b04f00ac1e4977e914f1b444535825a55e48b4c11c5693043189c19057b98da25ee2a6ac2ab29a9607e1e095b6b03b01ec0bf581b82de5f4ac0cc0210249605e0ce81ccb02b0e7c1d290d6b0271a1424448a78de6229ac08c6a10599603e06d932ab01b554c0bf580b80d656ee03486148faf193c0fa85f92b7616ec35087d6b01312643495807ab6e21464288692b00b5fecbcb5803817a5f62c00c16f15395ffe0c384eaaff71d54bfd57fd87121f2abfdcce32ff30a8457f57f78df22202bfac67b0df6179abf9c53509d15fc634097d889c71b4427157ef88460f52bf6c4cb086615a2becc43b2fb114162198504afd71f2c305495386920d1c4a944b7896e0f62bf4c4af2fcf10ec2324a1794ba0d1c50b57e587460e5486e57e38d4a215abf0d50724a95f7ead181b2afbb3fe4799818d21a52ace0c990d2875f0ebc2224a2f95660a7c51757db886615aabc2d78519cd5f66257848ea4671ba491957d78d761d4a712ce371c4a17bc71757d58bf238ca22ac45508ba1912a63c385298d5f4e26597cea1034204794818321895f4684190c703063caaaddc6492b755f3e2188568af9b10ec97057cb8c5618e422f577baef60cfabe4c42307b15f1e33092f4ae275c4c19f57c1af820d7c1ad8ae6a467197c2e492330b955f1610181eea553009495457c387065ddabe0c97d06b22552bdfc05710021292bdec5cb0b9a10641d6865f07a95eee033806b03995ee637985350e112f765ee8ab4af6f420c86381811fdd2f761508a1895a72f745698b5aaf6b3fbc84181871e552ef66fa829f17795e76bce8ce8af67013c1fa802caf6301b42ad57af81ce5b1abd6d26b05214bfe148828f0d0a4e9a8b5c5f125fd2f76150829b17b941268bd90490a1e45aabd5c5f11c455ea603682268113022403d8464af4f45e47f784e522c95e962658568af47012c02481b4af435b7c2e4979f883e5e32bcec2ff17f55e6e35d960eaf333394bcbc2a1160152a6a548c56af2b383c6d985791bf12b4e14f8ad2af270ad4ad78340af23013498e578f8c26172abc6d60d0c261722bc5d77f00da109410385caaf1311a4232803d25595e1e38884cb10fd5e1617f8bf8af074b04bc0c5cb2446173a9efc6d127bd20ae4158514a467080c919577f8b9e5834103577d8dde1bdc6dd52e18d0a4b823e4c26307060d02314c4310c52215c985883b0f914f9e9a484cd0af64f9c454577bab5e54a2bbcc07b0141) (ReplayFast.packedGroup 6 0x1cbac8ec5310b411efe40d87beb23756dcaf183bb0a6213eaaf1c6cf2bc5646642187e09a7312742508d38a5a315dc96858fd8846140aa97d8fd0afa54bac8bc12100dd64561dd8502b22715242ce59118a721632c87c3df10d91d0698588b10fca4ae4266857b0e8218842b5590d8a52642e37f82f6b213134c2a485270a521aac37f82f70a01641e2a485a0a897512c08c42178be221ea0fdc1d9042e07eac82c4d30a925792a57c4310cb652bac81c16f2f9d640629d977ab1ff0fdc29758fd8cea15f43a058fb9ffe3f7c0c281911f92551477b58f9b1ea05ac2d058f78dfe19fc2f3496986a625a2c7ac5a12e96168ac79c6932ea21c12c2dc7050d2614c4c2d43c98cbe4ab41e4802cb1e3056429458ef8dfe14a21e4c3c908bd0c5e3b39445062e1c8245fc8430da216a445f58edaeaa501a30cc4cb0c3122fe45f8880aba719fcae955b382de2a5243fd28b2859187e392831c8c3321fc30c861f2b661c72c03c5f9300d63aebd985e8b1d304dc2af57f38da25fcac72c62b31c9639e325871cb1cb4c542338421098554fe31f863b0e324a9437e95532a7d56fe15782f501f656faa39c5a928e650b2c71c3f1077163862af852ab1936324b1656d78fee5b5ac6fc06501624f223f3c1372ea50c963f38324b1bb0a3c12393c8b1b7057409f442f84b210bac6cd24b05215946b288324917f1b442fc88beabbb17e4aee95b6b1af0db4938863329394ef636893bcb1ab091c114487f8e1a21fc44088a9113a5462c69c5f10ba9634637792e8b19f19dc435c86b09824d22c66c6692691632eb97817eafc70d4c12a864f2fc554b61c0867704b254b215ec5f90c921bbc36888ad115663243c488430b760af4383528189d24a042b158c98bf216a4377870f0da222b44558789108622fc44058c7817a1a14c62d2e10c860a52c61c0a5053119e69228852885f19e42178866918310cc46058c1817a06d2a8cd5190e39575e90992452bad502ea56940b2bc962fe2bd8a88a88b4abc3b394452f4962f6912889eb177503c41c58b9914251da9c6d38d26994e2e9c587209c2717e4709578f86ae1c82a07c6f30a6a132441488430a22503c453578b840e5e2cbc758b7a92e1c72c5ac6fd0d9162cebbc8f4eb16348e499f58af85b21b22c56c7610e9d62ae1358644ac1f0fdc37f867d2c1d62a61bf9896b14f0db437298a6afaf5f5c1a058a78ebe1cba955d2ab11356296b1692fb303d4fde2bd93f6b14702f41474b51b0222d4414d8bc8b143407490284e523b5627e260989d8afa4d32c4dc75f29391aa638786a8b13315eca1258978cee4a5ab73c0cf2dcd6256334864b280d56cead98896b1270d8c3905891873a3f62a97c4c12579138e1be86ef0e1e0bfc15583452a5e138c3f0c7e131211aa6a9786a911024c2cc48c8ab2bad54be312952e90f317bc9e793dd10f1623e0da81b10102030aa75c67706fe0d8ca759296b11b2a8c54a857d14f1622e32c8361280d62261ba91aab10f108c2af58858a52149c26c83fab107440c1d29182b05316ac2199828a5cb1c5c34192e4b10313948b3587fa3061fd480e587da20640740c68f4eb0f70e1c3a747d9899214d43ec587186621912952c6fd0a59224621d8462904b10841ee47d98da20bfc089835b09d2209441187d911224a92c37c2a115a961ae0b7939ca4c71a049315869853e2d7ac24d87115e160ae1c496a2b0370db4c355811853e2dd2c06d72f30193bfe0c98efea48753fcabd484d83c2606cbbd884d248614ec26f8c3d13ba0bfc08981c330f5490e5f281c30a76137c92152a5b0221c22921c30b17da0bfcc344be58542252a426c53b09be21349218be5109a1d8495289b097cb213429d84df17ca490e0e1830b309261a25f2c97705fe0c2cc15917f0b1261a2426c53b09be21345f2853b094261bc14f856d2486261c491987712ad213629d84df109a2f964c081c317c961eec3487f527a6405a5f2c30b30d20bfc5f25869a2f2431c4b7d35d02d2019c2af484da702132c29d86d1094210c4326986f0ada25bc0e18593109a212c4248807103e4abc22684e9030e5f4a4b7c4df12de60ae185982a92df25b4490897130d225bac15c2ff22f245c42aa84bb12fe61a4491577baef63322c0dc1e109be1d845aa981b0ec233246358cbf18fe4a96952899130562deac0dc1e130354e769ce9494b0371d84bbd981b05422bcc29d8aeb24862502c0dc4df16aa60ba921c1c30942606c921859296ab0db4b178b54aef70a8457a4b558dca0db4b8a82af0e660e1c319977a96a72d4c2f78b54b0e327fcc3b8abea70312742b7938130c961b617f986cab775d4c21595ba8bcb19ec2f252a58a7661c426f92a50dc219745278c93071261dc05e8cb10f9615b4bd0986f30f3125424552a58a76334452792a530ee15b465858778dfa314ac3ac6e130e719742e75871892e15bcc37c835113561b61ac87d6b0d70e14bbb5869870e5b62c33c6fd0a492fbe17f8beeb0cb15bc9a64c538d06314a952c4cb25494f4eb3a93d2afe71324bf9561b8302586ac31c5ab0ce210cc42b55d1a46a0f04ae8549b8b56526ac30d6b101415ffe44b92d72fa6132c44e881f113e201cbff844e896f119425b8466b0bb4914c2e5707882e5c1ac2fc4af0b3d5f8ebf18322b0bb1894352831cb0b712542cf51c58d22)) (q (ReplayFast.packedGroup 6 0x50b454d858305761b2c6f98cd5151e5f345dc829d167d36b637b989899ab37cc1378d4e99a71bac6524cad8702648494b92d50d421584b284a9b84a6074c53e8a838dca339a53ec6512566325230cc66925a9094e65682530c3229f43758a830dca1aac3dfc74d2455094e30c8a9b0c321bac54187bf195a094c5168cbb8d061b94355874d0e95094e0e9865118f6094c50a47bf8c321b9455b468982da15aa137c89d103e227c40387890996194438683c10d12524491a844f09d6139c0ed85fd0bf609bc0a881f70f7e1512656c61915712f2e91a93390e3d186667486eb0c322f2c0f08ca498f71c342d488c1113e50b25e5c6ab2e462ed66708ba5853e2df25bbd4d50d2518660e986e50dd61b2c35587610c3248ac5bb8dad1ba238dc70c856f09961944afa4b778d565c8c0fc829f179518663b08e0703f237f20e9c6e903a6334a171d27f3125074e37586e9193e18640e9977b0dde65920e9cb77112e484c44e884305c618643778cd503a61ba463d9425282615ec5d28c8f31522ed2647c6cb0d62502a63dcb77112e484c17186190dde1ba463d4ba5b1522e9263dd8a9177d2dde3748cd50d9662da171c6190dde33543748b7705c6323a5bbccd50c32074c3748b77195a32ec44e94a718f65f345254cbb8d5619fca07857b19752dde30c86ef19aa074c37486cb0d62522caf294ad18f614c42f595ed294d18660e9861916ee5dec6aac1e12841347e20f824b0c29340e44e871c8fcf52b4af287e71b7d319e372876096ef18640e986e50b062d163b09420952f19f493a46198dd2335a21bd7d324fe529a109c6730de216ac265870d0c9617c4cc195ef0e3a50bc02282130a7a227c44e827d10c621144608857103e210c2ea8693086e6104b6b98f2862f1bc430c92c5062e22a2507c63b0ea51d360f0876083a7074c374829f19a1074e3748b77141e074c3748cd703a6388cbbd86ab0d0607843a64a0f8dd2074c66b83890dd2292a0e9d98503a60de466a86e90d962d144c68a0f18d25e3c1ab88972426614454b4b4586f233543748383131a1b2c5528a0fb2fa4b120e9d98519aa388cbbd86e90d961acc0e98a0f168a347c9e183430e42225c9098a96968b33543748a0f152e22a43b3978f13b52a5e9628e00941f1bbc66a86e90d961864507831711524b146674a0f99aa1ba43658a97154a4b2432c8a0e952f1bbc66a94250afa1ba436586b3152e4b1496488a90cae51140b687c919e25f346814a978dd2333a0e9c6e9199e1bbc66a86e903a60b8ea098cba83a7074c3748c8e83a7388cbbd998518ce1ba40e997cd152d074ecc28e232ef61ba463381d306fa347a0e9ccd50dd21b2c359826327860d041a182e32ef205b439088a10f522d146aa89db03a6024c1cd8f2a98cf19bc3778cd50dd21b2c3598c6704c64f0c1a0834302da1c84a22889710be4b5cbe997a5085a45ac63d4c678dd20df4633516b8d0a5f34257916b154d66163748b769c47661471186f10dd2335ccb2ccd532ca1ba465d4e2399aa1ba471186ef32ca3802cc2c6e90dca1aac5bb8583315a0e2452555ef8de2192c2f895eeb307192cc1f95e90e395c2633a857d0e71335637286e919a95486b8488869b9b1bbca9098d09b8b371c6e885ef1b9935166e28d44b30335f46bf85f91af565fe39a81e09c5317c42f68e28857b0af4c6854198dae14ec3779418b2fb4a2cc49597b891265e620e83fcb2ef1e0caa859758dce0f4c234960d10093a362148e8cb2e710c49f3597185fe1b4c38358798cd24f9a449c65b0126224a2c6c58d07be61e2cb7c539243165b62ba86f725d165ae26685792be94cc62bc9330b2d31d9ca165967886619d49f342b98dde1ce20f6c64503da0ae2cb2c5712849658e213848ab18b02f434280e9318965861b194ecb2bf136c0bf557d8eaa4e0aa17c6d10c9650bc45347c3914e53ec9a4479f8f3e1f0cabe595d80e6029acadc16124b9458e1ce9162b2b348d41e095ceb2af0284bbc8269067d65560108063024550f6131943cb2a713342bc92bcb2a31a4c42287e2b29f59bc0018776b29b13f426a83d6b29703bcb4159498862215aa92d525074d07ee11781fab0531c44c14578f8dae5e3a559c18d1565609e32f9826af27099cbc949538696254a3f9c0d10fe502b606880acabf315c4afc406180b60182c23c5ad308d524636d9490b28f1bf43a754a78dae4e5a91ac6db2469195632a94a6b28b494c037804909151ed62c487b4a7b71b3c9ed569b80665a6aca1c0650c2965062f78e26a6af4d5c87f55c98c564b9a25ec4270979220612c95c88bcb1bec2f24625907220fc440930b0c4a0c8ac9fc4230ab564f629d9204b27707a411559398dca4e0a6f0c4cb09923782c9bc063097951260339448a48f02f492355d58bf2578caea99358cd6127434959338e2e1bf4364852f24de057cc98d5a5027564be96b9864aa7703bca9d58ff84b20c724fcc349069627e26dfc6ff31fd36d66df85391b6964b61a282ca92f70d241a2897ab2570eb41eb59298cd21a4a58ec64d163935c624e8d70aa332224443876724265462a04c6e7272a0f4c2f5940909f559be0a5966ea56f127c23b43d18dce140c27f83d1256d645e37584fb09fe0f34c8b5927831e3ee2c92c4ff0a0615441eb59238c72119ac90c7130cee096442b591f8dca) (q (ReplayFast.packedGroup 6 0x1bbc365834b06fa4b1c9a89407197a227433a8843191e322a18bc9d5102e074c21b8737113615f4a168897062e0d2c1be985113050c5e12986ef0e6e074ca16889d1086256c365889b0ae25dec2be8c8f2f9a0df4265942d113a207cc2088a30eda225c909889f100e1e24328962d062e240463e834b07822f2cb9295d109ce1804a92495b83a616a432882530e6e132ca16889f112e4b5c9099245171e227442186ef0d962e6c0e985a90ca21cdc265942d113e225c96b9213248a2e3c44d857d06960df4c28895a9737323c5bc834b06fa4b1a5c7c67719592756129881703a61b2c4ea8bb91961275640b8437113615ec1be834b13a92d06a5195e293ab094c40b81d30ca21bbc36594070cd232fa40bc89b0dca21d42bd88171969214e2f795da902f094c39b889b10ea15c4bbd857d099610dc37781d30dca1b2c64b881719065f345bf948b0cee09641c08ce319ba4a5c324976b243a22a42b09824902f226c2be86e5192e1cdc26581d319aa205c66e443790a610dc43ac6e51985214e21b887511361b942b8857d0af65dec42989d516822e3c6ba8b9a971f226c2b8977b0afa1b945c797cd192d2e3e9478d3e968310dc44d857d0dca325c5a0873713aa10dc26581d30dca335466e4b41886e226c2bd86e51969275643a843704a61cdc44d85712ef615ec0e986e50bde2e3c5dd931b2f9a35445a089d50ca6024ccac4b8f913615f439b84cb0dca325c40b889b0ae25dec3728c832f9a2dfa40bc1d304a617bc39b86cb0d621aac40b485384a61cdc44d85712ef615ec2be84cb03a61b9436586b10d562e3c6838d1b2f9a33dc66a8c690bde205e9de939b10a614c440b990f0a49335636586b1295a57942f5853127352e865d9857f174110de12988750e6e226c0e986cb0d662ee466a85710afa5dec6b78df30f9205b421b8c7f2f9a324a6fbcc892f9a31da6f9c25303a61b2c5dc8b7a9adf094c0e986cb177231aa66ac6cb03a6094c65f8bb98bf250b4377889d112e210c9098707073258b24aed81f111f4ce4a53487584a61bbc0e988751be521fe447985a90f317e4c04473784a61bbc0e986eb19aa1cdc43c836310ea257243cc73703a6335412986ef0dd64d4444b921331522dba43ac87f31511cde39b8bb890db4fc42f4473799aa094c44d81d30dd61b2c6b78df70e6e0de432886ef10da125465185f90d2621dc43a88430ece1c1c1c9935090db1a1405e86510dde4b8424583df0c3e08446fe8ca10bde21b4aef88789bfb0fdc64d857b193937de6b781d319aa1944129889b0dde1bac3658df706964d44963889d10863274650857b191e326a6fbcd6f03a63354328825311361bbc37586cb1bee34342bd8d0b2a324b246478c689bef4a3c6b7c89b0dd635ba6e8c349300935be64e857d190d226e1298dd103a6226c43f98d09137226c3758ca297b3180411c97709137094c6e881d30ca21bbc3658df70e7a226cbbd95ab113a210c5ec489b84a61bbc6e88df70e7219dc33a9425113635bc64597cd16e537de0e9887f1ba33354129889b1ade074c37286b11be62dfc6fb8cdd1ba2334c6714dd18dde640429a97cd196a330c64b970911524abc6e84df799aa094c37781d30dca1b2c35886ab0bde4be445688ab10c6210c4368705114e0f7c2988525196937ce3728dd5853e338a6e8c5312bca325c9a68cc299ab1b943758ca698c34b5ca0a44c189825c2244dcc610dca1bac653825318c21bbc0e986e51906330c44d93f7255620e465a866f0cea210c66e8c8f192d31861298d6f0dde074c37586b318c233546e88c7528be4a6c0b698a90f922dba6e8ccd50dd6327266ac2530dde509463c82530dde50940e98651294e227c44b880724261ce43108af325ee2622630c1d304a6335432886ef0dd61b2c630942518c93356377834b19a93186377873518c252326b7cd6f156135d65d68bbb29162f5a6b7c25317721bbca128a4699ab4d4444b921306fa1cf2669c6ef31a253ecaf14bd98dde14ecafd941897731bac5214ab7913a50b2558c6e514a52ab60b78571109d220e1bf94a08d431944ad54623a5aa1cf431195148c3f190c24282988ab3096446041c58a6615b412c84cb0ca20dec1a5942d11064c1430f889d104e07140e186a1103e156454184e89537132c1e084ea95074d0407794e294fb1ac4355852e942b0f04ae7949084a7094c66049f18bda2ab2137c60b2421094e670825304de27c42b88cca93e32a0c0e98a15285a27c444f4a1584a62a0c0e986eb285a225c909977325d127c61298a8303a621144f88a7d092a2a0c12981d3285a225c96b9217085a509437a8dad19b6508c65949f184a62a0c33494250dea074c32886cb271a36b434985eb192a32cca568cda84df094c37286eb153609bc6ea8e370cd227c46fb86f70af64aac6ba8ab10dca5f3455b49f183a61b941378e3704a61bac6ea87350eb22a6c4f88a151aea2adcbe68ab1853e2f7a50ac4cb03a61ba437586cb0d621aac1e0939b0a625794292860b2c42477a4f8c5eb0bda52b4719426f84a6160c0e982bb0d961944669942d1b5a28544f8826f190127c66b783c12ffe27c250acbb91536522c12981d3285a225c9098a15156238b4be686f531522f6250accd506fe2df4be682a1142933560e9948b0ca21b2c9648cda9773094c6698dad03a6) (ReplayFast.packedGroup 6 0xd023b1c00b05ea0bc4124945c8d431a0435046eb8796140a374c75f2c251b961398e3a8d431d843a845d78ce24a222dcc4cd0af6488229ec4332eb1144e1c3875e89d31d7c39844e180f600b2256d4310acd10d6353869f0d320d2c1be975531da5aec38f442fb20238742998df8877b06c404081b4863727e44d083631a650c5e258965c855b361499a426d8406094e93585e91a3e179a0e9c2a113f503ce1ab985080171b2c0e983170016094c18d826d085e1bcc2648535086a1c442568651285a51cc44f889d112e1e2440f882910864b5c15684e709d21c2438295e3309a0ef4079814f0bde13842b6977b1aaa2aaa270c51125de0f9c248812c895b10bc558443583a6094c136831b10ea1b2c328842f1a0614d437988432bc62a62217c26d00160c5c37286ab0f7e10d418d826d04a6074c15d84ad085e5dea256c6a1113a207cbf988432f72053c450876b1052132437985350946144c2c781c31505128e2b68573191510be0e9825304da0c6c21a800b062e0784a108b41085d10d635586e504a60c5c005826d086a5dec3df831b03a61ba40f08ce30bf2084c6618579192d10e62b685731b3510d62c1825306361bcc13685350016074c37286cb0d561d849159723094636bc21a8e09087215bc33d98ba89471924aea829f175910e66d798651c1110d671781dd1b5d10be3798535114e578c2f78cd8877f0e1cc56431b86361b946ea8435085e002c18d826d062e074c37286510e9a0a7c9c28c6b19260efc65f443580160c6c13683170dca1aac3a6829f30f6293a217ccb1053e0c6e217831b1962002c9d08b7a885f09b418b81e118cd0c6e18d826d00160c5c372874d196a4e845bf431b801609b418d86e5062e1d3465593a116e50c6e13683170dca1d340e9826d285a225c96b889d09961c34129864900161b2c355922b085e314cc3d942116da2de45b497ed30520c6ca4d442f84da002c18b8cbb14390efe12c8c7a855b0efc2ff85b884df1d840fc426d80161bac35581db18a6290a0edc1db1945084ea10826e81ef16a407b8873038907de353856a83bb1bcc1f1867110a5076e14f8b6e8017002c3758317195107163358878822b107c1fd40f78e2610ba005c0f7062e1b940058aba802b09b42dd400b83a650b44c1825300161a7c2eb81c503a619444ea86cb113e1e242dc83bf2ee200cc44e8843114e207c07b83170dd21b9435580150cca19ac15681f70eae5decc80870b022a2f640ee8aaf03b60fdca5685e9048e1854256842b23ea479c25196f283ef076c18b877903bb19ac18b8c9883b70c5c65b401584a6227c42289d503a6194400a869301ba1e24bb8823700161a7c36585b9077e00cc44e8843112e207c38680f7062e16a415d82ad11da1dcc3de81db10ce10cc0ee41db846e09b40ed81f6802b094c005869f13aa227442188a10f521dac40f889f108a1e2444b831703a60aec36582ad120e194434980dd2ee208dc2dc83bf0066084c3ba8815094a14ec00a870a855b14f4156870a83bb0c5c6624115862e241a00ac6510d260374bb882370b720ef41df803304261c342d496fb0eea1dcc3b887970f0220543de839f094a0a841d281f724b2163c274801503b6026408a8867032a158421c400b8bae07140e9865113aa1b2c44f87890b720ef41df97710066094c44e8843114e211444b82130e1a03dc18b85a905761c143839261320214f42708bd928e6077444787e70d2603740058435094a1d8c40a89170ee9002ebb881dd17b200cc00587730f7a0a840fb4763894a22fc40a948b12361dd221ac7050a7a1c34476869301ba00ccc7987730ec61ef421a81f704da219a45fc4a512164c7a447c0f7062e2ad23f3c9d50d96175c129889d10861c14c8081c5114e0c5c4c1866b193232dc3bcd48b19bd175e07b83170bae199c55a45d78d96074c129889d1086275444f87890ca21bc42dc87050a7a0efc42280f7062e175c3498ab48baf094c37889d5113e218c2eb889d1086074c3c493cf17b25dc415d8778838b074c32889d50d96227c3c485b9077e5dc444e8843108a218c109831704a60aec6b981c51ada1bc433392a70e0a1a4c117853d0ef30374b4d4213911e48d207bc31719ca2e6c0e98b4103a62e6c55b81d3173650b436581d313aa2e6c32888330b76094cadb8035171e1f9c4ae870d062e16a444f889725ae2ee445f870703ba2f643f38b8f03a6094c5cd895d0ca21c344ea83170b520aec3658907190a331407b8c9929165f3466f8213170103de382853d108a19ac21997ed31e6215c07b831b0ef12ee644f870d0de2337c642948b19323314335843310ae09b458047e7971e074c5cd865113aa0c5c12986eb0d961ac4bbd99012b56227caf78845326a337c3f38c98971f0c5c5c78cb697371b9418b8cea971f0c5c3728ceb03a6094c4ea88a7168365a44444a3f8c86117a4eac25303a617e44c1c31719c9256e35886ab0a9e04dc294490183365c3a0e2c317190a1bac63a8a3f0d56314ca1081d318f2256ca16889725ae240418b86eb05761b2c35881e12ef661946398c5d16d61f9c0e28c7692b71b946414901862e32143e58387147d226e0f0874a902f19f41fb8dbf034a124a39bc6ef168110de94292e0862f094c18b81d30dca1b2c5298bb9149d0c5e18b89d504a6205c0e98651086e))))) (q (q (q (ReplayFast.packedGroup 6 0x18b431e85ad0b620f5ca0a84648fe700f436185ad0b6201ac034805b00c605a4b8887f307ad073e31e8635014a124c31f863d011600f435b86c30d8a1af42d6862d0b5e16cc2d886af009e10646ec937707ae119425784b11b12073c09c924125124df26c4c16900c1014e0528eb30c6a18f42d78eaf00a6123c17b40538112014a3f9d9170d861abc1e684ff02c25b1409140538c7a3acc7578635014a123473286b70d863b3c95392890a4a39b43f984471d723b0475985ad0b620f5c21283db09be5ab43c6882f1d9216b42d785090b0a361c6c480530bde3b423f9d3331d6a3adc761921f0fe54cce76096ad0f2220043f98ec8a54f3acc7678eaf01ca16b42d892a708460f5c2238e6d1d723b0406896ad0f222004b60858326b94a9e35786c30b5a16c427f83db088e3b247368eb91d821fcc90f96ac9d870344a884e659d5e16bc23582f71cc93abe2d685b108424a9a044c0a51d6618d431e85af011239ec761807b2dde123c17b8e650d6e3b0c01b86c30b5e3acc31a863d014a01ecb77848f05ee14bc01e8eaf1d9e3ae42878e629d5f18d431e80a5091e1adc4848e591d9e3b04731886f14ea1e840ce86790f1e1d4c7578cfd015a0e043df4ec39d6618f436185ad0c5a16c435791f52e220f5c27f84651d77165cb9a4d93a666364a732d40f1d8611c475d4e5d9cca507c284850b1cb9507e75b850f1cc150660ad96d2806f012c080803681133b3c7598e7b011250569a194138b363b52044c63d014a18d42d7848f05ee503c94486c30d6e16bc17b852501f600f42d6862d0b6616c47648eb90a12362448492a301120f5c03684251da2174c1138e96a81f11cc23a8eb48f171e2c04a540b883a3a3aa03c6b70d86012c027852aa7ef533cb1253f182ca109c2ae4e158b5a16bc70a53bd81f24a8a4d6c5ad0b5e26b29cdd81901394d0e0b0973c8073012401c49078b5e16c448341d5833e0752270c5413202151201bc5b30b6200dc270531d847e5582753d7430f1939c602282350ee138ae119821499bf17bcb3f47bf9c561efc3ac4cd7834607323dfccdf0b5a16cc3df8b01263a335c7538e9f1d1607d414d8bfb17020db4738531d99be16b466b8ea70d8a16cc3578b010f7e0bbc5fd97c12685337e2d78cdf0b5a335c76885ef19d138ae2d685af0c1638aa977d2ef009a18d431f8383263a4bbe36292eea69b0384b8c4039807216cc2d8808101f600b299cc32b06e54cd6c00893a9ce318d431f85ad0b661efc99a829105260e3cad181a31ce14cd62d785b3048e089a749cea100b25b1a718ce931d6938ae76c8e2b0b5a16bc67099411c61206640c8417082a3afa40cc8191d994c7e20584091d993a4e76285d31d254c162d785b32c313ac675885b71d09394e74484e51ca54bde0b5831100da157a977c6790f913a9e6728e2b1d4d4ba6170830a9d4f53f47684ea585c21fd273fc5830ebd39de73b8e7e8cf305cc0ba92a2869b195433c834c9c77093471d46118b5a16bc12686109c7f38fc75284491d4d184621286109ce30e94372c6e51ce138e673482731c714b262158878a58f06640e652bb9d1609cc72252a788b20f5a747c5af0b6214741fe4e819d0216dc747528989ea4982942c15b039939de73b8e70a4eb1a4476851e780ce479a08ac5af0b620452715c5af1c55498621197109c6b590473f4e2b9c5617e42f68e349c5716b42d797ab1c553a6e6de8d810af2370a739ce9b1ce5496607081cc8ef713343bd522facee3b4273cce791cfd4886072921d8b324d7290bce8b0b6e3aca8fac63d0d8616b431685b10d5e1084211846509fe0f6a8f4c00f2b09479e032860ea22f0b141639116a2d75124894c427098542dea548dd29c7710a443c4e3789a61524967483d884e20f2716d12904e63d42711c64b2565387636694ea9c3342dc1398f169c0f1964b4f44a7a3f6483c89391db1e9e3eac90684730d2209cc2534e01a20647ec2c4920c9bfb440c902858b23f537ce6ba91c29bab0ddc19d4d75873a440a6b7c62b2e8135b621287da9aab134c9674d51899a507a699c6ab0d622e3a68fc62b2da9340ec4f970899ef47dc7d3847123d13356257848a99773e8c23a91e4995b1b34af74c8fa3fa47b42388fac98f71a0421d849298eb4be463442b98cea0ae2633c05b00be15725ecc67b0df61f125e5c41d084e12225ddc8651a4265b4693403b80765b325dccbb90aea15ec6fd4bb99bc615c46ed4b9b86c219641bf94ed312d2e3e025804f0a5d2d061ed9621095e5fa4ad1848a957714242869068956f013cb7c4ab188760f1cc714aaf86a650fa555c21131852a0ea83957a93f3464c7fc84e52345275645487ffa45a0df41a640ab80ae1dd43ff878d01560f9a439c67710e51d0637b874093430db4bbb49838cb20dac38f495d912e4b5cbe7491b899a4af248bc4cd2fb5242e21d97fa8fc31f543f0490788360ff22ebc6f90bad1aa626486f70d5123b62d786ff07ee19f46df86c90bd25694b1348bf888602e424948a786fa15ec37b84cd069205bc2b5874130412296389871f113e225cc2e8558911f16a432892bb26a11c96392832290f316bc2d6861090eb0df4439c8a510e61a6c9174873a52e1a5445248678c961c7a40ad2b9115e20fc985862386fa188a3f3c5e90bce0eccae547bf849608223bcc2b504ce) (ReplayFast.packedGroup 6 0x21bc2058e631d1e3ae22a3ceb31d5e015c02985471d8100de759803924c2137c05b80530f2655fc9448811088e2064aa88e451cda00dc731405780a602dc0a680311d6600e49448811088e498426f80571d5e0364b218831116622d43d787b110324c7472048b580a63acc01c928900ae3abcb2180d9016e05340e348b39062015c7598039251220442d782f7095e3852418c5ad0b5e182c418964100a520c602b8e3b1da12066993879323d2025a02bc0572c7a014a02bd65910323acc01c92891022014c05b814d0062111c93085af1d8220c476884151c2a15246ec927500ae4c82418c5af0b6608b41138e9890330364029478381a655fc3c1809a8fe703b4b45461181e25a2a2a3c5891d9d09de20392f0823b102c97840b79d6600e49448e588137060cb6d4057a60a3a1201ec18101e25a0a01cc03d00a600e436186af1d660474210971109fe060c73681911d565accb1e403d80ae391201cd65900a609dc0aa85ad0b623acc08e842107ae111c36186af2e2213fc02b85af0b66036404d8227045a391401e96651bb23a44b3388190072184201ec05300ae04742d685b11d6610841eb82770d5e026c72285af249638f42d98227045a01a411580d902aa111c361971109fe00f407c89af027601c405b80970fe6151a04dc0571c8a3a64029805701b209dc0aa85ad0b623acc08e842107ae111c36186af2e2213fc01e85af0b6600bc41896651bb23a44742877101364c9c04b970300e201d445992a3023e03ec1068e3891670124726483180a6034c01781551d6600f44d78071012e4c9c7688e97082e39c22a3c5471bc9206601785ad01361dd4139878124d65b6c73447f38b5a16bc02088c71192393c2f688ca8a8f105c2a38e4e8c2300bc2d6877501361e04139970324d639222a3c5ad0b623acc21083d7088e16bc74882f708d654f213bc54704ed17de12692f28a8f014c75983a50c223a7213bc6c30d5e3acc08e84212e2213fc2d685b107ae111c02b8e4300a6034c3f993270a8e00bc76685f71d22542c74a82771ce11fce04b970300ea392c01c8e6a84ef390c2d78e571cde0b8470b8ea91d1209dc4a645f7823a015c72185471d223b3475b804700a6034c01785ad0b623acc21083d7088e1b0c357971109fe00f402687f31c96038c01c8e6b00ea08fc04b8ec50f0250cc2fb99168fe7034c01785af0b665c0c3c082270bef08b41228e6f2ac1151e2d685b11d6610841eb84470b5e0bdc90f846b2a7a392a08ecec900a63b0475985ad0b6218b402b863d08ca0f5c20c840307b6137c408965302aa04742a088310a8e036c722802f1d72011c978824104763a7c70b8e8a8a8f3acc2d685b10c5a18f423283d7084a3b4208eceb30b5a16c431680570c7a11941eb84190239082e4d689b2823b3ae42848ece80af014c7598eaf00ae036c7604057a57e3b44b258eb30d861abc02b84ff2e22019c02996c71cda060472c4057823a4afc7598eaf00a618d431e820b0072552c01b8ea109be013ca03967d091a111c02b8e4f189a3b644844057809e00dc73088192ca6151c3f980571002206c2558ebf1d6a397c286854080af00fc2d688b50bde17dc4598056916b00fc2d685af123222d430080568fe716b42d785f90be224622a3c04f006e398440c96530fe6200440d85471d7e392c75b847109491fce027804d007e00dc73088190b5e3a6402b88b7116a1a44718420b8fe60c2c3f9805305c2082c73681851d55082e95f967b0fe6385c7598eaf257e014cb29964b041526be02593bc84173acc757881900a600f42d985b11d9a082c0aa804b01f226bc01680791c9d1fce7598eaf257e3b043f98ed08417014c75985af1cce379c99585071bb104767598eaf257e20640299653007a1b0c2d685b30b621abc035806900b6018c0a1971107ae645c26f84ff023a50cc9e2820b1da2598c7648e8b27ee398a95fc0531d6610940dc965510f14a9e02e88789d8b39843b89327012e3912748d31f1d6e105c75e4e6182aa051c7304e878a1a1dda742c047008a3a42737c15502a63a7271ec033005e38f24d7c04100a63acc2d78deb038e09ec3d687b3265a544423582f7135e4bc40198e872d5a3a124d7c22d257e26ba6f5d32f1dc9379e7378ec51cce603c626cecd2d0e3af23f9d66324ea3382029ceb31daa39ec95380530fe6038435b86c30b5e07340eb819f0336160c2cd85990a52376472e88190c7a16b431685b12b4611941ed84df189a313e6f58de70be217bc6f44c4d9d9a39bc9998e66988b16bc6228c4f19be17e4626405380a63932999c0f52cdd4a9e0298e4d1d664a9c999537d8d861abc27f5333884a16b42d883d70c7a18b4ad18464a54f39ec0708ed50b3658cc0eb521f89020bda627c5af189e311270ace15199547d632498069db33b142388ebc9d8f0514a9d4ec388d615dcc464e658c6a18f424744eb828a652a264c4c909d5204636185ad0b621abc1ed83d7084613fa054c0e52e31029607281690399014e0298e7a81131294054881080a7022475980530149362676c86911d8d073e02d81d6814b029401e863d0b5a18b42d785b1039e0bdc3f98d8900be100c210842323ea4ddc23280ed01f20f6c26f95730b063974764966f1cc5362631e85ad0c5a16c41eb846501d236242cb935c9b131b0cb8886af09fe)) (q (ReplayFast.packedGroup 6 0x8c43cf878d014e003c0088038a8cf0e1ca3355bf8ae222bc30c94c119c156de20d84812e4d2abe0b78aae863f1a9c18f55ab996222fc527558faf8e588493a55858eaa571c315874a914b0dec452531f82de4c7a9cbc4312bee4e5aabfc16f2a7522961a588a4aae705bcab0c1c320e154ee1a5980526163a5445186990e4154b691c96d0aa57376424655298e226522a92c123004e081aa8cc65f0e3219141349827005946568ca91a8aa2b192ca76996ca9d3195ca74550b8af24baaa80c0e7097d53f621084be911b0d2c1be9297115248b43b387210d362232167c03300620b3aa75c1c9039601baa74c02f006a113aa71c6a706455356391927f32a50b3e40f87d530821a9c16754a9845208ac036802b07f5203637c83e30ce215e421984cd101a11da4d7c14b02a23ee2479c8f3135d20f6479883ca5df23cc977467991e619e255bc8f3156d529e4799974a94723ccc8b43d191e60f42a50c8f33289526e47998ea879323cc1e4549991e65eca919c8f3246520164798804a91b23ccbb6532591e64c92a39c8f32e41517e4799728a85723cca15542991e650a2a29c8f32a5549064799240a88b23cca80537991e64de29bdc8f326f54dde4799376876f23cc1db52cb91e64b2a956c8f325594b3647992cca54723cc951525f91e6497a933c8f324cd494e4799252805b23cc016406f91e601ba88dc71902f53a1e0a58e869e6f3cdc139911aa87f1b0cc8a8036a87b1c5cc5a5435852e5a9aa18c6830cf60892a17c56d2bf90efe37e83be909b1cd4426477b8ce21dea13bc04704ed20660698818916f059445b488f8e1a223aa11c6532e3d071632481c4855b160c15641dd8d9e077244dc73511351f0e33487c28ab31c442ac538d8dae4e32a0fc7192879231e02088c69d871cd476147e78c721f9a18bc43b062d2a6e36d8a9a8c3f1a1430f4a158ca62852a0ac6cd33051e0636787809f83038c7e04053880a014a05dc4430175381e1b08e069d1f10747474ab189b22ac2a07c0cb32b94fde0059452a7d3002ca1a42ef80160bba17ac00b05e90bc600582f0a7cb010c83253db8336581a3dac14d0f694ef600593daa7731c4cbf1538b801654a29a2c63931c91f5e36987d6a65f5c44ac74a978dfe2a5a95bc66b256d4cae155992c9b6b64046da5321801656fa8b1c6cf2bb9230638888c09d0b1b4cc364c478d9e5daa3c0c6ef2689025e01a96848027311c01b400d85d65852004c449001a1e0404b800900263a1213bc0db04ed39560a280ef0a1e458c72a4a17942e0d2c1b08a00a3630d8c8d8531f86ae4e2a98ec6df29d14beec6892fb2b6d4c3602d804f0096017c35586b10dc66382982cf1121e64bce22490e6a57f0db4b175289942228141f18a08a4eb12bc9d2848b2e8a4c52923c37506ee0cbc179c00b05e548f623384650842038c26151e988d63b0cc46856f15393a364798e8ca39b143c99548b382ca22cc45b4deb819a37aa8d8c35d06c224fa8b1c78f0ff64cfc00983e4a2af16dc2728c2682c7058c9f450e3805e035c3b950ad805e032c3b24fc1890203027bcc4f502ca621a775c719055e580276cc06700ca184a45fc8f30d0a1bfc1fb85e9248e22fc11092cb26f204e42974ecd8afe2a1a04dc0d301353b16206841523993afe141828122693ade7bc827f1f253ad626b81789d671284432856d25ae211cc884eb19ffe063479b4eaf804a00a40bf4ea99d52438c1cc90cc9d530e948b14e9d829605248bc4e99829604ba05dc2650176022a680c4a10932340274ac7e526164ae445185691d23186c3914e8f8a3a553401483fc9d1746d479c844923613a2636b93b92f493a1601a8449081a4f92740c8a32d3d118e32184629ce313342b440f78c9203da737c6dd293120c6418915705923fc2735c2ff218d18a638886289cd30b147f24e67801648f2730c2ab2a5920c6161883090e70e0412c88729cbf11d4a9e4903915a2114c9444eb808613aa479c903054223ca72dc16f210d395e04981131de5394e27291d69ca319a4cb94e4f80864ed2725c2ff2199379e6f384669c934c344324e4383864c34ca94e418c961c8a71ed0ad0592430a71dc6c70a0525ee1a5897a9c731aac35c85029c633f64c0190709bcf10ec2614de585fe4562667ceeb1f9e060c7e04c9f817a551cbb0478b80e6032c3c5995c90a71b3c429470ba7ae1c2a626c3c124510a6602680490c8618e414c49ad883264aa48cc173056e1f22484c0e308361204b4983fa9197002c18548c9a45650841ff48c781a25bea45bd4f300160b9a45ac7150e320dca459c4ef09ee1b22418c2c71ff9204629880b7892a167202bc8111062504c40880c926ba02dc41880c9013a00844598811006e0eec36185ad0b661abc27d96652b22241c0eb806b00d20824b2d887900ad22ce408883128260324abd4831816e00dc1dd863d0c5a117c4d38ec101a23932408c0d91cf502de06a8e4480af1b0c01b83bb0d5e14042d685af00ae394c408950b016e3b3202bc6c50d5e0bcc2d685af193e32845f480571cb5204601b84e53202394465945478c7a18b423340b78b6e333a02bc03707763ac42e98e8080a70eac1f24039860a04b201bc05301b2015c2c18053016e05340188eb300724a2421181b90a8e590c01b879d2cb23b44b1f816b260a157474b85071ce2) (q (ReplayFast.packedGroup 6 0x42cb794fb382a6051c7d95887871206d2c36c50f2d49617610482f29c2717c4709585b9a7a17e469c475ba87a1d6ac29c1af2c3606cac28c42b0ab961361bd8c6cb0830a8414f8ac8812b3c5c7ef80952069379e6f384c4af5718bc3208464958b0a8414f8ac4a447002caee924f0c2521b63c282f32f56182c4369222af5719fc21250479fda3ca47c197ab208d60a67f9904f1e5a5eac7c44fbd82923ef2c12d37507460e7c86658218d722f6413692cc90db01741e5945e884b1aec21287c528be0eb41e5886cac172b3c5618ac90d9a4e5a817c5bf0cc52f6e024808303ca4b325d1c14d205d09961328bdb05252e5eb058ba3172d607e0678f6eb033184c5ec806eb01f013c20c806eace303d4b385809804204fac03d43d0c6a1d4ab0dc717027e1d14ad2509da13a586c80958038d22403ac00c16b13515ffeab6824905e9403628d94b09f77036406e90f696af17e42f68b56846f03647dd8fe5201240340a38237012d5fee142838a9ec301047b040519e2a03540285033819e035476d4051a16a40cc78a823704e601442755277829a49dc08d57ed83de4b32bf1c40b09d55f6e9ff83f9076b0ed428157c198a6030a743c0431d0d47360ae89a89f8f407c7e38fbb239a4032bd9c2a115ed5eae0398094a05f05440a2902e9f6f051c0aa8fb6af3f408cbb0906a91e30a8414f88f0af230e54861411d808e0472bc7c2a115ee17b48fa8b56aee713b4b6641fd8bf607f2778cef71dde16547784f5784fe0a0c7ab577181ce1312bb6c15f027d5dae7ee84eb206530c62ba856d13c12f266188bc8aec315742af850709be5d6643794e12aa15d5620e851d02be1572ba2c0e103ad5d062b8857719155ba638b875b8e2a1d6ab56c40d2dd1567e23896ad2b3e014ab9ac1ab28fd42ee0238045217544be11e823f046244ba85cc235048242e285fd0bf0466432a055c04108e2101c05557298482614aa3cd47900595c9e370865d2f3e4eba3eecccf03221f7269ecce10942127469e434d8bf20d32385c6cd06ba0bfc385969e927f53e44b68347127d3c060c4818b1dcd333e7808cce801f0a0400757258306060477b4e5588ea395249bc93103f224dab91c1a329c90256cbb8094ad7711d4b5d4f9fa3f63d3c22491da9e6f323c239846f1f3d3c7e78f8f36906b15bc29c883532a55c861d183a5229d272e2b889caae3f0abc4bf56f3878e00b2b6dc2af12fe1aec49196f32db55c3e1bd8956ae07182c20f82f72f195be6baf826b004a0fe2b79c37b18a6255ab77c3ad24dd5b761e585ccadb70df44cb56d78dee261ab6ac2d724ad4f1e26693c732a55b4e977941ea98b1b7ca624e8d82ce03a4746488f886619ac44756cd801662bab62c4d30a961402b60c0fb29b920f6024883cad77032c72a569b83ca081ab49c0f508264cccc80882c810f020404382948003010ca99933f00021d92b43c42909855a161ec83d709be111c3c1567f81c601240b58e8cacfb03bcb3454438016510a3cfc36318c2225c3cf55db8f32091caed48938932224ab3dc1ef005959de6f682791aa5599e0f582269caf0f0472b8af6acbb00a4b1a565b8c5a1caab2ac16f14b556ce99a8a5e939b27342bd89d8a96b52d42b88575167552d65a7856d168552860138122a8231bd437b8cae9a3b34742b68d26a7735dd4a504ba7aaa62e9a551c3bd02fd2a7649895b314b109d654e827515454bae7a590a3030e406288cc43b0cfa1232346d605036e06c4070806e8b1f211c2c7444d907620fc403930b089a1a349dc4fdb809a091c0374f97a04206048824d938b06364a79ed5530d922e9ea08817e8cdb19b43358667174d3c760c981911fb5310e25a84b300dd30ee318862b0092013c2494c31986215c42ba8c2e986330ec2bd8c309793310c61f856d18712a5636d86df189509d6c5f8a9484e3446413882751e392e8e5e484991745278e2508497137526ae4f189ab093226e2680cf351ff6063486a4cef99de52d46944cef9a0233bc24e8cec9e33427c34890aa8c5302f4b14435386a618a254ecf19153a15b45494f198aea15c45434ec38c6618acbc84d85806a00cc0178f1890d705bc435465b9b0a196a49ecf3d04e63cf47cb818d127937fe0b792ea9b273b0c2b88a7680330064b62817e8cb7364c1568dfe8c53095432d8628aca70a249b78644a9c748b4957816f2eb6159431394e2aca3002c157836d2e2558ce30d86990ac55896a4b9458a46f128491b561985620822063c0c7018a008c0328222ac0f10c42b555fd85ee619aafdc6c909f60eec01b54cb8af21274721543ba43250eca6555f7831e3c5aaf7c2b702e60ceaaefc0fb02f152463678833108616ec38381f105f20bba9ced90127394e661e093992921535e39787310d66535aa5fc81f297d1aa636f82ab0d5121d61b0825510e951560359454abbb092c12682f2ab9b195cae688649b9363f427f4c49aa3e312436f8dc8a90b19bc334948487630ec41ec55db85de0ac411155d587aa0f5c37384feaba311641ea55cf805e035497854b780865d1c20493b289c3052c204850d09c120b60a58545105a3a62a06c6ef0ae21ce2405c5ab07c6202a3c3d6dd08921e1a5ccc2a105362e62975d5bf0ae250323cfc7230e42185c34a92ea807315c4adf873d25aa4ae4a5b4011907620fc98593b8801f) (ReplayFast.packedGroup 6 0x3fdc0c0908890bb24d4499892d1252077449c48319c3e2acc8808fc72d160e8c07790548f5f38e43a945fb9f66636430585fb1eee1ebc4f3955d01b2071c8fc96830f66231c80447af8c161ebc3dcd1012352063c80d47af9c420d8c3489721219d046e4f38fb31fa6071c8fc87ad0f5e4cb43c987b902363ff480f8fe51eba20c442e96ae9fa73f4c81657ddb02a4602867c691219d1bae96686eaaed700acb5092a893ef27dc4b389df2a7626724b1c5f1053e258a559cab32fba06440c78ef295673f645598f10ac930e1c0da5073a35206447a64d618bf217c46b05029a20242940c0901a8b6f4fd42db4fb39f6640a27eec71702be569a4d5c9ab13c612744d14f15aed63f7478a818720e5384e7098ee7208e279e4f39648a08f070c8238fd4b17f62fc52858d9883a0ffac61d55908d1411e83781871e192a860af961a953f05949df4a1f943e0e94840904681ef1d5414b912926ba1fac949962713e203da544ca51151229e455081dd153d588e0af855d2c463722c5fc5f1149962ee3e5868331b162de75783d69c6b27c471a58b5b16a27c482158b58c16553ac57c07b2d69627eaac845eafab287c8ad45b78e2e5fd42f285b70bc55e3e348915b874a0e748ad576ba6b6406ab75d277203558e650f90f2ac4f27c488055b595960e74aa7d76b21b5187e05e861ea1bf0e641d290dea34319248d0461f8d0a122c247804f08824b2c30f822107f9468636795b52bc50ebeb9583af2341223e12a8355111d500e34182948dd71b9c375802ca3c71a0c14951c98046020cb1c468b8d165e3a8d0c4d50a052e5e14f8b96a22b13b442c83d6a22327c48d0510d9a7a332a876c6e30a053fb601692cd07713f8e1cb90da8f77104420591c8874305343dd43978742456c1cb914e8f77054c3dd4fcd8d22410a7e5c14d02a63fb271ec0dd0d224404b45901a858738f47e58fcd05863f3a162c2c5221a3fdc16391149edf057c4d44e69858e45c2714d0f51ede11d487642c5a21a0b141618fe2906338a44188e69222138a61ae8e20963b192c3278b1c9c4338a4bea8e20807b053401e4d1b98d2346c683880d1a4944368868fed0592453a7bbc047008a01047bb5161aed643ca434c42b10d144969d7842b2e7d3bb60188035005e3bb2865c2072a9e4492862c5952869387e06c96268bf717ec70f91e3080a474a1d0c39b0742462a7b0c0471ec140a68148fb102923f32533ca6114cd41fe0d789f0a0870e741d2916081ef3b1407b44ebac4e439427590b09e4f0eec01b96bd28053bee1168229225d07f61fe95d88013002409ac14702a6412a004c009081a0e948b2400981b20e9409a80092dd63bea09ad07f208604d4793405180a21a440fe90c49eab010c7aa4aa5873a2a9285ac4270a065afc6f34ee9806200cc0178ee880a342d48658fdd058e0142c4cc60b24da5e46816962781aa03747864ec59d8a47e2823c3a50542411a81cd7f52c4e493a762c589241539de2138de697df122c20e96ac8dcb39dc3728af6959f0204247437186e22a941ce83992f210a9626f8acb054a0a8c1ce902c9597470434891b49583604455ed841053e0a845618ac71d662b3a554cbef19952a96150829f157a2b2c5678ac10de250ea4f8c9f1155217c45524e1f880e3b122fdc5fb0c0617cc70f5037a06e40e271dd8990f5d2966357943e93e317e44f84a278d6638ea07bcccb14ce29645138a7901ee2a7a51fc633147d3f4e3058fd30bfa432ac4cc793023561ce08592a290b316c442c585ba3265bae06d8043028e5becb754a0d85422832c0fc0df00f25f04a9857e3a5961912bb5c6912201554606f80792a62030cc4b8c52918f1a444638f5c8237554408d560b853e0a84b054a1f853e288424c8a1e9ebf010c7af4a1b945e286c3858a2c8f2f1a44c0a879683a70a7c0e94a6b94de29ac2f88a709fe35ce424c8a0585422812538ca0314de29c4519864f0e1513ae7f884eaae7f184c305824b30e55ce6862839f219d5ab6340848f091611041fe427781b6071c3d887b30eea09dc762503d808640f28b4c47522d14f263e58683279142c68588fd4aabb496c8164feb874a0e747f5411b9fa2046a87bd6d90dfa1f2c87b4fb3829a3eca87bc2f70a5d43c638b8745064e1b22816d0f121da40b47ea97e321ed43c634890f0a4b70374c0f51ff85420a7c3c550f1aed6101c87851258b661b22858c6911fb93fc6348976a8f771a447f847978d22432a0fed26d205a3f5487b90b1058e5cfc3cb82a505421eec0fe955c8b6f0ecc1fc43c5806616dc20883c4a15b42b4996953689d74394275902ca17f26b41d694dea07b011c022903c9ebf01140208f5ea073443c11d9180a06f08e412091249fa708e412090b49fa33f4481b82c9208138f671e82c5058e42ba3b8c8190ee13f4616282c720713d560208f628f0f1e1c7e883ab1fa53b9ec2d8e139c26332a3c3cfd51dce3f447aa8073081a1e1a814c14f029a051481450b9a17242fa87cc16b21d7091418845fd8c0a17f42fa8e1e812b3dcc78b8073012938ae0ec8e2aa177433487590bb20ea43e40a796ac9dc3496cb9c838a9db73b6c8ff840b23c93b6e20a840723dd032e7708edb01952986250849d14c13b6e06b80d11db5032e78680cb1edd3b8606980db019a3b82c4bc7590e8a06c2c49d2cd0a06)))) (q (q (ReplayFast.packedGroup 6 0x1f2c15282af05e621a42cc8a1a92cf64ac777463f92ce0a94ac087612c5e18fa4b3d5812ada5604152800b12ce10ac3f597db0df619ec3e585e918a65a843cc926c92cf1d8452c82a506da1ca4aba9581218a002c38b8e3b0e8e1d141c48d5d061e60347098ebf12cd38eeaba8a1ba18a56d231fd56d21ad0c3e00591252ee64a4a152c717054a059492e8123005203f4b678e3b12da0c3c2a8875506ee18fc45987450616286a31fc5ad0c7e58ecb25973b067e24fc7564a1b854a13d48158469061e1d5458e85511c7613bc27b8165024603f492780210a6241542f586131db2182cb0680c10c56637450d5055861e1d541bb82a502ca048c07e84f5205611a471d896d09de13dc927905510323f8a82ac377317e3faa187c2a502ca560418782a5286613bc27b8165024603f4927985109ea40ac2348e3b00420a5c060896d2b025494ba6925d2c4e1c5c82a8745153e27c4b205055a0fe29848dc839b22e940ae2ca93f09c770a9427b81652866497438b8e3b0b321d541bb98971ce72a7c1858e729c770a94a19816524ba0a5caba81b107124152552d6150fcd287e8e480c08e17010c82e43afa7fe0f4c9f942a5854a25ec1d786e30eaa5d8c33082972cea29641b78e77225213b421193ff07a643c4385494d93ce3b12493c46927fe0f4c9f9885c8e175cecada43af92f60a941bb87610b2a15442348ab327fe0f4cb9d93f313ce0c2cbee42a586160ebc2cc875506ee2acc15290c510325c821d9c6910e150a9615287450e8e0ebc2cc875506ee2acc52c85510aa6160c86284df0e2e0e1c1c497210766249c550813f0dce03b4348973b1c79249e1bb8ab3127e387c4a6892687672964bed96cf0dce009401583b30cc662aa4a6cfb3156617a48699615038e38ecc7549279f660ddc559893f1c3e14c4c6c97210586434cb0a886931d65f74897903d00626152152c30b054920664948499124d0a961d785990eaa0ddc152877b9566248a152c3af0b32431470f85310eaa0ddc55987cb163a15442a9858309be0a9409599292b6a21a476c8fdb05861a0c148825105424da44a5894712921dec4a642c3858663acb4580f115491e5e40c96f6854b0ebc2cc97a3218a387c3aa83770a622acc3e58fe331b215442a9858309be3ecc0da8797127e287c058806f054a08b44348fdb1dd240f481596ed073a101c8c44a1f836205b43e583708f2f0ef4bd187cb15664b64b0895ef311e1bac76c89e70f2d0ebeb3a9575075e43145599738888b2984c5f91f8875f296414b935d2b02431426f87170ec259d41b786e30e520ebca35954f0e8e1d141948327065643c41c286452ab213542228a1f00465dfca55554f852e4d748628fc38f961facada43af852e4d7486287610e521b8c1b7967514b20e1c3e587eb1e0605d41d792e52a9e5e3c76298109e070e1c97181b30362030c0af98089ddf43cc7818eef03063f0a781c181031a3c0aca0c269018564d6316863d08bd58667b79648a1af586417842c385da0b0cc3450cfa19e435ac96c2a1123d64ae3489028ade74ab4b798fecb18750fcc615929abde04faa3cd6112bde51e2b0cd61905d94676879919d03223d0ac90c32b06e961ce1cc9152a05b1c5caa9902d3019557636286c330e54cc60c49070a087517c1784f0bac2e06c23f9c7f331d51e5e7f190430f2d29e67bb912f2e4203747d9955d2dda00c4c754a678de61bc465749c183c226124dfc7550e6a07844da89bf138a271c4d286cd26622702530ca6114ce126453c4f099e160e7c7845917a1a60e7c8635915831a26aac88d04322c1643e0b2954aaf6307845214f6180863d823ddc2770f765bb27eac06d1fa9512e02f805b0ab54d6e34187470d02623a936c2b105e51ed67a691f9241647643da901aa1cb10ac3098fd580d2156a7dfc16b2f6255b26aed3f51aba1792786c39d22b939de73b84689e035b348654effa6b63f140c18ef29df3192ca6a4ccf9faa064c78647dd8fba333c7808eff1f7d29761a4836314b913ae9368ef909d542c60c781911ddd0d3e1a7836918dd054e0a980969df33ecc70f8eed24da42c48728ef90086512ac79d8f3116507f62d8863d03f963f638b85af0df6493cc79c2db153d63b6b4598eb874a0e8c7f458e59bb238e250dc29f143541be8379720b1c7064478258e1a1a63c440c5907092c33bf40c68fb892b30a7c4ac84a112c16056c0a8a509e2b3c543488a9ca0573f3c08b902aa1031a04ad495d89d7f3c5434890f3074a420275bcebf1d6d59d60b596750ab96056493892f12623acc4964d1b924e1284498497b8b3255d24b6c59903a10d764bd8d1b06c60d744b6573993565c86b909738ad5f06347a0506f8d221ee2823c07b1d69287e70f8469088a5a0c0428a1f21e52a768409047074a2a74837568393561a4478a544b81de512a69cc4bb1da23b0490b8d38a0e7554c19598caa0ab048ca198021018606ba6cfc7b910b93576bfa83f90056088a69ccd391b3e34e424c8d5c85bb059493982dd116540b61c38178a03f01ec809c0fb02fd402642e89f11fd741cc8804fe5835e589c4f890291d8a24c27e9d7630ec1259e4d591f892c7387c4b3896322025a2c7f54967853e259a7e3d8bf20853eee49a85f112713d76b85809e9c7b3eec8808e3d2d16404a463c60b20521a447108363219e) (q (ReplayFast.packedGroup 6 0x2cbed8375055e29642cc8553018e568c298985325c60a9437d867b0bd24fcc3cc9230854b0a94aee8612854b4e5442e89f120510996126875506ee002c1ba8a590b32154c06395a32ef2614c97181d2849b031c07b8297013a0094b6782970146027421f80212d8e568c9ae81fb052e4d74ac092df29561794ac094ab28d63f920fdd76d035d031e06380f78b2a54d2063c0c705aa03dc71c83d30df607ec298885d018e0b5407b87450d761ae4152800b1b92488c0fd896d088a4d8207bc0c703f625b4152853101ee2acc7e985950aa2249a07bc00b0e2e03dc2ca875531860abc1ba40f794b2002c38b82972b024d14894875308d25624c618423078e0ac41578761075e089c1c5866126d60994a2f40c781ee07ec06382a509ea13bc4b6800b0a62093417282d7249e55bc2e69008849b031c07b81fb054a13bc4b6824d0b5e1bec9f4817b084b248c1dcd8e1076f0ee4799818321150936c6c80c701ee18fc3aa81fb054a13bc4b6824d10d2182cae19847076d0ee60c298e2876f285c86983a505424a248a6424d818e03dc31f855103f613d4862896d054a09343a295c31542002cbc686333176074a126c0c701ee07ec4b682a500161c5c2988a1b201103de06384ef054a002cc7e84f505d60b840fd90c512da03dc2a8824d0e861d141db86130c16091cb06863305225f54b1c43b78b9a62d2126c0f70eaa0dd42a880c709de0a9400598fd31b2431438b98f3308e5cec91740f7818e13bc152800b31fa0bac0fd84f50e2e0a5cac087eb0ec217341b680f70d0634e4c798745143e4f22063c0c7049a0a94142c67b0df64fd400597db0bca17a41428784818f093433d86fb27ea0a9400580c72fb617942f48285a9fe499a063c24d054a07ec3e5867b0df64fd4862896d00165f6c2f293f30bd2182414285530eaa60641ba80eb070a031a142c24d0df619ec9fa82a500165f6c2f485e503f625b486287cb17b21c5c3b0872906da16bc1c58221050a19144918425076e0ee2212c5af0016140c36484252e5e0ee65308a9c849b07ec4b6877b077209343aa837503f625b427586b9292655bc862984f088a259cc90936089d707ec4b690c5077255bc126875506ea0a940058a5921e22b2c222c39d22c10ee6152824d0eaa0dd415781fb28d6160cc6c90c512da0aec26f8fb305e621a41dc8eed2496387c897903d2b6a64844b384eb078b09dc3dd91f887730a94126875506ea0abc1798869001607ec52c90c512da13b487895b4849b07ec3f590c5088907ee0fd824d05ab13d48158468849b07ec12693f5075e0b542ca846885ab07ec12693f5075e0a5c8948468849b07ec15282bb09be636412685830b2a15442cc875508d20f4cb9d82d51566279c70f96eb22010b56c6c846907a65cecac48375055e0e1cc2c97a302e605d4b7995b505be43e40f7424d83f60a943f59395049909ce80d818d1e99093614b91292b02002c38b897b0ec2198423493452b12119421183c7087e1574ab6805b02be517cc6182f30e8a5eb4c4741fb854a002c15d8717049a13bc16a85510b321d541e283b90b5e174437d867b31fa493c62982dd0a5a0b5c15895db2df21f9c32286630b6a613c5888273074a0a7c89581fb22150ee61e282d50eaa2c74152824d09de059447785990aa2047c27a90c500166364ab7861310d23b64305805d048e5e343188633077216dcae182ef1c76314cc2382a906f22a8cb8f888112a60c749858ad11d022e92551d19d15462c461a4836306be2c42551c273074a2b148aa846f229909ce8578f0904e660da2dbc2db06ea07bc1c383bd00590f16152824d09de0b540b288ef0eaa16642a8811f09ea431400584df0e2e16dcc6c8e1305c20b9416b956d29fe43e4551822d207a38ec3a286c9078a39e41d189e71d590f1601b8e1f1fd638841b190cf037638fc1e28e829c77623cbbb8e3a8b6f1544277800b0e2e16bc37d97f5249e4fa46298a1b03d6198cb7c85b69c27384c152824d05aa059447787550b3215448628aa31dce279cbee4ee7ae421a447f54e3b877a05fc0d84aa195423fac3488fe29547047c27a800b0e2e5e3450d86330e8a625c9388aa29c270b543aa8599218a384a550c9e732210b5612682d50c7d286e27a85ad05ba5d3231fc165052e560455b98510bca0a9427a90c5001625ec3b091252ada5c844d58ee71fd50b56152800b049a0594c2884f505d6173416d84ef0e2e18fc3a282d48c7f0a94005824d02ca614427a82eb0b9a0b8414b935d2b022adc2f290c532223b9cbc790da85ab34e4364424d854a002c31f8a5914360b541c48aa11c761e14126956c8f0b0bb41788785144d38ee2cc90c51c3e2acc152800b0aa25f6c2c182bb09be38ecab6822d2f2249dcc01901a9c772accb90898109322b1216aca1b054a1f2c16a956f10d20bb216ac63f0b32286c86282a52b6a0b5435d97fe85ab137c15290c50c7e166450d8ab30f9656d452c858305761c5c3a9862b1c3e0b544f39101074649dc7fe42d58016172c9d884ed05a9286e31f87550b321544152800b0e2e0dd415783870f965e8c50d82df2ade38ec77787431c7253fc79383311e053bbe31f875506ea16641c38a1b0a5a18ecc2c980129fe4d6a71dc3870b965b74319985921f205cc0ba967a9c270dd41c395b4943718fc3aa8375070e) (ReplayFast.packedGroup 6 0x9ae4bd80ab09d616543aa8553001204fc0148105020601443ee80ed0b06137c340826b0d56002cb51852d061624fc0d590d3019663b2135c4eb0eaa25ec05585950aa6002409f8029020a040c02887dd01da012c52c858309be1a0429898532c36493cc9280b3017a0ceccbc83d10912387c318968f05e2258c12582c280a31a041bb837500160e1cbeb924f0c8665ea004c4eb14b21d542ca897b01561c5c29881af0362625c02480b9017a0e1c1ba87dd001211a421d8465078e5564323945f061625ac1d99720801325ec2758755015606c41c383750fba06bc02485530aa202cc037822d017a02e452c85950b06137c38b800900161b9c279830b127e25ac33187e721a65c84b4e98eb04d60794c2d8fd0801313ac3aa897b015606c41c383750fba06bc02485530aa202cc03780b9312e29642ca85830d021c5c00486310cc612240288a270a064094966860904025d32028ce1f09be1c5c2df84ed2ab20f2c2e38dd92d72517c12290390fe60142004c4eb0eaa25ec05581b1070e0dd43ee81af0092154c2a880b300de08b4c4b8a590b2a160c26f86810e2e118c51385032c1a1f9cb4e8bdb05ea0c2c49f90d300125c823f3c7dd2e764fcc4f3883088c72c741ba87dd035e02f470f8a5909be14c4231830b127e434cb9098eb24ee0ece5d283b315a113ae4bd80ab0d021c5c3b086e309d60594477855d03622f2c3a286310c7a63cc39944eb8ec21b8c4bd80ab0d021c5c27594352ec610ec330943f2c4642d432281af036213b419482890e8a0b52275c7610dc602acb1184eb0f7710ec33084648f6b140cc1085ce89d702ac4bd81af017a2b02231c1af017a0124276955928e60b560d780490172557436497370c890a162cc8554815702ac14284eb05aa059405582852d1a1d542cc954b024a0564c4b802104990b5616a87b52b46118c16ad46b05a91ed605582852d1a166423187afad8e027401081fa8b8711a43da446385aa057c4d482850b2a02ac7ea944b2d1a0b540af806f084611a43aa8599137e3c0c1ba8ab285ab118c05582852d1a16642ca85c305aa4e9c0d48fbf2b691e161ba92470c7f098cc5d45c381560a14b4696c71faa1d542cc85950e6a10acb7190e50c2a21e43e5867b0df6648455987af08d2046c32f85c320590b5616a863e89d71cd427542d588c602ac142968d2d8e3f543aa85990b2a1c5c39a81b52c921d14c908fbf15661e1421586150f5e0b542e184688f5f0784b9089b5093226923c2c46301560a14b4696c70b321d540da992115663efcc438fd50b2a160c39a8d5d31b208a40f09721136a126c53c446388c618fe05582850bf71cd4bd845b7926a24b4495892927be24e2275c1e10542281a231c0ab050a5a343aa85990b2a625c78181af049a0dd4aa887dd137e11a4211811a875f417c8b8913d1f420b760a4800e85ab11a493084232aa6046c0bf42a5935603da142c0ab0aa909963198462849b5f040d7411b88d2009421f944681ef456c86d40c7887e022a055c0c72b46046c0b288ef01565c3403d80fb02f259240bf40ab8236059427788ef09ee031cad180f70e2e099491081af049a16bc9fa86fb249e157416e8a9f05ae1d5415780ab24624fccb678025013a0194a558a17235206ee34897208157046c0b284f709de093492788ef018e568c91081af0f961c5c2d786fb153e0abc9fa855d071609ec3aa82d70ba2099427a80f70146028406480252d9e0a1450b892303765c848c98035074a0a8c8a680ab1efd0a167f882a11405093608d816511de031cad19221035e0994298824d06124e54b1389f110ba46a40c290a4849b6364132811b02ca23bc06395a301ee028c05094e7052e3b6401081af0eaa048c1898a17050a44444f8824d14090a1676c90cf035e13dc38b8a1b29fe1d147e342658236059427788ef09ea13dc06395a301ee1c5c29898fd04ca28fcc9a830931e64e5435d8745068206dc4b6962720fe3b14544875506e9099608d84ef09ee63f40b288ef09ea031cad180a30142539c14b8ed9004201f40d787552d6e048c1ba82eb30b25d3471a90f0849b3e3c23891968237031c07b824d0aa2099415282d52d8e019408d86fb0f960a1422294ab27e65fd4bb596ce82370b541268553018e09942cc89a92d8e032403282a50eaa160cad180f709be63641849395075e56bca7f8209023627c43dc43af854a0c249ca82d5049a154c06382650b3226a4b63806500f629643aa85832b4603dc26f87172c3206d4c43817f0e8a53fc11480ed020e44bcaac85fa85ab0a94132824d0aa2031c07b83af0df60a1416a844529564fcc03294f72d9d11169188aa525bd0b561d7824d04ca0b542cc80c701ee1794b678025013a53fc837992c875f0b541528265049a16642988309272a27c46cf430990d25c1216ac265049a29643aa85990aa6160c06395a301ee137c0fd81b330a600a4013802101da0e2437396cf013a5d7c8f388c713ce38f2152c265049a1d542cc8553018e568c07b85312ef2028401280212d9e07ec16a85e5050a17ac18482a514e10b5605180651db20b541898a17317e46a2189c2af32ad0b565358313054b281424c972084cb093452c8755018e03dc38b837506ee0abc13282a532420cc416a84550f5d0b5638b862b0c721d0cc4f42a584ca09342a8875506ee))) (q (ReplayFast.packedGroup 6 0x1d4c0fe828506e2182c9e6886906ea5e34ae18631024612240149978850b02ac05d8327061e01443aa800912da0a14199c37508490a1605580bb064e0c3c2a887cb03fa00244b692e3050a56d2193c0ab09de13dc0b280090d0203ec92e817b26aa56bc9548179055e4b2c040924f32f21232187c0bb02ca614427b800901561a0438b87612b0215745e586310c7a1834c7995130e8a0c3cbc78ec514190c3e05d81650aba1d84004985127ea13d49d7896d2c4d09869f48a9e8177002405d817b04c216542aa82610b2a02ec05586810e2e2964187943508765d8c3309870861f155c130c0bb001205ec130968d001202ec0828fbf061e4f641c2878525b10c3e05582612d1a002405d81050ec216649ac8bef2a8a1f2c195877a84c3002405d80ab12da0c3c3aa8a5902f656bc19380811d6a0ccc3a29921070a09849f493d90dce0c2c032822329565fd44f897dc866702ec0558009061e0c9c0408179020e3ad4340817b25521d542a8896d0f961d4ccbc86ab274a1224c9286310c860ce41bb92230b960b7cada4327815602ec004830f0eaa01444b68bef0f9664843bd430f8ec20a5c37182610df61d14199426b8e2e1b2492781fc84c31a0438b8a592aa656bc9aa81bb82f24b2c56740bb817606ec00485fa837706ec05dc00901561a0438b826b0eaa1b8c14b95810176109ca1a855d08765d8c330805b02be2964322942708ce0f4c1e394ab04ee0dbc1308c7b32f21f2cbfd97f484c32964445808304c2517cc494277865a09a41339892817709ac3aa9581001202ac1a6946b04ee10ac3f598510c2a05ac32e80510dc61a04b1793a907e60dbc1c580bb10da1ed213bc0ab00a209ac3dd84eb0156014413587552b020a5c004896d04ee179455b816b1e2a248a13bca5909d60d343a283790156014413587552b020a5c004896d0e2e2fbc1cb8289051655b475f82772c5e435c19342779f6644bc0248a591c3e137c394836f1dc25a7415d9473061e626481e955913ce3b1484e88b904ed13ae055805104d61eec135875507e74b8c56043978d021c5c5f7888b017e18c40128bcb32f242021a6c0ab04d61d5400482970f960cce5f787eb0d021d4c35b86b90f961b8c38b8e391b92376424496810c62190cb5e888b31764a4a135c00928d609aa193c9251272247c490834d126509ae055800912da1d842ca826b00a20dd4193426b81561d842ca805114b200244b6868104d611a4ac484f309da5f5c87883278fba248a135d2e301561d8452c85950aa200244b6826b06e20c9c35886b300161b9c08583770c165cecac9833f07e609a4a4643278e8a1a042ca805114b2154438b839700920ccc1bb832709d65774ab6433394b2564ca1485030d9240bc19982b72fc513ae3a286810e2e0ddc19390f10652577417984d70c26185413685c128a50e5e52c85530aa21a0438b80eb0916123c5f78ab71fb600ec02786310c8611042218609217e649451397ec86e34b8c34087170f965f5c5f78ed90c66222a142c6810e2e53fc87c97f517de222c05f8631004a65ea135c0ab0ec21654028800912da259c49141bb820a1d82004c1bb02ca0dc4aa5800883770dc40dd85c301560e5c1b8828500120414c908ab3070e06a4340848f0c6218f42758fbf001609aa2e1c371020a0a143e5876121ca3efc2ca95b486e30dc481583710b2a109c055839700121a0438b8a590b8650d42ae958108765d8c330805b02d6119c322972f078e0f4c198836f02fe517c013985c8b870dc42abc5950ec10dc6055800912f63dbc1b8816501f649742df83bd0aae5c540bf45bf8d0206a41c3848f088605fa2abc0ab00120e5c1b884f50ec2154407d816d0c3e11a4231cad130820a8414f960b099a2b1a1b8c00901560dc421d846289d71a0438b972f1ede2fbc0da86fb20590dc60558681001225ec7b7871714b2118c318844106e2183437184eb090a65e40da86fb20e513ae055800908c60dc43aa95812ada25ec24581a91f85118e3408489091e06a43e598e50ea50dc6055800914b21d842a98551163a1a044bd83971ede05b438b85310c6211041b8848532f206d4b2498870df60de4c90980d15661b2c005897f127e25ac4fb82ab27fa545ca1d43718882190c318816d0d025dd42458049035202f403787cb0ea61aac35d86b9324a5a3c1b8820505e50dc61bb833906e10026004839701550f465d28ad12f66299caf186cf27ae1c7a1cbd5a300a23aec07387ae80a3568c340848f26b2110c0504009801201440b283970767109c2ca8556872f0144004897b02ca1c5c094812502b2002c07f80fd0362493c3a290e5245e22da028c009020a01440ddc5950aa904163aa855480a31c5c055868100120b0c4bd81bb02be04fc0148105020601447df961f0ab6122c215916103563f341cb42c388d2562421d8423265e0eb424441bb92f602ac0d8838706ea1f740d780bd0e8a012400486810e2e3f547df826b0016435c17882ed0d8e51cc24482d52dbe17048b081bb0b8509ae1ba893f21a60dd449f83a522a500264bd80ab0e2e13ac2c185510aa616543aa800909ea13dc47781af0362625c02480b301720e1c0378375045a0ee4739811f254622cc16b971f2e42254c869985b20a1002627585950aa602ac3408009027e0414081826b08d24e94279924f1d1d) (q (ReplayFast.packedGroup 6 0x3952109c00904260e2e00789a70012003c01e81172a8a06ba08bc29701ce168a085d6cb2cf100f6a73800f801e00f4a3540cb8c6a55643f9403d801e057c085803d2e96156c2118468807b003c0af8009027e0084a108e8f2ae2042c45c8447272a0e2c01e85a3095e12e40618116807b0024085800f0716508445c84df2ae2057c09f802704563a3c7b795810aba100c21384232b2a1d44a8281ab0196171c7bb848d225e00f478c438bad92067c0d093590ea225ec3da9344801f14c4004810b284222e400785f3071661f42d184af284221742db438b8be6003c004987d126d084ea1088b908c5045ea10987d13ce3ebc1098f531cbe47ba007c38b022e003c2f980092842042c45c85832ae250842d184af0972030cc478025087e02041c3860331f260941ba866127c612da301d39513ce0a84883906b1ea61dfc85541178012508408588b90aaa137c9ca89e720d6045c811438b8be60024c3e400f8be6180c00485a3092a508408588b930fa5fc4c6c8f610b0620c4ab885310ee23f54c7a98f90452050c897800f124a5bb41c583a5230d2496018802f1de11dc69ca89e71f5e47fc7a9427384e64402301c5f32c9206bc41880092ae2508408588b9088e155414b958109be55b41148eaf1f6644bc7af9979001e31ec894860f091a249c76d802f0ee117ceb6480092842042c212c8b9072d0e2e30185f313dd07ee25f85a2821707eca358a1b09d6285c0fd8009084a0e2c08545cb96ae2bda2abd65311150e2e25a838b14ce4f621c5c2851245042e50d8425001213ac2c18a1703f6042cc7a98f902865b2cc129451050a155c881410b9436109c212868100125084442922b0d721aecb6584eb142e07ec71c85531bb2124caa396bd0b96184cab78247124a478c085838b065660922e5c681092618c4aa3922b0d565b2ca1085cb2496478c1c589b526aa0cac621968f304913ae21384ea884b285c0fd80090a621092533d2ed02f51096a108424947f0ddcc124a1f86ea609250dc009142e50842d187eb03f6249c2d19814934b26943a74a17ad9205a40fd80092842247e0e68ed9072d07ee00481fb1faa55b4c4181fb001250848728463ad920e5a176ceb121b107ee0fd82ed00125aac0b6957108c50bb600481fb2842247c434956f05da0024a338943127e4d3cc37491f83f60024a10891f24565b2c35d899f141a0bd617a816b05e128361859824923f07ec0048a07125a247c2a884bf29fe609217ac2f127aa0bd2503d6c9140b00241cb41fb801207ec91586ab284238e46ec8a052c6e18c439599212d95281600481fb28425b2c4cf9571136b0a14c27499fad92068c5f74927924e49420fdc00903f638e43a7874b070e18ac4cf800b1405267e00481fb136920369a59725101a3f22276c0e3097d07ee2768009084607ec4cf8a0527c60db4c5b4a059ede108c50284bf01c659241ba4a058012247e2d1891e933f0024279899f0e5618ac3a889bf870e0dba4cfc4ed001207ec7b7957106de4ce4b2489bf311d07ee21184ed001255c44cf93e307ae009401481fb018626fe07189a38b460a5a4cfc00913520dd2276c00909da38e43a7819d001213b471c874b0c7218ec3a781a12ae25c8c51396c9284263644da800b0a06022c26b89251f3e267c79b8943134526d671c874f0e960e1c315928306e513b6b648009084613b427989bf1369280e3958374937f26fca108375272227de3058396937f0abc9118396936b00241b783870ea218ac395837693530e1cc3d89a58ea21aeca59499f9db641847a3901523ca47f4b5d8fa292f7165c98a496d88623a224b3c191031e3bda205c4110816473a0b8c31502e1258e7cf8f371a7e2e4c67693031815254e23a8fa09287429c80e81871e9d0cd619a8717174d24b625d891e924f183c0c6848c924b10ac309973b21ca21a402e824703de1baa212d87d0849025e2248096801f3dcc81a800f218105de03d832f02ed248636c942e923f440c7a791fb322a4072477c4f5327d21769ca885c918f4e5433148b988564394309824b2e0922064a9894306c2267a43ccf53220e408cb4290aa83d307a4111486d828a053c827483181b240ca40cc18703123cca406c18d1e0d171e9a585c68f073d4c81191070f0642aa3f9c62b32451f9e06c925a8fbb53e41af8ad68f6b03a407293148f5f44fc8bb906105ba3e8a1d7c3af019e3e823c3c0cf001d0b7606782dc8f0b0594c28477b876e440a331c9f1241d187e27b98f28c1f3d4c3488f468b8f3bb478b90b921761e1a2e1c6bb02151706a5583968aaf3eac853829f1bd513aea2a855c891b408c3489014884b24a440c892f125a203449a43f39a3647ea1d9c7eb072f47ec348920e86e3109c262434d8b5e16b4b308d888667447c734900e84d70ddc1ba984727d20abc2d7826a812b60a41d28094864f3bfc718430fa132403c0c090f2850b40748818181214d09ae6c495dd0c1d07f6c2c8374820b403c7a18187213102ee2fc893881570b64a024009817605940fe83b303fa02ec0b2954b015607f405d8165020a5a34004896d025204949cd800b004203fc07e924f17de02fc971833283fb02ec81580ab017600244b684ef09ee1c5c193830f0aa207f43a2826b0d8a63cc028842483fb02ec193830f0eaa154405584f709ea059400486810f96) (ReplayFast.packedGroup 6 0x12ec4f794ab084e560c52c84950a060eec50d875f0e2e314c3e5943d25222e9c16c893d0d1609ca49ed6db13ce447489c90e1127a401250dc719291d02ae21380ab22d527961d2878b1e5514fe38c89e48157157ca24875f0ec201a4a2a87270e5231ec1f885172a7202acbd78de681575c4429f80ab2879279619786790d9127660019668937b60445698571308126e64d189b7937227644de8571136d27662b7857713c126e64f289b90afa2762161d7e7262a18bc1614a1785023c82503cf712a7a3c423c5c2a1053e0e943c58f8482a744148c291dd23da03640a9409590620a8404a48b9a7d20dd2360c6c10d8a63ca0f6c6c1117207b2502d1c707324612501d1c30732460a428c7b5062d16ee42885ba93df1b9cad649d7a3ee3d2c22491d687430e847e549cdad5e402a4e5c09d00ca08224dad0c9073e43524d1d0df22be0e74864499f8dc605ac32e968f0621258e492893b1272334c499495388d24c1488084ed9ac213b249bd795126e15f42bd8d8c926f36642bf8ddc924f47148db4925ab461d22301c6032131247e7a186911e992326b0b81ae918f0a7c1508ac69177012c0d788ba91730f1caac82b5056e0cb4063802c90bb21744f28c3113ad21764e68c3113951fae2cc935d1d76558c064885d0fd6042a42ec60302091fae02095110f1a041442e81870fd63caa42ec69120351fae0188187029e5ca47a647afaac64baa0c2d1a72146061487f477f8efe1ebc7ec81851f891ebe3bf818f26611dfe7fc90d30302422a3b8d0a32032060487f4757b26a63cc317864108bd1d267a590a3030643fa301c6912149003e88c800e8be7296422d8459013a140c35f96b08b9b1c9c3ab45cba5e63c422dbc5b721e507ae02681eb2de5171e139869122c216de807818d1e85150ec95830e88c703a4b5344258c92193c57b43b3a1ae083a085cf5b1dc6061c7b4400f88764c54a95846880130024085800f02ca0ecc2ad84232842439491586ab0d022f2c31885c90aaa5b2cc7a899f0cc50f468818f4f0306429a1d9c00907a20ecca1093e30c16198a1d9c3b300125084212956f310510961e883b30216003c27a800902ca508450293f10cc64ec4ba68c3b188608141248a3e87a3002408596cb070e0ecc00784f524561aaca1083d1085655bcb9f8a1e87a3002408596cb070e55c41d9800f09ea1a04b0b94210a62281421393f1095e118c0d489a7084a0f42276cd6b1ac90f4658e83750ef6609418582e511025d341e8447f874a440a231c885202606ba1d9c10b001e0024b65816528425b244cf925917dd0e2e7cf835da3f6419c90691eb23b611bcc3641fbacd65642085c00f02ca042c004942121ca5d2c1cb410b82160024a1088b90716231a085c00902160d74a1081fb072e109ca80438b8216003c00495712cf2585c1ae81af2c92407a1aec10b0012508450388b929cd042e085800928420d7445c939507150d76004942106ba0ecc0fdc42b0fd63b640fd43b38012003c1ae810b09ee13d40b29421072e109c25f94ff0cc60e5c25f80650b9a5494175982487175084331435d801e042c0b2800928425b2448f410b8012042c31587512ae250841ae819d03520e2c45c8661272a64843b88feb174a17e4bd9438b8012042c1ae838b084e12fca7f83b2884b483c9f182a10b950ece3158751033a620a1c5c009021618ac3a8835d033a16da1aec009021618ac3a88387001e13d4a10835d117219849ca84692d920dd43bd89e7110246ba1aec00f0012585ca10838b035e0d741d9438b80125084b648425072e55bc1c54425a8424f8c4fb438b801255c4085862b0ea25c8cb64838706f2003c3a586472c2e13d4a1098d902ca0e5c2158ed910d23f6c1ba95c312c61eba085c00f08fe18d400484f709de1c5c231838b070e1d240ce810b0d925b54c12438b801e13d400496172ae210940da988f0716268a231c47f0c6a003c27784f70e2e13b43a484630d920b5c54f44ed801e13d4004942109ee102cb0b9571036e0e2c1cb447f801255c400784f528421d2c35d847f061653fcab69469023e0b94036805d2b0213b4233864303de4ab2276c009084a07ea23fc0090ea2118e1c3810b00126094212c0092842003c27a84f708c6102e215978d0c15042e007800902150e2e071835d018610fc233435d884e13b2085c4f7140500f64a991e0801f042ca35810b02be00241c5974b001e00f422c8e390e9e29647ee800b084e157425796132d921254a108531070e0c2c1b7835d26e90e2e01e80092842109201ec10b02be003c004803d084e5d2ca80922b0a865bc471c403d8012508401e83b2822f38e42aa410b8716003c0049421022e171c213810b31b211fc46484811bb2221471c809f2fe21552085c009001e0e2c08b94210b8e109c08586812b4631ec442809e8217171c2138009001e0e2c08b810b284254c425f88b90815171e1c580090b6f50841d9c5a307650e2e00780e502d2042c0e642139e6e32ec647410b8b6e05ac004800f0426042c1c5957106160c440058fd52b02168c25784592cf2140cc5781ae8b6f00241099825001e0e2c2db80090426042ca1088b92ae20dd4b098eaf0aaa65e49dd85a32cf2102e22c840a821755c41c3810b2c9116de109800f096f568c0d7440ba03a483c8818fab20ce48348f5840b01b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121416a40eb891614740d7408b80aa021404d8a5909a603ac07b935d0d161d7c3b0806500b20384a1e86fd0e5207ac0db87cb0ea604e476c863b0c720b0c04589ab03ce279c8ba83992371079ebc081e70dd507ae04280f70ebe1bf462980eb00aa026c2a5854d034207ac5cb810483d726ac12740f781d6021402a83271356026c07b808500aa026c0f580eb064e26ac2a5854d0356093e807976120bd07ae0758055010a026c19389ab21e61e2c7a140eb80aa021404d8a5909a611a4ac4931509e60f1c075935d0ebe093c02c92a5287a031c0f540eb810a015404d8469078e13cc26989ef2b122964075824f80924c543af87610dfa1d4c1c3943d0e52119421f81eba8be0dba075c54b0a9a134c0d980c701d61d7c37e81af070e50f45c7851d0272517c0f596c300de5cec127409b94b2152c269809b063a118c262806500b2038c0d781b30a3a04e4345875f0ec2140c38b8387210250f439494732d7a5b0c4769780863b12c49ae81ed83da12043af826b8dfa5a8c0d596a883db06bc28e8c7b0ebd026e24a8a590a96134c1a1826b054a130cab484bb064e06cc02c89ef06f21854345875f0ec2140ca1e87170dfa314c0d787470e52114415481030a3a19140f685e504a25c7c33689e7084a654418e4085810a026c3ad8e012ef50e868fd89431355026e02a809b1d760e82197d00b065e425a1d0c42731d206c204dc08500aa45ac28383a1034602cc0d58371088e419c8539103203a3d3cb3e932301350e8602a916b1d7628fc0d7434d873245c2197c1871e8102164b7808485874bac3f5826d820a11cc085426b884e093607484c283cb47dc348920a810b015404281b1026e5d4c28f826b0b9a0c9c152832f13724c543a940858ec21a2c13581ab009201541938729010a02f405c80b32aba1d7c37e87470a5a0794161836f049a60441a695bb0816257c136960e869b52b42e4894d22c1093621187da83cb1c540248427090211f449e855f0a5e01a426c937903d25f240f294812525021638a81ab00920c9c152875f0dfa1d1ca24824d0046008404180852f1219144d58ec0865f5a0c07b426b80aa0c9c418868b0ec21c5439481af117604dc28f85190a3a04e49bb86c90ebe314ca248a3f0abe5d4c894806d08464fd4b338eed0b92254c77d8f7713ce02ae1d08ec50789015602a819b015606a46f94055865e02ac1a680552c265de202ac34d00f65554197854d00aa09ac07d925d02fe5ebc38c848b1cca4032135c055069a0cbc2a580ab04d65514bb8839709160fdc76c426b81560cbc26989ef0876205c30597af072d01561a6807b065e152cac1826b01f6015427b817f0656558c05086ad0ead09ae1a69563065e152c1a6958309a602ac538851f04d50d3619780ab069a1c54371961327c61cac315862d0c62287c249832f069a1c5437180ab2c264f8c395862d143e12ec496819913ee5aa250fc4d30a3626b4c798502925b02ac1a6832f0dc61cac31693e32c261c5425d892d31e627de37f89f6925b0cbc055834d2c2624b21a6c32f01560d3450f8a79033a280a53cc54d24ba134c53c883100aa153492e82eb1b0a13dc07d976508d606d4195817f00e23b5c76a906722063eac8c191db31e6051c99f823d0a361e343ba840523d5287e055834d08d6141c50f80ab069a2a240d38ea8951311ac28382d894cf1b34433434d865e152c055834d0dfa651ca10832b034e5aa475783fa869b0cbc2a684d309be02ac533805524ba2a240cc935d1d7601947cf834d06ba146c45c4a89865e299c2a6925d09a602ac5388a798a3e3b5445c4a71b24206d2533c32f0a96134c0558a7114ce03a41cb8ed90dfe09aa533ca7103320cbc2a580ab0a0e130c5334a71815661f44dbc9b726c929aeadd839694cf0b647d5920d08e647ea197d4492d8e0cba51fc1370a3a658c2af493d884e13143308de6865f643c0558507127a11ac1978a1f83320b6249ec0ab22d60cbc3adc1690dcb5d4c1cb432fb21e02acc3e91030f163d3a16ccf4f203a3eac83380cbaa5a21ba055c0ab033606a40d280810196152c3af87170dfa5a8c62987cb0ea6607cb5482a5018618d41fd8ed91d5e0cbc45985c7309d0a960719128819702ac04081a90ebe1bf4b518c532892030a055c0ab033a05a434580cb2ece497426982db0ebe1bf4c0340cb81561a2c0ce81990196134c28190f70ebd032e4b780ab8156059492e990f00160b6c26980cb02ca4974c8799210a960bac005805505b216bc2d68e932e7e1b941528ed103863852152c5ad0b5e279cb2040cb8d5a601c3af40ab8156032c52c82d9266e122c34580cb14b20b6435684d30a060a94aaa875b2ab10a9606584d314b20b643568a1b015603acb74875f18a61d4c9a282a5172e16da152c9ab054a46d2065c0cb0b7f1bf43af40cb81961a2c05596e9127a3994aa985bf0ebd24f606596e9034e0cac3af87610e8e1ca475790730b5e1b0c297841d07f5032e05593370d5a122c06546ad8a3e06d2065c0cb0d171c9c3b040cb815606d402581370202146429f855f2ea605fc211807b08d2032a152c6c92db62e9a065c5c7054902ae0558a5905b2032c2e6d6d90ebd0b663af87610e2e1bf43a387270e5241ca065c4bb084e560c05581b50a3e0b6435686b301961d4c2e642d9836a147cab480ab09a6) (ReplayFast.packedGroup 6 0x41c0328ed92c02185437f83730dce286a152c05501be0fca04ac1d1012903de05d808b01be4f8c535854b09a61b8c39585030c560f5c012802900560e5ca55860b048e0c7205dc0f709a627bc06f808b01760e5c075d4ab01d6182a05dc0f709a627bc2a6854b01be015404580bb02f60cac1cb955b2fd617cc50240bb81be01540e882850176556cc4140f781be01540e8808b012b0e5c1849752811701540e880df011602541b880652a26620a04ac08b084e05942af84f500aa0254ad792a928a24d54b6080fb005a1fcc04381d2812b022c21381650abe13dc27a805501be074404a84b101ee116c15285c9295a198a152c40b1fb64b0a07bc43b270a13d42988e770fe603dc1e8865f0c3e146c24982d312c50256045842702ca157c27a805501be0744ac1956901ee0f44a89861f0dfa26da045c30f09a6037c02a81d1011627bc07c854d084e025405d97af30f902ee49980bb2f3d022e213977106e261f4071808a81f3182ca55956901d7091c961409583a20a1426989ef0a9a109c04a9583295a03aa04ac1d1050a134c4f7844709be109c3c189e7295a130c15294ff0129026e0e8842701f2026a187c05501be109c0e8855f061305acc41424f8e56038c68f40df81be079602a85af0b5a182c4f88ed081bf01542ab81e50ebe150c12784d30dfa1c5c0e8868b0ec263cc06f8729064e0c3c184805114c10c2638b830913de19eca5580650155093e2a1854d09a61d7c37e871703ca10ac02a85570d1663cc2f28929326236fc1848d1b049d1796498892f093a171e2b791f68a871d7c0f2842b00aa155cba9806900b6184c33d87170dfa22dca2481d10d161d84394854301560c9cad7972f0bc9150e49c892f126224ac4269381291224a20f2c75f0dfa1c5c2e384d300aa07442ab868b31e6037c2a1893103ca24a4a56862e83cb24c40f2892e8b8f01540e885570ebe1c5c37e88b70b8e5b6434094ad0d161d8439490730a8624c4317cfbb1d8a45822e3c0550aae1d7c38b86fd116e51240e8868b0ec21ca431787cb0d22171cb6385428d2324c44948fbb093a47e2317c71703a21d1c8398543125e24c449481e58ade07922abc62f00aa155c35684d30ebe1a2c38b86fd31e61a441fb99328d5b109c76c830909891a46ab484bb13de52aa317c0550aae134c0e885310ebe1a2c3b087170dfa50f406f98f3144e18bc1dd89390d2252b449a8fbb0de244048b183a51266267c8c04691892a12ec49493950cd647d449946418b8222ca317c5032c8e0c9a2f9d1e9311a364c53f4557884e157ca24916b02ca51540b5844708d601540e8875f0d161d8438b86810dfa5b6433080ab20e6155c19389e5140d17969bc80de8b9b1bc442945c18d661b02296c71130c50b3e36f82ce82c703f40b145178afa3b3210cc22f043107ee37e889a828b0514acb417781ca07ea083c10702ed05360a68fb689b31084ae844638296653a211d383097d0e862b68e42863b1bfca4d42d59b4612646af42d3925e24ec2b8893083db060c72240df943605ea055d6b10139015602a92e900aa07b405580e12af502ae02a81ed01560b4c06f82a509a6038c1b889ef2cfe52b455884830a9605ac185800b0a0617ccc3e89e72f3e069443c40df94b2134c06f41ed80aa490c0f6805501560b4e2698a5901be152c02a830b05a60e5c9e68ed72c0107b602a80ab09a607b4b2388cb0a0507b602a80ab09a6296406f987d011503e6a7f84c281bf1a2c3af943d05a60c2a055d2f700a9022e7a791ff1f5502168f796a523bd0156042956331061d8404280550e2a1c9c07c808b09a6152c3af86fd015613d4c7998fd063902ae39387290e2a568c52c875f0dfa134c2819559171e558c0d98747070e5ac41b79861078e517a045c0852ac60154055808b02b2037c0d740ab81f21c9c3948715010a558c02a875f0dfa314c05589a7303e10ecaec95f30d02147428b82d481571d7c37e8c5300aa0214ab180f90e4e06bc09b851d2ea6157c2f2854300da108c8928efb04523ddc0f6910101563b1446241ed8a86279a055c5430fce02ac88040f9810a558c02a84272b065dc40f6842731d2021402a84b6811705949cd4085810a022c07c84df09ee13d41d08f9f1dae3b54c79851b0a3e0d721d0c3a10ec10f1631a874331e50e8638a84f509ee152c2df98f30b5e0c76b9f922e81f3022c04281650dca03e43b042c3808e1c2a07cc08b01f20214135c1650dc903e604281652ea6022c2df922f01f1079e357965a81f31c5445b408b810a0154213808b2e5a0dc425d805901c606bc28f80f90a3a4ddc0ac84f731e6054e31b86410925022e04281e709ea1fcc045876125ce137c22381651d7609ac1528481107a02f411689bd02a509ae0f38055010a022c27a8ebb0a8e134c0d7851f03d722e4a1941e7810a109cb9940f78c5e1904233408b884e1c54b9984f709ea584c2a385bf31e5021607b808b010a01540f3854b2e5a15340eb839707423b641fb977483cf03dc045808509a627bc0f3935d00ca17020f3cebb01ef022cc4140eb93ce5e7a04dc327136d022e0428a5909a6015404d808b01d64d74345875f00ca03844289775287a1bf4629851d07ee3b64b3382c312b20eba075c08b00aa021404d80eb09a61a2c3af96e90ec21bf4b518c530d0257cc394826b0356)) (q (ReplayFast.packedGroup 6 0x127c23681570ee6215c3e3825904ba0852053c3e30ce21be42d584cd0af210cc557883b1072203c431882908f211dc95b887b0a221454347849b0bea5d0c2ac852d0f1a097c0534ac1a5722284a664aa18b3a072ca7e48a7914e32dc65a8aa11bb634646c5835706112a863258aa11a2e4acc67e4aa186ae32241848caa914f229c675831b15423424697864b29aa349a550c31b19322a847058ce1156f15e43668a789543192ca6a8cc4914f2a844538d071a5a34c42bf98d111524abcca98d24914f0d2498d8815114e330a550cab71542192c334996126924a8467f4aa19a0a34841b18aa0956f0df41ab86f7290612346cb8675111912362469298955f15e448b4aa591521d9cade4aa3912e3902550c6f70cea542a54ec64b1c82535444b8c9924266332282c5790a0929e61718a78951305bc18fc31f304529e60b797570e3d1c96266857914f24af238fc71f112e4b5c0b785670aca189c353872494f34ae4c5c4a7189aa516a044c0d1011129ae21d96d28cab17e432a474182de1d02312c7130c49245e0b7891694c31334c81493d8d6e24f24e6c9cd21dd28fe2198836917722ec8d54a278d9a13349cb4a1f832657da132cdd904c91fc6879909903063d0a303c4150c0e1fc425542618e32098250bc3730efd281e7ff90d90302423a4fbc37d2c8a4b523a0c741155d27ce2bc8da0936b3e5c85448b9935626d20c7c18f1a0118be45c91aa831f3c74789818f1de917ce2f9818d0c5d2566363895893e3010485649e5a37e0e648bf40afa4f602ba4f1c6432fad087610e828e937b421c7fa81871e5d26e6c39918e936f1b8c396460f9e4a3fa40c3907c891b192ca76409b891a026c30743b5b2f237641da49ab87460e948aa499f9af214ec6c64977829a2e8c7eb4963883e55247ed4961a59a4b3a4afc2ff14a12566a15834092a76534967494da3160e648a7493d8d5e1b1436195fa927735fc29c8d78927324e429d8533186d24e66118539185524d627e842128c524ce20b841323f124c60a581511f6924be7e080252de924b693490e8925717e49de43db899a581a007c461001d000e1ee83db00da5a5a000d53300021d943c680032a1d114e073974f284e114a43ad20520ce14348f54491a0e243ec818887521de439c07a805309223a62494c4cd086657fa481cf4b1e92161c78848cb8d7213ea462d17f24161c0c90046ad93561ab245dd10303223d3a45cd103031e4072440c881237d22de62a897713e60d444cd48b39206186244dc06732851a2ea08873883cb07943454367961e0d9c6024895985a14cc61c4881a376161c86e48798dde56c43834875a06243bc28690fa90a762a45c3485185422cea418c4310b51208654682a1141110be2178dbd0a7214cc6eb481783ca386a3fbc65910e9132641084c88fdb2c44440478b8fd61e2c2c3858923e11fae87d90ff0b0a43ca3edc06b326d1e2e8fb858b240116a62d4864911291e0e88192050b0e483225ec0e309791d6e8499003030e3cea03fd5a301425d3c03f848e8eaf40847a8818d22091c2e73e81831c8d1bae4b090308dcb42a47a8818720411b068009091030e3ce2356c9e313611a461bf921531511a2e6b984971b61198e7a29011030e426a30fc61f0c5f18bc13f82831db918be50b8ede8c3f17cc0c3861f04fe0a0c7b2461f9ece0a0483c45f39eae3f9c1408f588bcb610c28f90c68aaf32342be8cb88a871bbc1be82ab3232486228fd8431e1914668258ec71fdd13de203840d239513ce06c80d51e21116e01b8411080a3af2205c2ff17cd0fce024804f09150e2e265928086e30e1cca3435d8e4658cc390431d836a0cac0d74039886a0df42b88039102a22a42b187671d210c3e1bd98fe86134ac4390889725ae0b5690987ec85a7538c1be88a900710a96a738f4e81d703ac7f9426bab921caa0f2c1e505aa12746a0424f88e611bc7b641eb8dc6157a0f2c4a105a9041e7cc827f05063df207cc2b505620dba07bc0e306e103ae0c68f2c81bf4b2cc0940bb8fee0fa2052c43b26d9026e0c38f18812b568cb6381b6811703d4b3440858876576202ac1e501be0154045815f2eaa021404a809b014a269c245927d23f651fc14289aa8137022c0af805524fa01540e88095010a037c1e883f2812b022c0af8085012a147c06f8055013603dc07580bb01f103ae9d480ea81f302940af953101f2002c76b993081f35d541099433050a24a207bc0df072d02ee08094dc8137057c28f84692f5613ccc98409581be1b92042c08b2eaa057c28f8055084e157c04284bb06e2038c0a9809501f21b9cc98409581165d5404284bb01be109cbb8815f0abe025402a93710a3e1464a5681eb241e61f47dd408581be022cbaa815f084e157c02a804b0136039cb23958300de021407c824b24610216235844709be141c9ca94ad13e2021204dc44701be022cbaa815f084e157c04a851f0a3201540f5956513de03e426f93710f0627c4a56942101350256b0986e30976093c1b8408b81be01540458095017609ac26f84f509ee03dc88d98f30a365de41c540f780aa037c0e8808b0176141c1f983d1134e440c83391fb214e3eac530846b2a4d02ee04a808b01be111c13584df09ea13dc3ab851b06b90256045805503a2037c05d80f7012a152c2698397054a0a14c3e911b2a8a) (q (ReplayFast.packedGroup 6 0x2c3a382cc650af6133438288a9255e4c6462e486b8dee21ac266869d8af61a745c5829b161d1a76334869d11524abc98c892d97322c0a48bc0d72f7d21ae585829b170d1efea7d92188e975dec00882310f7e1d54ab8874b0f57231c658474b8eaa1a043a586ab2afa55c4435834902de23ec530883f0f564c2cc169441157d23ee63f8b6b053a2baa435c7552ae218923dfc86b196e21ac3df977b002208c438a88fb0cc210ecbe397e92b463354bec9269075a18eca6f48fb91f621ac6728c8516021136327816f14c210c4049844c90d7245c435491db272246e1b7929e922f23ec48d8cb106fa0d2448b491b82fa23ea48bc16f2c5a22a4957922d063d21ae47d8ce10cd221ac47ec2a1167d23eec198cbe8fcb198421d84af2f8e5fa4ad1892d19a919b613c8e048b5361f4b0483d0893f1c5433093ab2f8e5fa41dd83cd006e568c66a97d90c7642fa0fbc2a116950046118977b002207dc6358755284231a400485a90cda127c62f8c630df20f8c2bc93c70a6a31b224fcd0b19f6344c24f82168cdb50846348cff1a2e348c9ef8d0c8b531d5437195852c261ae447e452d8afa6274190d2b9115e0ae20fbc01103ee34146978d190cea1bdc2bf873911524abc48d8d2083ef004462f8c6503ee0a8458941f7802207dc1508b08802b193c36785f9002a16a20fbc4330cd64f9a008c2312ef607dc3aa9571064200442968ca3197e05bc5f9883f26160d24c028b7a8a5b324c008c755284255c4336852d0fca23ec0b78bf3086600445f9883f261620ec431816f122e2be410b8af0922f37445be48fb998232f49ef8caa8fcb327447d8c9b014e3282296c7552ae22b12190c755284255c437195c72b0a584cb55862b0c8e1ae41a1875106f223f40048c93197e05bc48b83210fc61f9429692b9155e37ba48bc25504b22b3247ec4fb154216823a0ce9b1b8636f459c8d49099a224a2fac5f92341132633a85f488db0f04264942283ef11b467283490e8219d40fb8cbe8e83365c6c58b2b06fa1d02236c46d193219ac662816f08662c040088aaf196d23de61c8e851bd9232661f8b4f1d0a3812453cc211b662cc47428daa90a34f74c1e446d8cd2229c23688510beb05bc219857d0be911b65918d831b1a095423648a7914e15fc95088a9255e245cc1948a78cd221ac64548858dde32ca0bec34906fa05f20fbc4330afa05bc0fb451185422c5a18bc6970a2108c618b823118dd17562bd92aa84630c5c118977b0baa1cd44539571110a07846534885aae20e243e597cd017a232425a84b30b2a166c44248c998a61ae435583890f9602f42458bef1bb213ea453c31715a122163408885013e21f475796b502fe03ec49a487d91920c9a43dd8fb143e0bb22eac3170ba9214e98a84691bb24e9240ace211c491a3e2458e8f035d17566758cc326520d240be8cb48ab3585cad386b90a0112360da961726c111b637795e0862f5dec118848d062e1564be6846c8ab30c5c34085590712314c3e586ed18d20d8c2ea8c6b042257a472045d598d202f43868ce119ea348c3258e410862225cb8b825184a20a522acc31708db20ac635431788da5fc425797cd062e15645bd957f197d156639a8009053e2dbc3a6913b2d9511b618b873508da55c42ac81e119350c5e1ab846b062e11b41c48c530f961bb42ac8cb31bee52ec44f8863195e0844658455998a61bb41c487cb06ae15642ea94bb113e225c43192d714c232fc1088cbc8bab1b3463e8c7f0baa219a2acc35719c2390444b92d71902298466043178d021c5c25797f1062e4e941f980b92e160eec1e38dd9006e1bec3e581a30352167caac84f528be285a236c559118e11b22acc3570ab252ec44b92d714c21896c208cbe8ab32dac12c837b0c4a31e2246c48d19ca1234638848d04625dec65b864b0ab25f346628c8502de13344ae94588ab31a3c5c0448d891a31ac1ab8559197d1e7e1bf8b68891b12346318aa50e0b19a49a48c64891b0d5c38286f706fa1232382c3570ab232aa352c6f70af613343cf469d8d3a62a45c2469d8dee4d2442945d5913e218c108c6670be260fc2ea821107be327a347c25906f6189414f8e0a8c4b0d5c266816f1d2a0c822fac34903ef20540fb89f68ab305bc21ac43506fa3a5443e927f063d145626686f72a5d1446351869d0d4a18942b4450586c60c221f0c7e3061d08c6453823107c231ba24fc85f255e654a1f0c3e119c511de1a4982c87c30f841c487cb196a325c23b8cdd042e217c9578aaf198511de48e8e0d014e38ca1f0ccb508ee0f845e28bad11ee029c5eb43e186f60f8223bc7cb06f22dfc1f0c34904b2330c64b84cd02de1412118c8a707c2318c658864b06ae231c1c487cb19665a7c44f8863191219ac657983f008a08c2236cddb2afe2eda118c8fd04610f861f0846d1a423384682995306c62b02236c64b06c6317ca6a8c6487c3229c1f08ce1192632fc1ab8ab687c30d5c1f086cd10ce227c44b886325ae11dc1c487cb093e085c236449f86ae1b344338897248a4b5c44e8843191605bc18f956708d9126e2f88cad0a12175223bc64b06ae2b14a6a984087c30d5c1f08aa288db32f4ca98c9087c34b5c12fccc132a6325212ec29f173908c62d5870d0c961b342f886f110ce227c44e8863108a210cc1f85d50d2660f4382823107c2) (ReplayFast.packedGroup 6 0x347c09084b30b2a4c5c621802d07fa087c0ff81ee84cb1a740df866b02da0db4be182af00165d24cab93210ce209942674671917221549ab466b833a5c521dbc36d2f862b4a12dd77b037e1a741db825b0d122834338866a84cb0a7c14d8265169119b65a78c3f1ab619b46e1425b86865dec34e81bf076e203c335825a8d1f0dfc5bd466b83724a3c2eb85a5099e483219ccb991631096ebbd869d037e19ac12d4265b19e0a6c59e425b8e32096c1e8807f0cfa0ce212dc25b04c919ae195830b1d5117660d89433064d147e5648bc116ca2f0c7428bbe891b231c5db43b7891a4a3c1db82652f3252143358b7316e2133ccb98ac306be469a267cb730af62dc2246d28f076e099424695a32e9e5de4a73868f0b3d1236bcc9485091a2dcc5b8997316d512362eb83430616133c2d281b9053617642bd89a306561d221dbc67d0e32096c03f928f091a18cc28f97990d46175c1bf962f0c1a16042d281b9076e1ea6b2f8ab28a3f1234321928f061619f438c825b00fe16bc1a1872706520cc4bcc85d70a3e2dcc5b8857b13464bac0e485990b36048c24492730bbe23145be451f861616940dc851e891b4a3c24697990cd61a8e5b98b710af6469c338c35b06be2b52335c5d706160dfcb1784cf0b0216944d5857b0cd5176614f8b3c8b030d6c1af8ae315c213be6238af6891b4a3c33e871904b601fc39387292f3212345b98b7116d639445bd448d8bae0d0c94785af0e320dfcc5488ad11561e2442184cf0b4a06e42468049016611f42c0829b0b3e15442a9806f09a2582427784f50e9258342bd8af7167a646c59f45a58d220a6c14f8ce105fe2b82246c31d091a069c43e45818e3219f42d7864508fa12142c081a303361de4bcd83408b03167ca7984d1864e0cac9b044cf853661045a44339a9ce568cba797790d1e1692132c661095e5f1cbf38dd92b46335212dc67d0cc212bcbec92652b4656220dfc69d037e4a3c088c11104af60ec5bd4111853e4dfa042c4af10a5005e0df869d0ce25dec0fb81bf0d3a57cc35d83871baa05b4b6586ed0f961cd423581e106ee4a3c19c808528fa005c0239459112e4b5c5b584311ce22dc2023d8411781005e1328017053e31fa00bc3630cae10c4a5d889f113a225c450880710c61f5442192d70f5253a4be785671ce21a6435184cf09a2160442081110ce654a412d8257002e011c02285d8822339c40888df084cb0d8c16587e5113a210c65e8cc10d9a60f465f4085895e0214028826483ef1a740df81f70ce34a3c568453d8b5619cca9441f790d61a740df928f0a7a07dc3528b708a7b175cc548b9b11521d9c33883630a7a299c5a5486b837e203e34e8689a51e2b4a0fbc2cd03ed19c6352866b853e32c20fbcbc1176656f494581f68a7b376c5a486f7173507de37b929903ed0b8e171853d0eb232d41859785230a15ec661453d85c633aa1c5d0b72fe50b8e3ac838b06c606fc34e853d0d4a2fac34e81bf0a7a1b642dc830b19660bfc17142cb85962fb229ec53d17d9175e37b88848a7b32ac65f86f70db20d8cc4a928f05990e2e3ac836306165e74171c37722b10b361bf8b7283ef1bdcc548b7a837f1a740df81f7196a0e1c3e5853d099a0b8c6d78e2f086615e43388ad10d06098c97182cd071511e6c6c847885c70e1c3e5853d099a33743338ad10d06098c971816d05c60a84597453d9c120a845a64479a62e1002171c4330af20b3441d856a8477351c98c41f7837e1a741c387cb05c6314c96c92e30dda0d0c0b681f7047611e465894cd112e4b5c44f884510c6192c64484330ace32bc24dc66b0bad11e647e8ce0847708eca66889725ae654c64984cd299a225c96b8e710c421594ca9889f10c6126c1508b28847714f467041f783ee11e459d41f78f9632fc1a181f70d9a219c44f88630476322a2ebc5f116ed044661988ff12220442171c1bf0d3a0b8c312453d8c9614f2171c70d070e1f2c17188c7176e362c6708def167a10cc1b194cd0b561964c5e42e385c6192c2eb86cd32d62b122ebc64b06c614f6a6a82a116590b8e67086cd19260b8cca944798542376a11dc217197906fe11d8ceb047632d40df823b32ce325a1c5c83b0d110da6089838a847706fc34e847906d208ec29e8b43054237d229ec53d32a64ae445097c306863904a7a8b5a8a7b2cc41508db088f306fc11d8bbd0bae15e4ca992b91142203c23c853c901f2d74392c3632999175e5d7829b166114f65f086cd130511e621987110cb2260c23c869910764af2260c4c10a790da60df85d7196e0da46108c5706c63be21b4c7251b620da454e45d7847606fa23cc9830d2e48920dfccc3037e3312166c3e3101e218c23c8aab0bad06fe64581bf112e484c1664569a5420ae46ee42cda54232aa165c2ff198108ee1b183090d4a32220dfc36329ea39045a441958cb25352088c2ff0ad21a7c353997124320b2c1668417047604443bb81bf01aa06523f2ce4129a51f0e2668579147e0ae21c5c53507151d2e33f82948e0b50cc92e8063311d1a763a5982f18d517560498f4e893f17e43e142318e96318c3a58c7104625dec008874b093e1f94382977b046200443a5849f0fca1bdc2ea8d2128da1a722eac669125a0a8437b8b0b0baa2c1a24fc2312ef61d2c008849f10d61c16342807f18ca15ec3828cf3250e)))) (q (q (ReplayFast.packedGroup 6 0x14462ba86f7038632fc2668c61108e507467043658dee65b4455884332de0d940e1851119010d96330996d115e1dac2ba829f0386192411d85830b2212743748669193a4f9c2168b6f25de507c643423b847632dc11d83650b0630d468c8ddb17720d6c16943658476160c334836518022f24617834929c622a439f436584760d9463142d5893a16444248847255e0b521b2c35b0cd208ec1558cab0ae205bc4fb431da8aa5cf2156c0e9175508ee0e1858306ca08ec1568c57181230545e48c3f06921284a7192d2855b0d9411d81c3063a0d94672836504760ab42b68cc4855b070c1ad8c850942164442494e3198908ee1b28e7f0386160cb09823b181230b444a8bc930d630fa11dc1c3055a10ec11d859286cb39fc2c783650cd9163e2ba81c32c26163c324836f0c322c1c3b48d111a1e3a14689468986de5aaa339d96f28ae507218ecd1d1a5e33e418e84a125f90ab60e182ad0c92370c6e994cb1b01163e0e186f70ce6300c5ff84cd0a6631842c74673838605f41be9439184919b60e1866d02fa30142888bfc8cdb30f42888c0c8b2734743248d1484770d6c0e182ab04764c742998649103a207c2b692451096164c24a887125c22f1a11dcdc304762ce2324d31d0a6652fa30cc35b02fa0df432486190d5222a43ff8b3286cb070c2ba83650a2231ac324c6f702fa0df45a489d50e7914462ba923732d90d962ba86f70a222c6467983651aad144662e817d0a21175e2eb8d350942362a2ebc49d29a1173625d919e8b77405c87d818d1e9115fe299893a8ad7127441a45698b0615a424b8d708ad312ec8fb451f8ada0b2a0dfd77b0d3a06fc1c387552d95127e29c9200871719cc2e6436586ca0954155816f0fbe0c8a1b4c6cd2bd90c7690992d7177633e2168d4e70fca0a1215ed145230a3eb416e9068847709540b783232622593a0ffcdcf1285071632485ba802b1a740df804703fe0d0c9f180152c264a0c3158633038a08ec16882a119c2203c15e82b9115622a43ea92af063a353461a8de926320bfc3538e6e857b369c60e81f505fe460cb019126847708ec1508ce11c0630f417f829b03ea147c1c197ad0616444a11dcadf16962c9459d8af716920bfc36e85f90afe37320e2c369038a08ec2b584cd0af20af467288931aee3a1460a423b914e36c20e2cb3116862d7457b8b5b163e13342bc823b03890da670788c91c150c7633a997318fd0b461688af10cea65cc57542d196562c8c7288b14857b359c4498e26802b06fc02393e3068607fc1b482d1057a005418e86750afa627495c88af0bae1ce218ec31d1b16363460c8e851b0d0c7626586f70af6318440e831d02260a8460e431dafe60a846704015857a4f8cbbe831d086615f4b8488ad11521e24957838b1856309c614801518450e2e2b184cd28da36ec32a8db6863b35f46bf8c171af60bfc3eb42bda7c62bdc18e838b086619d42be93e7167a2cfc15e8adc87172cac596849f16450c76a8f8b21166e2b6c33a857d05fe21e42fc8b3485a34f8c1c58c9d05a20a8418e446d85fe61fa168cc9d1b2a366460d8d8303ea547c17f81132f721f4c168438b95be2d2c5928b3316761b7c377853505fe15fca3a856886d306fc0ff804727c633141b4846d071615ae6fa88f71bf10e2e2b599531072207c421838b0cda316c62586f30a6a578a336c1132fe633a22b5cdd31bae30b47428dca86d30da4598421f8cda087c6d58c211a822cc413c8d8086d310cca818b4316722d74573857906d10e2e1c58ce088db36cc6108d910fb2360218ecce1187a376c37785352a42486210fd4ef0e82378410f831d0af2224c642431dacee30e210fca9515ce2d0c58f8af70226126423640478d3a06fc0ff8047043e05b4bcc82650336067418e93c30d6658a4399431d86160c748bf839f091b0e648c8431d8d46203a132c30b091a0e0c2f2421fafee087c0dc962f24760de4bcc85810bae169413291a6843f5fdc18597991172203c14f8264808f06fcbbd869d03fe5e6418e859b043e5c340cd81b90e521c9c198832b02da0d0c18585d70b4a011c9778295051e1d2c33293152c2a1c04bc18a1b0c16131c344868b11524abc8bf83990596249c69d856a8d13203c15087c2808f1a8c023421f8e521c9c1a1859b0392072c0dc8719043e539cb708021087e175c09f845f012a0eec1bc8383006e5ac43328515a52e22c43b69839074e1a24670421f8b3207240dc8719043e373c091893d123249ccc1c86ed0b4a2dea10fd2eb0616087cbda431d8d3a07fcbcc851506391f0e5798aed15e21f0c57e480f901e15f42bd8d8a901f365c2bf8dda8a2b0e0c335431d863a12360b686a3008e0dfc14d8b491656145459e404784ca011c246892917511a8e14f8ac5118e61045d2826508660ae42668836863b1a741a1983919c21a8cad1830b0d125edca19831c8fcb0284caa80a28d131bbc34446a38dde0c2cbe88689874a0bfc2d28b5e843f087c49b467181aa0374794466b8616179225acfef218e063479543b7afbe1762132cba10af615f45cf421f881615f416541ff837e1a74bbd825b00160db4157974932ae07fcc6b94d9293a5aac0d4819d1ade4c8425a982510aa21ea0ffd77b0d3a06fc12d83b7055e0db4005974932ae59440b981750cd60994b8a9443156606a419b8c3b1ade) (q (ReplayFast.packedGroup 6 0x1b1c6ea819b075e3adc0f0821f972a2ec424c8b9c802f0c2c00086fd0ea618d43e58717002e1d54b1890fd0c26087c39385b904760664992868b2f6a0b2c17f8ce118da05bc301423b8f961bf4c42823b2a35087e87e80012c620c2c37e825f033250cc34594f9043d097e37e87cb310a05a42af81eb04771bf43a986350e2e134cb5485291e7a05a420e868c802f0c2c1a783731371005626995fd09f9000600b823b002a000429b869c802f005c000c001047600540fc8bf48477097c17d80010dba0b8c1a48015074e0d7c33c823b15b90e9e6038c0118062ff47598c0485f70054171834900020bec1c38be285f71b742c183b700020b8c1a19763127255d454191bb072645e2171c2e304bf1b7400081c304be2faa171c2fb0dba160caba8a83038600041718beb059615b4288920085f7005436e8583076e0becaba87290e4e00041d386e9137e1b642b443a78b0655d454189390c3245e428f8bea85f71b740e1800105f60e9c36e858300022a0caba81c305c62fac165856d234a144629c8c130a2233821d3c3b70dba070c2c180010ce65d8c54195750c320e9c0ad81a10aea075a1d3c3a717d50bee17d8bea8d5342347fd81871e691a2e072981f03ae056c0db467995c22b7456c94cb15bd19ce2c1976312721a2a2ebc40b183d087e30783991379011e0c38ff88003005410f804706160004b0985d70d3a4e0c355987a8baf160c0fc86a880030054023830b0002005c0e181f90bae392c67045d78b0655c4a10819d033658c4b658229140a041c5ac40478bae1b740e1830b218e070c12f80468baf1b742c18001043e005438b8a83033a066c0e796310f96175c1db86610e7a0cc433c93c90452498c339873922fd1cf61b785d68e733adc5ac46e9b2b606743e59631039e4b6cabb84fd18a61d4c11483d30c760dbc0ba820f03de25822ebc00128321b742c18a832aea087c1ad83b72ec6373c37485d7074e011a374d1551fd20e9c0898c9a876f4c0436e4001843e005418580010dbe160c0fc83b713520dccb0986a98aaa1ce21dbc01500021b7c1db86a88dbf26a434e43b7802a0004185821f0b0607e4aba83b70dd20e1c36f473999c252f4a0046e983f2269436fcce106e60bfcb0994bd22f90ede0fc835b1bca3382000c30b06b6005436e81c300021b7c4df83b68dbf430c17d80468bb306ccc0f85d88dbb0054bbd8755002d000600a86dd070e0dbc36e8015070e0e242c195750616087c1ad93012ec61b7c2358001008e454a36fc35b0ce645548a88b59053e52f236ec58306161b6436e80e503ae056c04a46dda5d65ed428f80468ad31c5c9be95770ad25a8c3a981b70c72607c91e46d9a8660584ba281b68d53070ca78467385fe338402382cb29963252324cff3210a061c79645d783860bfc02386491949171ebda83990d8116e60b093be8aeb03a4924894d0b0a45441cc918c8ad3056cad34265958a2ea210fc015043e0994bbd869d0eaa14de1c3987b0ea21aac315872a891b355c24b8d9688730bfc8bd43a185fe3292132c3a104ca070c2c184bb0bae43cc541804722e10e861328583038610e454182e305fe0b2c69e83a1192910e60e1825e84cb070c1858265008e0b8e2c190c72aea0c748bf91790b0a45c2132c01503860b8a000c30b04ca068c0d083a722aa46947c693e50002414a1d3c30b0ada0b2c8a8850b2081099618582650ada12348aa426586160b2c8a4826522a10bee18590d50a3e430a171c23b08d6160c12f957505c660ac1c480bd318a1bec0eb90fd28aa5ab2171c30b05c6068c0d083a722fe41949008fa727ca000617e82fb0a6e033c00043a7861615b416591790a16412a171c30b13ca15b4165915d22f2099629c984d1785097e18590ff0a3e431a11dc387251e0c2c4f2856d0c49087e00b81c3043e08ec2c184bb04be377c2eb85c71b1d097e21c85691b3636bc2888d3e8477005c2c1821f097608ec2eb876123f5096e3ed973c8477005ca3b889725ae2274421821f2436097a10fc0170b060054350838915a2005400b85830d420e1c1b9837908d6070c1ad947711461db41d382fd21a606740d181a121163e2cb739050808f0bfc6594015808e2fec0238cb7002a0b8c023821f0ada3844a3b889d1086486c707421f802a0b8c0e18047043e51dc450876b283a33a210fc047002a33aa023c015008e087c5fc86a517d9087e5f58047802a0b8c02385710aea32aa023c01506ee0d6c171821f047651dc36c889725ae011c6558af1109e0a6c0b697f716e1011e2dc80468477005465a801505c6070c37b867319cd087e1ad821f28ee225c90992450c4631943528c62843f330c65a817d18dd011ea8a8cbe802b08ec0238015253e5aac12d8769043e08ec118825b008e005491f94d7033a09920e7c059039d1a8e0c390168d171554868466d86fe2d7a30cc5831272155490042d386920b4a2c9c6ef05fe0aac1be95d70ef90d966ac817d19e908ee11d8bfb0476339411d8cb70476070c1b28cc5190a14462b684a11c910d9611d81c30b060d942b686490dd232a21b2ccc504770d945f5851106ca61a4cb688af0ed619a42c18365179208ec0e18bed299665cca0e8c130cc229ac60f458f8cc229aa1b2c36519620d942c785711955163e11d8365053e2dc40e18cab05aa4a3c644436586ca) (ReplayFast.packedGroup 6 0xc9c2ba8ab284bb00042cf8549049e0c2ca79825c8767146c9a3424f8002167c2a494f30766093c18597b6849f0e9412743b3861617940d487e7034e093c2b485450765155e02187ad0f621e6c4ec8774876700042cf854929e6155cb178fb30a0e5de4b6383b32e92226c53e87b9206e58847f080432e4263ac20a956a8a8b15d42f2403d8a8a00f2127c66b0b920c2c000859f0a9253cc3b897b7049e12da2ebc40b0afa5e72127c13903565534245824f0817102c64a45c98b860c2cc8b45c38cd615d6195836e8ad300543ac4557b24e41422a2c46f08e63e72127c24f1c51097e071825e8a7f01ec04e97792ec651221d9c3b3041a0194011809c8a6f2e8c4bb814b1f610ede3819706867b0edc19e91f308224742288c9630bc23b62281d49904550ede20983b688b308ac114802300ca030a1fad3792482170c0164061a5ba018212fc48104bd0ede206841523a90d3e3cc927925190cf6207841723a5063e0c7833d0b12161478781931fad0cf63f5858b23350cd62ab8ccc866711cc04442e3a3622b92059c0b32162333a162c0150ebd02ce7fb80b321e509861be879e83cb1774343418d83ca205a059c18d1e61005e08983a0802b0004c3b86fd002e0054b6c95f3016609843aa830b2ef6070c86382cb058a069c0d4958720623dc4b07822b05ba42f2162d07102de301414f8b6084c3000405998770e6a098416240b380021bf400a95f3002e0b8c3aa80b306de1bf4030830b06b614dc8a940b385c61d5400086fd002a57ccb6c80170e2e134c3718b8f0166069c79e852914b23a84b1d40b38dc6000426986fd0e2e0ccca1996a90a5206bc54f8f79016602e42408f5d2c750cce269830b259e1dfcbdb805505fe3382171c0010dfa0054af9873506e60d6c3b083b704c3000400a86fd2be60dccb6c801703d650cc0d3877e822b17c42fc8bcc802b098400a80170eaa5dec0e1830b218e43fc2eb856f0595005600a82610e6a1d345f4401584c2000437e871709a6005437182e328665aa42948a9f188a045476842e3802a1b8c3aa800109a6098437e8717066a0e1c27f8dc90a060b8c1994335802a1b8c00086fd09a6005c3a985110c6a14fa00ac00109a6005c37e81eb28661d842a49867002a167c27e87cb07ea24d40d38459064d098600b80010dfa0cf43aa833500c209842a28387034e0dbc559807b069e5124b634545802e19aa130c0010dfa0cd4030833d06161d5400b82608a6f0d6c1d082ff0226332c0e18fce866b0cf400b80010dfa1c5c26986e3066a50cc2949609153e06bcc0f963a866b0cf4371800109a61d5400b86fd14b250f429b83350a7f1bf45c787170ea618ac79e853f0e6514de18582618ee20984bdb451180021bf42ec433d802e0cf428881a70cd5147e20987768a230cf4a1980170a220e1c50b4511802e000437e81b3303e0c9a19ec76100021bf439a81eb067a0e1c1b9835b076f078418583a122a50d3e37e995f0a510186094812729e6018219ec30b002e0004c3b86fd03621c140da981f04bb4d841cc84b48477104c2a2401780021bf400b96d92be6068c0d0823b04ba1d5417d834f12de14a4358833c874f61a4c25434f85f6134c294860d05c701545fa425d8476000400b96d903420b8a11dc001002e5b640ce81a103461bf4af9823b0eaa09744b785290d620bec19ec36f0e650bee330831d1add09763aa830b0dfa1c5c26986e30a523aecab18e651ade16e412e873284bf106c2614017802e000437e825f070e068417d8755067a25bc29486b106de1ccc3308bf7109a2fa219ec2fb0eaa43f4000825f034206741c380170dfa1c5c26986e32d52216429483fb02d216bc9df85030f5e0ccc02a8c3d183a15bc62043338dc65d8cb17911485f7097c0d0801700020b8ec3b86fd0e6a07ac162425f8616005c00086fd0f96097c3aa963121fa0b8c6e7896f310a06640cf93250d160bea17ec3490fb90b8e12f80010f961d54b18987704521bf43a986350c56005c38b84d30dc616e4171819f0c1a4b3c02a8eb716cd0b8e38b86fd0ea618d437185b909a643dc281425f80021f2c00b98770e6a097c162c2e305890bee97597b504da175a171c74d053e30a2162c74d16c5097e37e81eb28661d842cc8014802f005c1c381a303420c2c11d82c51b9e0dbc3aa835b22a60b2c1d0811304be3fea162c017070e06740d181a104761d5487e800106161bf438b84d30dc65aa429488592ac60fec2d785b9058a097602a825c858b0d6c35482610c1d08ee185800130ee1bf41b9835b03d6373c8288ff91f16454c88b82dd0f3244c20f5d2dd0ec1005e00086fd0616005c11d875503d60664a19868b25d65ed4130c2cb04bf0bfc665856f1929097667082ff2f6907ae00087cb2c6243f4c3b86fd0ea618d438b988502d23aec9ae95630abe5afc0f5868d2d521ed487b826114365c9c86582c5221a2e5c17f833906b63c94224914a8477005c18580010dfa1d4c31a863b0c561f2cc3b87170e6a62b42c1859b0b32072c11d81992866067c3bc8341067a005411586b30d8e49bc17b97030b925f2c0f0825f00da08b41fd80251eba4bac77697b5020a4d4c085826d081a010406882fd04ba4cea12fcf011d6e087c199423b8dfa62b42cc859b06161d4c31c862b0f9661dc39a92dd310a149c29494a924d2))) (q (ReplayFast.packedGroup 6 0x1cbc1b783710a2a4e0ca7342ddac26539c37285810c9109aeb1887152866373c0b085a50dc6048c0d18455004e09ac11384c084030054754847b0352069c00a8001040261dca10837106de0bf416e4201802a080223dc4b7002a00042e1847b101a0dc429b45c3802a12dc1d083d08b1f04dc2c7447b802a11ec0c789b48b6b3fcc796904f01963e222d2d95b0db1163e07c872a8b030b2c554856f0815005e8c2801720410806bbd81c3220a0804866453786de0bf41d08a068a57433484281831e5903ae3ab818f01d5140e28191828a2b0054372818f0c9114462b8920c896f0ddc25b45038bae4832260c2bd0bae460a25bc2e3002a46aa231c41308c503ae07590cc85bb415c7c89159235a0b74205913308ea52a48cc447ba6c64332176c2ed12ce3c5c0c98fde88c7052472744558b5e1bfc2dc443f9a4215f468243f5845208ac03494a087db5b1cbd794491bf90fa6833914323060b747d543a18fca584c1d043c989a657ec27d990b0a4d0e86094812700c65b921c9c3ab080a1fe41f4434f81f25182196c5f31ed5087610e9082849f454c841818b1e550806bce85770815063e165979d0ae22aa20a6c2610f6e2e02059c4d30a5502260a6853680c3063c0594015802a000412780892866373c030875f09a6166407c85d90a4d018600a875f049e08041bc8015011250cc0008dcf0b32149c03086ff09a603e427d82f70dda0d0c0dc836f251e5e64a42851484030d0c04494330002093c2cc852700c21bfc6e784d301f213ec17b995b036e02f4376859b0b06137c0dc80152f3208048df91b5212241648dd8321882659c2100c5a530761a3a0f2c527009e5112044c01501121d7a0cbc4692f96568cbec418986765bbca3c40f98d561ac429440dd81a211cca8840479e66011c84540898112093c00a87592c5e000471b85990b360c2c06e96210a4e06640cf848b03ca454c7f7818921050376044824f002a1d64b1780011c6e16642cd80f90c16065c19980dd07e64b0c1fb88bf27d6149cace848a832f093c185808922a63fbc0c4819321065c3479540f9861658bc00080f9295a065c199915323023514a614197861658bc4fc97a72f3a0e4c2c040f986160374199915322e23fbc8bf918103126604841847303363e1206ec30b2f4e175c80c8e53240102e680d920309ca4762044c24f0b32000406e8527009e08042cd830b01f20fb4a75822d01125ed423595a3069d022612785990002037429380f907ee00543ac8e370e521c9c100859b0b060ccc0cb97e9020a5e84b6f860b26a60cf4000852707e211ac027836f0112068c05c877907e902261b781b702160e0c1d38e57022602247e24197800200543ac8e37066603e406e82012b46093c16584cb002a1d640e581b9036e02341a1836f01460e0cbe383bb074e044c0cb94c4843b409c7b482dd20f503e60008583049e166c2cc8201002a1d6471b80dd01f2000428385830392072c293830b209645c48418fef22f2010c74e886f01ea00c4209966f0f365e9cc07822d2ea103e600a80010a0e0b2cbce840b0bae0ccc8fb901924024194c4e80ef08260c8441640dd8002093c00a87590e4e080445a85990b36012c0cf80dd09163994291961d043a0dbc07c832d26be490210ec04b049e166c0cf80dd091600041f694eb045a11ac18582010b3208741a7d17121063fbc8bc8f8500620544209804101a251c210ec001049e22d42cd819f01ba399400a87590e4e122cb0e83f7034208040e585990b060872199c3a117d1087600a979d0eb211ac1b780a301f2163c223822b1d6e087484891b51f2646ec2098088843b0d3c33640dd8616080400a80dd25d6175cbda41e58816175c67b40dd849e00040d0819f002a1d6471b8729040222d40e581c90b32166c2c1836f013a509c0518025087e0d04223845f0d8a49bc20c8455301e0bdc1ec867f03ca08b42da830b01ba175c8b8908323023e1420a833281bb47dc90588c501ba2e943034201849e00543ac859900020664293820107da0fc42cd819b1ade11ecbf4946507aa0fdc393973f009e53ac0ce858306de05cc0ba802d0002149cb93822d043a0c2c19e80010a0e0f241cc8e8b238213b419c434f85fe2df210fc6ef0dea336a100c24f002a1d64394872703320004c84847b0b32149c0cd819d116a072c0e4859b06de05cc19881750402087c127859b00020c2c00a85990a4e160c283828f069e144481b833d06160f2416584b72f390f26bd3904b0ce245e40218462858b0b2cbce84c10815087e0009909043e5e62100c04f2dbe10641d6980f05ee0f641e486090401087e000852708d2087c28194a900565cac2f1421f86160ebc75b82c5043e0b34bd384b7881615f44f2447bae1a093a162cf9322ba416416e9134849f0b142e1824f07721dfca1984b6849f093c2ca80010b8600542e4943300c259940d881af0a4e1ad437f80e3083612043ac921f08f6242425f872908ce0a3405545c9849e16542e18015064e039c2e445d78bae0b2a2e4c771064e0c2cbdb82cb2f3a15f4205985f0145170e00a875f049e005400085950b861724a19965f24ba149c269895b0bb31d6427d962f2e9226b22e4c24f0b865ebc559420184025c022b4ccef06fa06322a2cf49030643ea12ec6612ef1093e16280010b3e093c2a494f304ba) (q (ReplayFast.packedGroup 6 0x199cc6944238e9a3292208c1e1138d02860518065014102be1be897e8143269c05080a3051e008c05742fb94e6126453f42dd8cd219d44dd4277868a164a0cbc4af032d096e1a58434846b160c21740df87e6037a03cc59500f1005617c801480730d2c01c420d868a150a105c2fd127d079e9d48444838f0cc413b4177920a56aa0b5c14b296d02ee2048e8680f3109c21140578cbe529a01fc579278d00de36d9398802700dc01f96591da2004c2d685b32c62558c10482fa806f00fc00980370776015cc9a93430bc1015e35e893d007e004c01b96591da217840bb8e45017611249a18ec0807f00dc1dd863d0c5a16bc2d896591da2015c01f92f504b6178a02bc0130b323b5201fc037002600fc722807900ae02ee35e893d00265d9c7368dcf006e0eec2d6820b03163aac75282eb2cc6485c6b240799d921af449e8013006e3964272860300af1124a098ec0807f1af449e801302ee1782009ce7b00f2004c35e816b0afe24f463385070a6e013c22d804b00ae013401f8037006a398c74b8eb91da2051c11a83ab0ba602ec3b2416b80f2016c02f801314b2157c0e3407983ce004c01b8035077639ec06c816b09be29640b282dd1da210441068447326a151c21393f101ce3a84283806f1cda08b403c8e630086051c9d9808a80f3141c01b940b11e63b3c75c80792d4a11d4726420d841a5d3c0f3816b14b20b7476882fb1c2e58fa17dc0370776485c2e442dd8b5a16bcb2b416b9cf603640f380130aaa5124a37850702d601bc213820d80261704bbd416b806e4b247688411006a050c0b2816b02be396474f8e6301de090472741ed93660f044f541e780265dec73d8ec90b0e3b3a0e3d4070a6e013c026804b0b5e3b4474b8eb91cba14fa009c1c703ce004c2ca86bd127a1adc36185f30bc1004e0e38037077664d42d785ad0d5e182c31687330d8616c47608ecf1da207b42248e45134e3934732847305ba485c009820d32490b762d685af1b4a36a42f88da6838f175c0e385951da907b62d785ad09da358c66f8d68838f00dc1dd99350bae160c2d785b11cf63b0406c86071da2168c16e9979083a502c1fd85070a92398c2358e65028e155c0e389a703da643c17d4557828e00dc20680d90b5a16bc3d985570ffa17f425442dd9d9e18f431a8eb909123b042378ed1006e0eecc9a85310b0616b42d7881505ba13b43048d45078236a46568da48c131524004875885bb00dc1d585ad19c20b742f78da68c0f16b42d7842b27a258f2301c5ad0b5e350a2f9c5e331e2241a2f1cecf0b5e16b43058ed11d921adc36185251d72142462745d79daa16bc2d6860b1da21af449e85d732fe1d622f0c5af0b5a182c35e893d006e3b247688e5909ca175a2efc5ef2779175e2d685af1a8a175a2ecc19f28fd175e2d685af1b8917262d692bb15ed08362d685b305d608322e1c9c313d20f044d845c19d9e3b042c48e7a8b6b272c17945a5800207322c7c05f00b213122c0c25d0e6515fe00f805b024915d62ef870084c309845c0453f8ba6244a29bc05f254d07b673d81ed1cd9088e3cc926d044514561ba81fd055e1f24ca044ad886212b20a2d4e10289140e27882e68983060c79144b78afe267a23dcf490d4642821f4c22907d1115600083bc87eb1aec2e043ed83a6284a1f3c6ef1c390ef64af8a30865b294429c8a4485f7590c73d42edacbe61f216ec40707ce506c25442bdac260af2163d4bd2ef50b161639156857b1b8c9f193ec855b0154004426b80d6549212dd26907f50806b4d9295041d07063818ce0837b4dec1a040eba8f205d401640cb850609fc196400186160002039c1c1037a4ed200bc6612fd100564368fbc800312dc00a80010a0e01cc06581c901d6373c100816d033206740cd970d328e460c00b846b05b1005e2eb979d002e0b143778bf68403032c0008015096e01cc0e480eb1b9e08044a196e129ce00949c186612f8e1b845a042018002005425b8073019607240758dcf1286032c0008015096e539c48e83710a0503aeb0986e31c6e4e442a481230b3a59749f740cb819600540008073320e597cc3e97af0b45032e00a85c3050901ce0758015000201cc9c2846b0a0e08040cc995b03365c34065818f0b69032e8108fad20d2032c7a8420181d6073c87e9631002a00040399385096e08046e7896f0a2a568c40982fb0b1d0806000807301d658c400a9385096e1c54b0986e329ce1454a1981610b4a115409181a3004e089c15e818f230503ae00a800100e64e1423d82012cbe096c07597af07da631c5a8425b896e005400081a70aea0bb4bbc853f01f24e1a100c47b002a00040399385096e584cbbc80eb09a61c54a19960924ba03ec6df85270a5201a402d83f10d761adc10083bd036a63040bf802d090e12141fa82670c8a07bc32e820e8403018c0359613035215d44db84c51add01ce10082dd0332000412d80152e1a066c0b684b704d606e428384c1055a01ca260caa905960ccc2c08017273a2fda12dc0150002080416e819d328e5c340cd819902da12dc13585072c26096c2608073a30a3fcc8278f891e5a45dc437847300e60344c5844c195525e742c082c523fa1bbc69e42dd8002005425b820104d6073c87e963105ba651c28a80e5102604dc04a42dd8402005425b800104d60b744b781a101f2) (ReplayFast.packedGroup 6 0x15242d481cd00ca038444d820f1ade0bec2d7800914d90bee8908e2d163105f60d485490b061a740c29613272205ec0be974f0146226c1cb8a992caa429a0bec1a90a92160c34e817b0dc6061439596132722154c0be82fb07a2165c0e680e1113635bc1a985d514d90d4e00491210a2e116a17dc5830d3a0bec5a48009169d05f60d485490b061a740c2817d062f282c17dc17b214e05bc500417d835215242c1869d030a584c2ea8a6514c605f452b426182de429a0d4c549035206ee004899083531b8c0c2872f2c264e442a4853104c206ec1b6899105f60c5c5f2857b03510c5e66997b285f733844e98951136627ac4ef899d04aa20c20ddc531030a4e442a481bb04c2264c4c88669062e0bec9a4857b1156334c421921912e90bee4a4897105f6273a18bc94b12e6276c17dc1f50be909864fa82a112a908c65f289dc83775b5c4cb4185830a26441508185128106a61508948830b1d542a48583030a06a4000823106da5f0c31241a9948e06163aa85490b0606ec22e8bdd0a9216542cc8755035206ec2c1845d030a198413085170ee213d422f842d30f233841da817d2ca2296a0c2c53105f615ec3a48771030a13d43f2965105d60c5cc3a8a6d06ca334c53443178af665cc334965521450bee55a8a7315720bec2d7831706a628ec17f830b2fa10d4eb288a19089a297a18bca7308621b8cad1848b1ade1ccc1a183752ca20d4cad9831714bd0dd6371837485f71b8c3a48185124a428c8fb87292b660beca21837509150ed62a485990eaa06a40dd858308ba1bcc26685950a62198413085170ee213d422f842d076a28ec9fc9218876b1bcc29898790b5a1efc51b41bb83521d542cc85950dc615242c183cd02f606ec12e85812ef25b1ca21945104c2541c28b89a28377160c2a485950b321d540d483cd02da13342a885530a6206ec1da85af0af609845398ab914765f3c37993cb243106ee9aa92a902f64afca21836d2e2a18ac330919d15660de41eb80fb0376145c17d91a713ae29b45378c4714d10f360008231257e510c1b697150cc2097455997c306f213d45698bb50af6469c4eb8339173213ba0d4c7550dc615242c181a9079a160422b800106da08c222bc25d151e2a340bd90472d82510c8769779141228d41e98e8515150f363aa85490b0611741e641a98eaa16642ca85530a92160c22b81a91042117600096510461115e2989357076a13d423489d71a9e35345318d5319a608c495f8d4a83531d542ca85490b060f34000823128865c541c1862b0c6206a424788c7101e2b4a1e6c54910410ed63a4925d26ad0dd603f87e50cfa0ed21a9d44300fe286452f8a730cca0d4a130c549095e1eecad1837480a30144b0984af3226255c2c18197095e644c2ce93bb0aa649641ba4197837e07da028c261095e115c269854930be2afc4ab8197079a0394028970d2b4618dc22e848b000219b4291860d05422e2a336c1b70eb2510c1c643cd88ae1524c2f834f032e0f3455884af08765fa400b93151ade122407081cd0d6e1d621a7c161069d18de05481cd069f056c1a7445788ae2dfc13093ab2f8e1d541dd866d171618dc5c8466d8cc212bc3dd944312ae568c00083748c6f2e1c5c2857b17124bec5c644578e361d6422b8583078f06fc4ab4375a75612bc21d9275091e35bc93486370c7619b4be54115822a337c5e985f917a9098622b8315095e160c13087150f76584c37197630eaa255c000869d2b461524c2f8d5509160e340e582db0c060252130cabf06ea09845b9437586aa25a2130c4af078e0144130411597a204545e7426188ae0c542c182610d3a255a130c3c7062a1524c2f970d071a09841ba8e5b12ad0f1e22b8315095e10ecbf48469262a35bc1e683c709121adc4ab84af0b061a742a487590b391ade2c186b70346167c2a481bf0012259235bc7cb2db20ff222bc9fb054228aa228c45708a2174a359c50d0a1645ba040c08105251abe12292fe8d471a8c54646a993ea27444e18dad13b91a8e2bd8a98807f0f8c01f45afae3616bc28bd71b0a2e15ec53a468f80165dba06fc4db0442037a346c37d18c91a2e1b694668d0f0db4bae87692716536233cc0812e6119ce26998668b5f145c53b428da7120a34322420191521d9c2d7401380260802281c0130a050ece00983b28b73004c2dc455980261562338c013277d114e00984528c83004c32040ab802602aa336c013217d1976009980c8c93004cb6646458026594a31ec013319518d600995188c5b004ca0f4619802650f2307c01325c913c600984f08c1b004c9f4460980265ac223ec01308f9181e009955285cf004c1734603802658722fec013296117ce00995a48bc7004ca6f45e18026222a2ebc01324e5174e00986448b93004c36445c182da0c622d9c863108a126e378849a8b634ae445085af86c65334ade8ce08b5b338415c8a7a837b002c15781bc8b270d5c38f4445948e1114ade889724266334522455786fe255a2a3c6810f965f5c6ec86432bb10f2e1e582088a8729142bd8a4685f70bec55a4417882e3a9a075d61101d506eead781ba8a7f34bc9598d048a6f54249e6449990a21262276c5f914951266378842e88eb322caf28cbc88b705ec22d8d27266a427a22dcd5b09323672222c6a51519096e0b7825a886b26242bd8986885f))))) (q (q (q (ReplayFast.packedGroup 6 0x481c55d91ec80f3168402c801504221cac61d807884df0e14137421180b6017c10843398ca6189a14cc04f009621d2143c149092d09be14c8ec30c1d0846699855a83f715241ce41e98cea1fda0c2c4330d361a9c2b7818483c715bc95e415faaee518427e85250dce26b201ec03d19ed054e3aa9420816b07eca56842b2586091c37f867d0f8a078c6df815f00de054c2459775016a2a5a0a9c1e31b7e057ca5697530dfe19f43e2842b2586091c03784b1107a52acad481530dce110422185c90be614f401682b511d9078ea5684d32ea6134c26d86b1295a4b0c37f867d0f8a07a424494891ada18c496581e30b9e602a0f4c6bf0d6252b4961867d3016515421d865f0926174c14381e883f752b421592c3048e1bfc33e87c5320a4e942a794ab18864ee40378489091635b431880b5152e1e6435885ce82230c74abc40a184de6114340811130ee0e24c1586fb04de00240fd8713068e1bb419c864f042232bc4c78539078e028463e80931e910f1e088982b0df661dc34080510e2e02f4485843b0cc231ec2298dd908cd0ce6340811130ee0e24c1586fb04de01440fd87130dda02f457c82110c9a10945758c7b1bb25c9a0fdc05102220e2419c81fb078d0ce64c9833918d90f1e4a08ae90673268400041fb84de193c088826f00a20ce4c3b800930561bec37683890d0207ecc0d8c6518d21c4410843478222014419c9877037e262a137c11104de014419c8cc884df044405e987704a20144c0d8ce1196231ac65f856d04de31fc63d8afb07be26441a3951d29c6209a137c5390ada219441c92d71052211c2c6951c84a300044c841fb86160004bbd898912d6261c4c9856d0a7210e2055c661015507e619381ebb09e2642028c05103d655c4c3b87610b0606fc4c841eb80a2338c0dd805118d601440f5837b04b232fc67086cd263e26420f5cb7b00a309bc211829f16ea108c0fc868104a207ec14f84770696192c0288437078e1bf4973854909a607acc8298670342167c4d6849527de1b2c433889f108a18da1e3c29f078d18de08a86930cce2de221bd6d9078d108e0fd864b04a21c4cab88389086e1d820fcc29f03f20e2421141f9853e07e223bc29f08ee18dc0fcc7350c7a07e49c283c68c7b1d345b746378d0255c41c4982b017a18a43e58761052a1aacbf897a12a8d11de3739839071202f431493c92582628a21bd6d90b0606fcb5186ed0f961a044c98211131d108e39a96cb0e9a5a8c37681fb0c9609443898681084610dc1088b6e886f2dbcbfe8ca083f707ec23b81f9086d11de3b081fb0b0610de0df899483f71a04c3b95f103f618f421b82bb194e5e1431b84d3053e619c5ef83df0da6126221bc68108ee57c40fd863d2db210dc653990509a6619c1ef89ad09f61b2c0058c592f0a1264628463d8a92329a29ec00b28be17221f9c049009e0fcc63d858e88ef1a04973873508ee1d843a6863688ef0944c3b8b7f04b21a049738cc30ec207ec6538995275611dc64187e30c9a14f231bccdd320a329a21bc6812fb2068cc2f425184a209be2c1826e84a306ec128864b0e1a1a0421b8c690c6e0e24c1598770dda06fc108899c8c6f06ec415443783761cd437d942118a61d843a6897f032e641414f8b8284a306ec6374211817a0944108430d8cbe5e32108c5ab0cce17c4108885f10c20c3443b842d086d151e07d863c837718dc332977b03760004af986b90d561a041c396cb0f964a9439a85990a8e195a332c1bb070e19aa32bc74d130918de1c38636837757cc35c86ab0d020e1cb6587cb254a1cd43b08583037e06ec32b89c10a8f5b2c2cd84fb09fe151c6ec845b091506ee34092a5070e5b2c3b08583037e06ea32bc3870f964a3c32b94690bc9195e1c396cb0ec24a3c34092a50b0606fc4ab95f30d721aac39a874d0bca5f944c284ff05c244c413f918e8c6f160c3504627899610c49fd45f5947200044bc45d58892245a07cc52701f2134cc8693ee8b5b146c32045818dfa5612165c2cb244d15ee1de97d08ac7070c5244517a58652b444d8fda89df51340a086fd0be50bc632b896c8277056c0d0947f02760acc17844b38d56232a098d66d02611286209958a892f08cc727448d8826055c3b94471ab42544222fc2db0b91117628585852d250b3615d800083ab056c0ea4241859a331208ec2410239040608081992899116e07d819b29b5115e22b8f8722e611c48b7445788ae3e042378f8288af11cc8b4444d8d6641221f0c0150eaa48ac2d0859d0d7255dc0b084b3024600a415e41e98cfa4b0c2e992c103d10c960b78dff2b7e1a7c35392b92eb6189c3108324879b1b7c17d43b58b364d0a0a2c14510dd0da61b48e06873b012c9b343758696096445286970d3623041f0436586da00021a9c3570edd0ce63aa957085f711740fb42d38aee619495c82d5073a56fa168c2ff30dd09763fe87a684271b343779894835315c4169418586964e4c2b1417d891a128424e8d36827b2e5c5a88339092e2cac14d8ba881371a8c55a401583521b8c0c2872f02fa0db4000872b2c264e442a885530a92160c12e85a90b2e073417d80650192541c070889b1f3e083cbb2903709ea0f5c4d691831dd200a495482131db604f48fd809b002a4cea12ec25d05a10bee0d486e3030a1cbc0be836d00021cacb0993910aa6) (ReplayFast.packedGroup 6 0x59cbda81431e0a00bc00581fb20ee035411e92eb0a16393c1db84130812103c8529099065e4d4c2e284812a8658820fdc3270392056c813816908f6059c0f882f30d761b1c851850b0a522912086c10d011a0c9c07081a300021b040fd81670b1b0e64bda41fb821a023415d93410f3a1e4cacc93530f42064c023818707325ed416f81fb20ee429406a94ce8aff03840cf92848aeb48744a145638a16428a0b8c00102e20dba2aed5070399118679c83991e5502960528460883b10742ae454f80be615a29ecf1f12810f0e1d58405078514be29e806b0a5d14f61e9865f272a1b9cb06853d096310a4258805a8a7b0f4c32f88912b464e54297841f091514be1e986e7061913e637e92dc87970564a1984f905b6180cb0b402b80560f2a26cd55709b1057e269815e8a4b134c294852f0a960fea273c8431066002cc8d86c729211266150895087c34f8c57b41318826142c098434f82b64b1a075d5ef01d509e64cb800114a902a64cb8001015229cc542800104f2286210ac2150f8e438a0e3c0b52bc902a64be80011475015e26583c1153605442734017802a594424c86e30e2a5f841a797bb07c25d8c3308a712afa050400b84fd038e29441dd83d30bc649d41a785af0a7a149200bc4992ca25f841a783e10dc655f400a81610152073402b801714a2226c2d788c48a7b5e7417f8a4f25f62fc21f0c4992f76594437180150e2a14f42dc816102461aec35c84b3039a00a4013971300ca0af41eb82070e524a4cbc083e10bb64dcc2e9826307d914f6a7384992ca25f844918533877a5ed21f0d65107c212641a780150dc61c542dc8161024612cc0e68029004e019c03280e901c2081c1eb848b0aea4a4a1a7c6e3002a134c71b93ef069e50cc054812301f207342938dbf004e005c03280e901c226b46b7978a8a4b16bc8bf41b1836e06c407080c2856f135c15b85c889b7264c17f896a893359440008941054259441284497841a328a249c20d150111de4e480011509110e3aa98d7070e1a1a220c43b0c5910e636886d30d9e309a21bc571149105560aa8274885f4824835850b242110b636685390ae64cf2211c01529e50f8e2b18922873f160c235856f0b990d1667884e3181d0366486890f1852371c06c8d10855714cc6ee42a78b062ee4705856d1be909de31d874724e108361508aee83e726140008a4282ab000442e40d98d9e1bbc1be834505560bfc13b820d0fa23984aeb842302aa221c0f9997101b217fc15342178d9a085c1f1885f09321d9c1cf886688470aac1be83450fc24caa1f9c27b072102d61fb80b4878f18ec31980e30bc1006600c853c81d7006407541bd803206f21cec0191d19062600c818886f70064a7543478032256218fc0192f110b6600c9042838f00640e3429d803251e214cc0191fd909f600c96f284df006462141fb803217da0efc0190c69073e00c88be80af006402b41bb8032528a0d7c019246506b600c880482f30064a3941178032517a03cc019102501be00c937880bf0064956405d80324b32016c0190059016e00c806e80b34fc408b404f854227fa025c71b1246294c38688d311aa1a040258a4d009a2942025c1d30f96294c1c2804b14790136366864b0e3a2274421889f108a218c2d586670be2505465686f1307a013411e869302ae10b4ba888570f8209f40ef8214809b199c2f8842f2bd61a4a025c7cb06f2192c18a8a5d148e51640b7889725ae491418f404986f62db200fc0a105422bb200ed63121fa184a00cc01d0092013c00c848b11f1007600c804f009200f200cc05b00b2007c0eb801d003e163c330801902f24c34bd1839d11ca0154399401f803200741a380790032165c1ce4019878e00740bc88c300b60164026801f03ae016c02c80490096017402f80190359007e4618179003a0134000801f013f1d7cc6b404d8002160cb8a869c803f007446188d70002007c2c187550d161a7200fc05900be0fcc261401d835e23a4026805b00ba016402f81bb11d619a400f801d0092012c4708e2311ba12bc04f88db32e6237c0fd83470afe0b620ddc1af11d2013424a8bd911c6199c32588c311ce0d8c2f895e72d3d06be026801f0b0605e4461805b00b2013c025805d00be5e8cb0285970a4e00640fb826f11e10136472801f02f2013c02597a30b2e166c29382991229007e02d805900ba017c0d7801f11ca00640dd401f835e013400f801d02fe06ee0bc9604809b016402f84c3035e0fcc0bc88c300b60134024805d11d223ac46c864b06ae21cc14788d0835f016402f84c3035e09bc0dd88e511a20a7446641af82f20134024875d051e041c47888f482f3016c02c805d00be06bc0e7817909860fcc00c832b08461d7446180592d8e22ea211c05900ba05e402f84c3035e108c02d88c3003230ec1f9989b0001108e9aa81ae82f306bc9aa8583039e06bc461805b00b2017402f8001001600640bc832b084612fcba481f703f60d1c2bf862e884700744618059009e012466a809f18760004005858300b6007c3998ab303ee07ec09241cf835e016c02c9816835f230c02d8059009e012c0d781cf0b06165c2cd8527079a07320e7c1cf035d0f1e47282a1119906be024804b035e235a008c387002105e602d8059003e0074024804b00ba017c0bc964900310d1e2ca839c8423)) (q (ReplayFast.packedGroup 6 0x52c11e84f328fe061c02185450b4e1ca403881fb006612343e38163072101c61758376800b0294022823d09e6011ca3f8187029203d40719389018209ec1458025047601c42a28005030624bcb8e85070ba204bc181821a800b05acba38005060901c6052804728fe061c07180c100e20084279814901ea010c1dc816502460bac096812503f5014e05297d1008e1c2c05e813328fe18c431583b900a607642cf85ad0911014e02380a52fa202f4099947f030e052410a86470772014c2d187290eb1014e02380a528fe0854235818701ea01141bc8495090212bc0c187490a1e31dc5498a87025e2a342b087a10ff6014c2258803242658b4547421588d602940c380f50b061c2c1dc8045008e1cd40a587490902060c28787e9025d060e87781831e8104ce2c18133042a06fc17d42158c6204cc05280470772000416d800b0c561c2c10a859f0766122210ac0a5008a06ac09981d989024c1c1e84133814a011c1dc800105d607ec02281ab030e052407a80430b06076205ec583014a5f441dc8045008e02f4099800103560bac0c381fb008603d40a481d983b2038c10a8507025e1e8c3e38163018601c42798124842b004417d4125847200cc3ce87a1264e4bc420184bf088e026409241d9814a01140d58187029203d402383b900020bac0fd82bb0b061c2c0a5859f05f6190428386ff025e1e8c3e3816308b25a6411d416384f60a2c715823a826702f4052870b07720114023828d0266052e2cf85a30e8a1902099c045014a02f4be8804728fe061c0a480f507721d242d78507025e0e441de87a304f60a2c17587c7047638ac0fd4125874a3c4205ec045014a1c2cbe880bd02660ee4023814b0c8204942d183bd071e59443ac41258e8a168a05ec0a507720114023800103560bac0c381fb029208e405080a5008e0ee400082eb03f600cc02281ab030e03d402182db00165fa42c1870b05f6141c09787a10f36058c3f8859f02ca0ecc2a4812500525fbc27b92f12b1602f20b1c47d0652548a0a5c59f0267120c32283c708f904360b288ee814b011402380e102c2335a034d65515310116022857f008e0294022943305c21792022c0a5008a011c03482452a2501a61bd8045014a01a42f2400d847200340fd40bd81b63c42034c04701c2058490e81cd03ae00042c1800b05b601a405e86b50d7e14a205ec16101c2073490e85270236172437f810d017a121c242993b0ba61ca40fe410d82c2046c2e486ff0a4e0f24ac88029004e5ea41fd40a58266011c1dc80e1008a09140b1925505d20004172950c808b0dec02382e70016103c0708161008a51ec2ec80a5008603d40ec82d705ca55ec92a83b50b06166434e810d0a0e149c0a5812f2b8a1e843cd89332666137cac897bd2a1a542401483d9045a3614ba895cf1e8507660228133849e11840c58399231d0116023840f02c2038417382bb06f6487417582e10afe07340eb83b50b0601a42838527008a44b481f914122123c8c89e804301ea052409982390429011602281d9221e3cac825917922e208bc07a8e9d026608563cd84a083b301142c182330832086481d8efd20c6417c01981d902ae104c06b82150a3e0dfc0f042198466106402283df01ea052418381330f461e6c3e387bd04320d342304219a24638ac10c838b2d210d36250834c88333ce482c91bb236a00bc06b80f508c5103e02382e707720b84c2197d085cf0b9c18580010af50b9e1738046876f28040b78a0a86f7011c1e88f4f031646ac17382e114050b9e0b080e10b4908ee26090bc840b439c0c18f3e83f742cc0c18f1a830f3bf40c1903082371ae426982e6821b3d240c591a2814b3bf40c5905080d300040fd947b0d39011e193857f00d203844a180a51de63ee401780f5243a11ec4d7804724aa0744bda859b25d6041428580d7082608f47274047864e15fc070894300d20294779818b008e48740d190010236149c0fd85830219046e193857f01c2250c03480a51de6487423d89af1f7203d409687a510361e843fe92eb0a161e6c021811b0b0607242cd810501ae04c4209958b047608b4c079253200e02e422486050955046e19380e1014a068c800810daaf61632052c943064e15fc03480e1030e487423d8efd021a02940d1800125d60aec285814509be13949a984192dbe0eb4b1083b70cbe002c2cd837b02365a3c102811705e502960348187064e15fc77e810d01c2250c90e847b02a20744bdd85830b364bac082813109be13949a980a52dbd043603481871e820c9c07089431032487423d812b2e8e1e843d287fb103604340d1852703f6160c1dbd57b08c107ee000869d05f65c540df8514821b11ec0c38f410a1a04ac2048151064e0744bdd85830b3615049758527020a137c272846f2dfe4d4c53a83a924ea0f52034c32701c23c147e28069039a067c813810d0aea11ea034cfc51e0a0c9c0ad8169204e11ec034810d03a101a61938f05076e059cbda81fb047a01a21dbc32702d211ec0ad8563204d07ee06b90990b36429a034c143064e056c8138fc51e0a03bc09787a103f607242c1804302d211ec0b397b500d2064c023802f1c9e0edcb448413081242949a99099065e55049b784812a863f0417b96212dbe0dbc9c48023004219fc0ef41fb864e160c7e2815b204e03bc021816908f6) (q (ReplayFast.packedGroup 6 0x28ac30289f0840b0b8c8a941ff800207440fd85830b32073407497bb2dfa01e40dd81ff0252137ca19845522fe420c8259171064245e20ffc0010a6507ee00097bb039a03a4b7e94210c260e5c52741f3882611cc4f841df820e28720a7c157029e405a0ecc4fd1f4a3d6c7cd8f75058a3ea20dfc4e51de506ee000855c801f003c1ea418780ca1aba0c1d147224233820c0c92305c646aa0b5c4fd09aa58d20b1c9e713da33820aac03d1481052e0a58d970ada362a0a5c5730ade376a0a4c3451ac902a60548d66828f5fbc1ea84210b3904ce1b2869c825f0b5c278412da72a0f4c32f92df08ce10a4ac1412b854227a2085d6150215049e15089ba824b1bdc2668c61112e1c8c30b861b27cd04760d3803482230fdc05a8526821717a4ae585e6811b042c1e8810b000e0232085c6610e62001c195810b2d8e541c754410b800e0bb207cc00703e501fe223800700fe06e407c807f037261f403f81b902160f4202ac6e3000e1c543388055084212ca085c00724ae111c03f81b902160004a288ea88217001cb55810b0f520ee2085c0072ef20e843bf40f9aef202361d0828480ff01fc046910301f2001c00081d103fe001cb55801706dd03e6881807f000e0004049844701f24f8cbdd83dd15ee4edc0f940f9800e656c00093e301eb0744bdd801512a501fe22382a5220501560038123025200a426b82bc800f647c1b6805501ea296c02a800b0e56647c1b680f5161e046cc9c8cf30126001c2c1862b0d3a4b9c697920d1e9e01fc21f40f580aa046cc9c80f501f231fc04998b304c103e602a8afa81eb32fc02ac2a100aa046cc8f836d062d0156c8f836d0236001c2c1869d00161cac31592e72f2e001c9f1984500aa0df41508af70e6e204494e4055b08a001cc8f836d0b06046c34e93e318ca48342be82a115ee2c142fc829f241e2da40e7860a800f03d4005872b0c6618c4315991f06da64e49f180f902360e3c1c68379000e0154085977a80ab04443c1805519ca144465f4111999633246638ccd08fe1e02003c19d2c62539c088831d21fa068c0d08615052649ac08e8943094e26b4003411d8cb6483207cc0f500161cac315993928424b9cbbd810b03a258c4a2e81a3034255c41f440f793620a844a240f581f2647c1b6811d00161cac319862b052a5decc9c80f50f0603dc700411d829a470a07ac0f503a1046ec1a899082171e0c2758e0081eb002c395993901f2647c1b6810a800b03d4002410b863a470c8fd814d0c5215a207cc00b0e5618ac3a840f583360742076d13705023e52071c1810c21012e050804a81a704ac22640c18696188a05ec4d1156502ee002810a814b1ac408d40998eaa292202bc6db00ad00460df8010811715c419240758e2e13ba039c719056d01c621c8c48801f10ec007406d800a09b202cc57d05a9014e1b18a78808f017c0ef404587a64b7c32f960d0359010e9948cea801b01b42a581ba800b568c00240079ef2149a002c047000a001c000800d20e20ee417083a5210500d62a480f8806715f4346400d808e001400381a3212200041ca839921160b848414007808e4d3400280470772001c170800c800f011c002800700424f14006d083074a41c2003c0051e0a41c4069804728fe409c0178007278a048c093908302ca137c850823d001a42647e090a3212e161c05d400d828e010c209858b0ac61dda003c04701da0014782907101a651fc01790a3000e429c002804729e613d484a80ed28fe409c838814700863c14017800d0066160c2c4909904be4fc484b8507080a01ca019d0951e0a00bc52485490b2a4264234840d08921754532857914c50036023800529e613d484a816520e23c14116883d213211a42c48449149229bc51985510602016ca8397d0800f428c8139071028e010c85085870a163a6452487a10b3e3f0484b852708122a3415192f0800b011c05283b925d200d405297d1000e15140ab8005008e01143859735030e03d41dc8749001a142c09787f10f421fec029977b1206161c017825f0306102402c8429006501660719735098a130c235848309220f9422883a90512020c1e3800100160b6c00c85d709e21372029d73500a500d605280070a8a001402280472e6a00343f8803500a7097c2934035814a011c0229735030e03d4be880070a8a055c1dc80050e92142c097879d264e00d4223977b0f06240c3a2807502aa0bac04c81fa806b029402380452e6a061c07a97d1000e15140ab80050e920034285812f0fe21e94adb881b0306149c2708c770f06240c0498745296900ce88084f3023900360c3845d0e91001e00280a52fa2011402381651ef25cd40c380f50292081400384270abe137c12f8183075610140068507025e1e743d087cf0ff60f0c1f2844708d612f2006c0a5008e0ee47bc870b00b21902003c047014a1c2c1dc864102ca001400381830a361072003c0a5008e0114b9a8187000a5f44003850f0e91001e3f883b91ef208142068469006a052407a8043000e3c442e580d718ee0a1c02a823b0e9200347654007881a00d40a480f500860ee406d808b050e1e8411d800d2df5001605297d10e160ee40228047017a04cca3f818701ea052402984f3047a00143f8814b0066190403885070a361d240c1846f025e101c00387a080e316bc3a440338e16) (ReplayFast.packedGroup 6 0xffc37e81e4822b166c01e403b803e2ea2017c05105e600bc01d8527017100be8c0904b1f0a45e40178f2a81d703ac17982030c1604548c040eb85be51a40f740d3804200ac0e581c90eaa01440fd87cb0b321de4971822b01a606dc075947b03fa18eca13944f027e3adc014895708024bac197847b0a121eaa075c02b004207ec2cc87550002375496d80b081a700ac97181cb0eaa01440fd87cb0b32067c061802501065f5c1a087430d8e0abc294830b0002100404b8957053e2742010c02b03921d5402881fb01a64b8c07581b7036200940108083053a048c16d834081d7585ca1986fd0379034e015875500a207ec3e585990b3605b40cc819b32b65d9cb86800b09f211e405c96b3011249c4ac480d319c2036e56887ab0c4a289c47d40d3807a007a05cc09708ae007c6c5402b83f600ac2f240b18e6a270204bc0d320924134284904480d30944527402b861607ec0fc802b0f9601a404b83ec80d300ac0fd806903f20abc17782f3066203eca6d940307d9025e1318683052256bc0c382268113098ca01406980560fb4033c1fb0c7d00ae0fd802b04c662ec01592d92ed21a0c131875503f61f2c0fc805100ce167c7b798d9310e02c4034990f1faa55b49234069ab463dbc26f85510aa6016c1168069248e43e41484069ad6604348b890c71e5645948b680db026a025a033c02b03f205d43aa81fb0f9605cc02897af00ce07ec2f240678b2a4b64bb4868304c607ec38b858329fe54241708537097e636c1ff80891dd2111c0d7845109e6019c0b180b9220208dc3cb8f4c80cf13cc16180890b762734139935726c21bac2858409047e55acc48402b83f205d43aa81fb055e002c01581b500ce4a9403486192a7e04dc13b815900de03ac92390eb03dd03ae16f85e480cf07ec01581b503f205cc7b7859f2f5e04fcb0b815d096a07aa015c1f902ea1d540fd87cb00a20abc00586790186167c033806500c63b640d292712c2203ac34786332a7e00ac2ad41a58eaa01440fc86790b3e06940ba80c303f6568c3e582bb0e2e53fc10485070dfa190425a851884135a543d5917f2096143c8b641f9855e07ec3aa94c7068218ec134820900a2513c0d881b32c2e568c0fc4209855e531c1f641ff855e1d8a0fdc387070a0fb202ac4230b3a16840b080551b9d07ce005845e83b3144c0b6838706f20004be1800b270e2b4c5da86ef0c4a2d4447d85710959074e0e88001038b5c540ce9650838305bc85140b78bf219a436981f5016e07120dfd0892ef23cc20ddc6ad131503560b78cee805f08fc01780d5082e503a0dcc7690411064e19a9741198a15bc64c418b825a12c496f4181a1223ce40c5918e82cf070ca0e88990e49057ebd98cd0829f1984a21414587ee02d4b07848b0a4e56742cf412983224412082c2090d1d03fe141827f1ef500ae0159486805b09a401640fd8c8609a4133829881df091412182ee81770c2c00593870ed20be4a7f80a301de0de405d40ef80161cb40f586330c561da4bd6853c81771cd405d899081d3059c0dc86ef05f20c2ca2e82af2dfa091407483430d22255c3e483832b360a3a074d45d2dfa0c2cbe1895705365174b7e97c312ae0a7c4a740af815e265a064c557132d02ee4cb89930f022632056c0ad01760004064836f2c5e5d8cac740c9800202b405d86610882284c05686610176110400081d28177026400080bb05fe032205dc0010176032651b82a113f902ee04c80010da602ec33a857d057221e445492af313a17ac249939509da293a05dc001148102b600087350eb20ddc0c0409980022942036d5b927c101a62698618802f005c0e84041913a22aca0b4031828a0b34bac4027876e0a84034400f801e06ec22a9182801f00040dd800f077a45fa007c00103a2166404c81cd01d2038406497bb2dfa01e40dd800f004e656c02081010061010600081bb2f760744b7e8079039a038407480990b32003c013995b00820404283806d077a3fbc8b88f2b10de1e843c78f8508e60a0ca9b406da0963bf47b1905f20c6053c11e828303e5010600094b908aa3fbc8b88f851e5645e482584732da203bc28592391d3100c67aa900120b246ec8ae91b5126200c4077850b082608f49da40278002009c020848b0b8e048c07e802907fa19f4247864306821154ac6915c808300042d740278b8e50cc09180ff004e63bc22a82271f0a412c8968e9d0f0d003e00081d10b3202640e680e901c20324bdd96fd00f206ec0c9806d02525ed40a7823d081600040e881050b3211ec2c197bb091635bcbf3815f00820eb40e0800e8083104c05d80411dda5d4499d932d053e02b20afc47b082602ec020850702be5b7c77693530a3e17540df41298002026409481c183a20e3c00b875880db0004235806d286604a401a85ae832700040e8859901d20384b7e97bb32b64aa4a1b819308d600f41fc87592c5e35540ff83bd2f4e124a0c9c1c11fde3cac0c9915283830004954814f0eb258bc44d820f047a07040ff81fb03b107fe1ec976307ad07ee19e83f313e1026600081cd01d20384bdd96fd00f206ec0fd809903fd081623583fb0079026600081d10b325eecb7e85830132656c22a820483833d247a6891f03810816000917f1fde45c47c28f2b22f20814239815108264ce43e593c922ba184c1419181145a)))) (q (q (ReplayFast.packedGroup 6 0x1c4405e806905fe3b4cc3f918301d2580c89382c10f9a221cc8e92188153026c24c8ce0813701543718497017e01a404d811308da026204dc01700d201fc05f8001015a28ca04bc0bf00d202f402a86e31236209404b809b23b5025e24a80d9015205240758425012e03b42cb8cf517fa02dc58140eb99c233cc2718c108137125406c83c102bd025e03880a9029203b404b405580d202fc02a80bd017e026c03880692706125400b80eb0a62165c24b974f0b5203dc19c812b07c103b61be8149253a0a8458d409797fa2c0c04b8cf481b311dc06c80ed17fe344c6878e85160d03b61be82a115ee4a7459b40eb817a01a49c1809b104a01a4c5080c580d203e204dc069270602f400a808d02d613fa046c069017e0152036c3c10db61bbc2fc98a5073201b2012c12b15ed005e05f808d018a02f400b80251939005e03480152c26005c2d340258462026c03491ab06de137c01280ea8137026c56f835b1295026e1af835912d5005e03496ab06de026c00b40eb80d203b4491408d846202f4062808d016301a40038055002a584c07a85a0811b01a4058800700aa32740758025804a0232075c0072e9e0094c3e40b180d2001c062868901d602c4076c07f14c902c605889e081d701a448d40d981b23382062c0bf00022622058c0b112e502fe0348006817b01a49f140b193be3274271899880d300840348ce5054201a40108b008137656c07a406980d26114670406980d22bec062962f00d202f41be962d15ee17e421288ab0dde02c4273809a81630df4b168af7084a1bbc058892b0552632457740bd818a01a405e80bf01a72ba414f97c3157d031605f80690e52510c574806915f60df41a180692c5a22a4957922d12820df45448af2817f02f40008069128102f603489fe81632bdc04dc2d10f0101a615080b101360db4034409b81620a84010962f017e002ca2196512e9218ac06280d301d6026c0e297c3017a0a6c26740bd86261b3cb8a83792886191c157962f298222e413888ad2a1207c4172878905ea16f405e89530b85026eb8a965106f205b404d94c111524abc5368a8d07b62a62075ceeb0dfe094c99040dbb1ee574c110949881a758bc553962f2f860a6c5e740c5ac5e057c05880bf2e2a0de4a218647055e0a843778cd90bbe4b1205fc2a106162fd417f80be81630a840588c6a817f0d648a940b1854209544c88a4f062a1bbc2c1869d0a0e32fc26495e1192619bc33b8cd902ee2dea04bc6ef0cd217e432a88330f1221dc43f4025801e05a426f8dcf00025eec9f198a107b2009495496e11285025604b811309be5dec04a81c3000217d40e8853b21f64f4c1de90c6812f137cbbd81c3012a00040e88fd90fea1154863409596aa629a044c1ed138900fe37c803e810b1d640108760810712bcc8940678fda6222028c7210e461a6434d861d1d2a0c8a027c0a10ebd00f624583f10016148409b86030a46066400c807902f2123c31d935e80431d540108083007a293c2c18067132100f60428755009e339c04287550106013c5288cc100a2325457e82550c9600f43898375111e2df40af838930ee314c3e58cb30966336c2bc83d3101660c2027d7f90c96013c02882a115da2bcc1ba9849157e085c1c487cb15f1021604180210eaa160c04280891336019e34e854900cd022601e897f00cf014438b858300021a7400586fd09a613e4339861928c24fbc17b931707de045c09781f30f9619ec09d811d0772019c2cf4085804228f2041c5fb0e6a078465280210b060214c3b869d01061d54028873503c2328c2088c871942085c64d40858e6a07840ed40838e6a07843e5838903b5019eaaf8608807b1524004402981b62ed2010c02903f6610c010402b81fe03b2014c1fb00560404014944d017e0502014c1fb005604040ad87cb0b361d54028819f005e616431d944f027e00a4200803c805700840fd802b00ea0abc041833b2eee066c033408383f60084015807503961d54028808312021452041c1fb0112019a03ac00109b5019e0fd802b0eaa014401787cb0b361cd40f0807500d2328c005806680eb613c02887cb0002002c14f8b6f00cf00f427c8478805f007c649402b83f600842cd87cb0eaa00ac95497bb005e019c04a96fd279208a41028eb716d9019e157802105f24f6c22d806705e500be0fd85990b360084cad802f12025a8cabb997f066500be3e58095040a102a015c083012e1f2cbdd83bd28f607f431d87530dfa0ffc0aa4021804202c4010802b010a002c03a81fb0b32166c3aa96fd005e51749e4977700ce116c923402fa7b61f2c95497bb2dfa0254a2e802e810b008401581fb010a51340a08101017f040c37e80b9941e0d02042c02b061600840fd85990b360214058d2e307d9025e34089e3091d020e97180e1018a02fc34080832fad02163e5858332b6025c07089012b465b64b5180850d724aa4bdd81cd2baa050c825917f22e245e4bd38130812f1f2c95497bb005e02563e596d92d5900be1fd8527012e115c53a4021805600840698199033600bc00085990b360c2c058875500a213e427e93ff017100be0fd802b01a6066c01082af011205d40cc81ff0662072c04a875500a21f2c2cc859b005e03ac29380b928d23ada075d4a91d6d00be0e581c90eaa01442cc859b01d600bca84803b022a) (q (ReplayFast.packedGroup 6 0x5c01e8199007602940f981808077046c00181d10eb6187c01d8624806f000c08d81d12b4603840cd8e750eb5007e07280a2803b0184001811b004a43f4984963103a200743af8037003e338402c868307124f243e598df2b46066c0eb816125d50166001977b093e1eaa00fc061003a000c3af8037004a0744bbd801f093a0164032811b00060094b1881d10d060e249e487cb31be568c0cd81d702c2198a01bc003004a0744bbd814b003e15bc2b98caa803b0184001802521fa4c240e8977b00ca00dca109571003a490c0c18059029500de0308003004a43f4984977b00ca196c8fe9207011a584c01b82c7012608d416984b680c3000c01281d100c2005a01bc0030ebe584c01b40658006009487e81d1002e0934030c0a1012d00de10682c6805f15c465f4025802e000c04b80032ef600dc012958702f6005c0058715000e01943948071055a00bc03083c50159018605080170016046c00187150b6e4d5c0a586fd30ee181c18f813c805f01c4012811b02f6000cbbd803700ca02848948061052e4d5cc3b86250ade00ba038c037002e001c3948025023605ec001977b00ca0284ac3800b0e2a1e2cab4931300c201c432e83110e8a12d41cc888080e3046c9ab80a100061e2cab484bb002e001c31c86830e8e50c491e86251102032c01dc56f007501860bd80a100064c4c25d8017000e1ca4005871505b602b43f987430a0500de00b800b2e9200da02cc625176a1eac2b58ac4806f046c012817b00b20284001977b006e05b4030802719c2021c0a580710d0601d40bf80fb26ad01c600184bb023604f431288fb0f5606fc879883500e1021e00180a10976046cc3b813d23390186001811b004a05ec02c80a109765dec01b806130ee007c09e86250ade43d47a28191073d0186001811b004a05ec02c80a109765dec01b8009157a1a0c03a817f01f6018203fc007002d01d61c4808680b3009408d801700061d7c8d5802702f60d241af80d2806f3abc00b901f00f65b1ca7f82d8804f532408d4025823600dc01295a3000601645878d29053601d40138b6880b3046c01b80252b46016405780750c4a009e055802680b3000c0478dfa806f00dc1508075011100de14f82a1004a046c38a8089038600dc229807f01622da43428683160a0164589407f802e046c073974f0e2a114c24a82a10016000c0b786250d0a1a0c33f95832d0e2c945a78b47079e15dc1be842500fe2bda01bc2a102360edc04480252b4600dc0b786250157013c1c481b2809f000c04b8016806f005c003811b03860a8400190f3093a013c5824025804a046c00b8037101a1dec170852b074a02dc83a816f15e5009601b80250236000c05582a11a52070c3bd80b7802e046c40682eb1c3102ae05880170236000c5878b0d053e070c5b4880d0ef60b847548389162615c48824037806e2ba40018025006e0a6c5b4875f023602ac19340b196160a84690403782360c9c0128003006e5dec05780ab0c4902beab9811a815761dc1c48f0a811f046c001816f00ea5dea044c00315e901d6ab0811a804b000c1f1811b004e41c200bc11b0006000400b81d10112009417e836f004e41b2012c00301120094057875e804b000c08d800103a2005c012910500ea10dc16540898156023c001811b00025decad7817b03a2005c04482630d06524c1c292d9251a0a4437e86fb0e52089cac0860f26de1faa055c08f023600040bd8025a5da00945da408f8236000404740a38e2a02ac05140afa5c6046c00083ec804b009497683a6815b1c542a340a98006064a032c11b2b0e000400197792f5e01ecb639555303a407c3c58065021255b4a2495c10b69026e0e0811a812f1d7c0034093800636d41558c9c8123000c0e9408f802e000c0e8830b0ebe44140c790cc811b000c677800302fa06340d481ba81130e9c0128bb480ff17b445940759476009455c40718006024c0e18b268093012462f402d8ef200b41a0406d81920c64057406986f2651c6ba810114060c2c170991f235651ec18d405798fa52b46394055a462609c085403780061d7a012c2bb004a000408d402585760c2c00183e303a239aa00bc00307c500563af91aa8007000c0348007002a4f8c0a9860b02c6248c03a830b2301005600a8069000e0dbc10591aa802b005400180690886000497683ec802b000c03485832d564e442c081330161000e02a80bf002e000c0568993017e005c02a8003006e02b44b586610dde138c4bf81eb0882340c0938946800700dc05f8057004a023400a8055002e02f4034808f09b646ac4b5807100fe0b24889800322ce0224377806c811f02fc185407f81763fca036cea3057e0b24bc391131112000cc40870880af009405f8069000246ac1af835b13f900de00a80c4804b00944c08025017e0004c188a6c804b01a403f80bd004a02fc00a896b002e125c218834300aa160c32983c1006e20ec41c8789100e207c1679229246a112c2278057306a22f44a884150c02035c296933a806f194c05f801512d6005c24b80550b0600dc4a8806d129d00de491989d2fa60f043298431099607d41508c4d142a00dc42d8091011e2024411844b1536104c08784a904ba05c202ac0bf04f1005602a8069002a167202ac0bf04f202a437780bf00aa1b8c04b809b12d6005c24b84cb0d96) (ReplayFast.packedGroup 6 0x225c96b8cc10a72654c64a80a1065900fe37e8009149e007c37e8555001214c401586fb0dda02840378033007e32f46608c8b06d210b40ee85eb00ee31e201fc659007e32546488369271e17ac2f78c7300ef4e540af403f899a00fcafa86cd19b501d6491816714a101c6015856d148e01be01580a1094501b601096ca80571bf401582a1196100de01b814480cb019408d4069829637ec4f98de280cb058403281cd03ae160cbbd80630d3a1664a334065a43a5c64000800b05d601b49ae85830b2e01a40328063021a0674bb3970d28421d442a883ff0c56173cb9d84a680db5c6490e819b26ba01a62c183cc80cf0a14a738942805b00b49028067238606840d381ab0b42440c8538fab19960334c8080e3203a0e941d1918325d246aa033c02d06f25dec007d9470b42066400790a6805b04dc2c192050f0648342c2973d23f500a60168d051a32348436a8651285d000e001802880cb000c0cb4063800607da030c003116d0166001924680ab000c5a2404f80060efa026c0030eb9012e0018a528067000c671402d800634b200bc00306e5003e09c819f02da07240e5858323863eac906800f02b2048c03485490b3a00b4067819f1f5601dc00b933e805b15f401983190481005e001878d02b204e4091800b1dae029427d8421238605b403684df033e3eac00b83cb235606243f64017905e1fbc90291c302da141c93791eb081211c41f585410752055c0169183002e0e74b5b925f06c64652007d20d033e3eac2838583001e012c2ce80d108e603742a4851d0f1a1e448f587ef1002101cb7f959f094a0ea48ed8447028d003e8e1811b0b2e166c0cf816d0392160c00783cd0576002ca3092051f5640744a180f102a21364c5080cf050604643ca8ee4809700748fd40438096010c0109421270a1bf4bdd804d310a018c926944c809b5eecb3998848097010c0109421270a1bf40d08527310a106c2ce40438a92010c0108387000901260018ce68087294452180030086293c02580491521012e0018a4f00424e84517804980425084368829f0c9629149c293a114522884512938d31ce16cc44f40438006294c01094210a6a293c65682a1142100f69c494e50b4d00ee001803b010a483201dc01900761c3c08d803d148e141452088d311aa641452686f5173628743428a5100830134527403d803200ec08d8659000200f42be81e918ca3bac6608cbd1c0e227c4318845093632fa01ec01900761524269803d191611d437a866f17361fdc5b9928f18c900f600c803b0a92046c000800b27de0eec32c825b28b2227c3c48807295e00f46398c5f275a3bac0af8c912746325201ec0190076152408d800100164fbc1dd865928b2227c40394af0542000c63f8085010500ee00185830e6a00ec2a181f7086900ee00185830e6a00ec4c381f7148900ee00183610b061cd4092898903ee291a00cc00315fe00ac5808afb0cd200f4576803b003227fc0e78af90dea22349478ae88077000c015801f007627fa01ec00315fe00ac5808afb1c462bca01dc1f7128100de0e392c307ee037a015c0190056007c57a802125d900ae00f8af50042001200fc01f15e6000c580857115fe00ac578803715de134c57e86cd0dde0104421803b15da4acc95a949728122baa01dc00309a62bfc0e38af925f222a494d876715d650b42978af6806f000c580857115fe50943778afc8057000c5808aff15e6354457e401f80062bfc57d804b003d0096a7a94cd15f9007e576801f04f6006200fcaf31282532cc24401d8006021200cd83715f5005e0018042800f1b9c02a400580ce000e00b80052ca2001408d8003000e025424b40078056009400b800502360db400181d90722001400b836d0236000c01581d9004a006413a8025002e001408d836d003a0c4c00380030ebe46ac0948f508033001400b836d0236000c01581d92eba0cdc01282af0e2a17f400c92bf09d2007c082862b2bbe03bc040402b804a005c0028003013d009600b8005004a18cca214025800a005c1b692d924e20e1c1f6401f802e00141b693f71cce09240dc401d802e053c0024019800616fa003c0050122046a002c01700061c5401281d121fa019400e8005033a068c02786fd00fe1d1c00f802b000e1984ac4846908ca031c21e8019022e134c1d897c500dd001e0158025000a013c00181d124860284bbd81a303420194003817d075d00ae0128003009e00140e89243003a61dc37e9631002e1c54b5082230f320ac40b080a503e61a3a003c025009e000c08d800503a2490c05081a3033a068403283af01aa0872002c007003a019408d8003004a58c40e880050142631c0888b5115a618942b88037036e561c112802b16d205340454037804a053401b40058076009408d8003000900ee00e803b007a651c054403d800600940e88007036e3abc01e403b800600940e88007036e3abc01d803d800e0074001802521fa1d7c37e87cb310a14944b7403b800600949218a04800f005c003811b00060094b1890fd02b601e400e81d100ca1c540ea8017007a06643af977b30ee1f2c114803b00920164312861f0ade026c5b4405980060074012875f0e2a005ca27862b0dfa056c00580a503e61cca01dc003023600940e8801d0ebe61dcb1887cb04521bf4bbd90fd02b601e4032871503aa))) (q (ReplayFast.packedGroup 6 0xe1c00f8cbf014201a4025801b0046004c391889725ae001c0b683470c1a32fc019896b13a224844dd40138066004ca4b4023801a270a00dc03300960e1c00f80a1197e0034000860d003636e46be81951669006e2638cbf00660d1c0b6856525722284a2c80132c49002665f8017014201a4019977b001a046c1b181c3001221242c880230052344400d8cee8047014c0b786990086159200dc0051a55005ebbd8cbf054e00cc00d89f51bea000402595cd002e194436a942d0b26225c69792d72c9e1704569401baef632fc15380331962012c0924017801a374c6b980051c4d004e002947c801b293c0098033001a1b5c00b801b1c16012c1be803d0e422f0444b9213248a4b4496280c11b2e33640e782a68037003400b8013006600e46724017814200cc006804b293e225c96b801a802700cc02580170066003436b801314b6348405087211a0a64bc44b4013802e004c0b68a4f070e007c01182af0171008e0008033001a1b5c390889725ae02844ee84cb03c626ea00bc0330dae1c8444b92d72426005c011800d004e160c02c4027805e2b4a011d2d7149e4a3c006801b997e132c0f18c92802f003401986d714b6348469784cb03c657e42b880251a0a34640e78b69110634ba009ccbf149e132c019800d0dae1c8444b92d7292a078c2b88ce5001f0284649400d949e5dec01984df001a003c03186a8801f0044001400d8066012cbbd8ce1003a533444b800d00060dc41bc811b197e03cc635400d99ca137c019800f1321001e2b3964d0866362a002c017001a0014918939504960f4c0038e3909fa154c43481ad03cd001e9ca80072462005c1e9886909f9001e0098005001a005c00386390259001e1e98e39000d004e9d5843b001a48c49ca824b0a5e19f4009401780464e54918824b004e184c33e93ab08760034009c03300261c6438b801b002d009e011939508524ea2011c005001a48c49ca824b07a61b9c22384df304e572c0118069004e184c2e88041009a47b48ee83932c2e1e1410840418df619ec0034027a4624e54125800d04d5008e918939504960034002826b24624e5412583d30c26008c25981652a49008e91893950496081c01183d3000e079c3f984b90139006e1b3835106aa2b82006d23104064e5412583d30cbe00344f784fd0d7e135c02e842b00be4b7c23380e700fa016c434855324ca4c4a006d23104064e5412586e7023e048402f804503150016918939504960f4c32f86e7000a003415782031dd614bc30988692e065b14214801b01fa09f4175854f00f60cfa006c00509a648c49ca824b07a61b9c00685012866009c37f8613083e149a013c3d309a61b9c006850128661c649ca93c100e61724059806b056a0c342ee8046801b1c642699231272a092c37388690dfe50142e44005800a4eb4030800d002f005c00a400da72a48c437383d3275a4fbc02a8868800b00142699231272a092c3098ed9001900160029231275a134c37f8649004e015400a4005a75a1c5c0268004807f012ca664037809646aa012c04b0ae2002401c88a918e9003e39a806d00ca003c0318444801f01b401f800f0d9a012c390889d10861bbc01b87070bd60f9c3878a470a0a234c46a8a1d14821a14a568024806f01b401f800f00ca5dec02583e70e1e291c46988d5143a1414520868500a20e6c01b802580822932007c04b07ce003c1098b7b00020c640b6804b0dde1b340128019112e622c96b86210cea4a3c64597a5190d003e000873500ca5dec37786cd00960de4012889d1086015c1208319123205d41cc8707001e17ac06d8cbc80af0dfc032977b0dde141412b804b0002009444e88430d9a0c6448c816d02ea01bc1cc87070bd6036c6488ca12f9a0bc402b406f80960de4012889d10861b341cc800f80025f0c3848707279e14c42f5815f00de149c00e800e80df002cbde82df003a460a032c7350b06070c032804d220632744b7993c80db00fc66086a50a0a026465980652ef62944100804b00da05b464a8ca505e23204a4597cd043e62a45be406d86322ed2032c7350b0615c402cc04d241900dea5692c307ee091c01b80b504de149c00e815b220501461098a4e8023004408d402b907e228c1ae4021800600842a4802a80970d84b15404982de2ab4021d27f00a100fe00e8004807b0d2c33b803d111a225c34a8720807b09641c086770e750026957876706b9000e010939f0042651c01e874f000600242c1869d132100f652780098042651c004806d0b061c5c01e874f0b421aac00181c90d3a261c4bf89932e1e471c8de85090a1614d48d9905b130a4ffc2ac403d804201b4ca38009007a4c3c01f97930456077a01fc021124601b4ca3930f053e2da45118a29144a233c0538a208057010c2d0401f83f6000e00f802125da0fb400f806d004200ac37d86fd135205d43a8816d007e53fca8491cd28d2623c06183ff020e000cb86804912f6084201fc01f004226a403686fb1d5228140cd8049020e635401f4049805618942bc8264807f007c01089a91d52066c0e5834f0ea218ac01586fb0dfa1aac14d829f020e33849259783007e01945a9842e807f007c01086fb13523aa40cd810724960164a33401faef600fc00f804900de007490340498056012c0388074803f007c01586fd0a72264c024836b004a) (q (ReplayFast.packedGroup 4 0x293c0078003124600cc001800d1502000465f8505156a008454685b132a5000e00e80010b060014001800b0002007400280090e6a32fc0068033000e34446e0953a800b32fc0068033000a270c2828dd2800b11ac2c18cbf0066004403189f505ba274495a9349009626c445480050ece4d444f440118a9200b401a400b80420042004c01f30f5001e0068a81176255c46e94001800e293c000987716f6001c527800100120d0c0508cbf0066013c6358cc9192606142b7830f261600aa004c01d006e00ca000c00d1946001c5278ce10012000400589f5000200cc269803f197e225c9099709131632fc2b892f919b2071c649400980122642005cce10dde3392004c007149e008c012854d0a96002c02684d30a0e0034664801319b21bfc00480051dae1724159801500ce4074c0e803130fa0664833401587ea532400a4009997e00cc28b800906ae005c00d8db08027004c6724023800e008c012ceeb19b200cc0258ce1197e00cca66889724263394337940d1991008e003899109a6332465f803319ca0d8c01295e50035002601994a50011006e65f8033061236840248d048027332465f80330ae24be4454835325361d9ca168012802f10cc2b7835702de010cbad40139a56001462e4009997e14fc0194007949e00ccbbd8009002e) (ReplayFast.packedGroup 0 0x641508001001a328c019803b19ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37019 : (runProg 6 (evenMask 217) (s37019,get4 s37019 0) p37019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h27 h32 h46 h64 h78 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u88 := (R u24 Z1182 24)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R (R Z7141 u46 46) u110 110),(R u1 Z4 1)⟩,⟨Z894,(R (R Z4907 u15 15) u86 86),(R (R (R Z7843 u46 46) u110 110) u111 111),Z894⟩,⟨Z1817,Z5331,Z1817,Z1817⟩,⟨Z2681,(R Z5823 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3837,Z7347,(R u65 Z212 65)⟩,⟨(R u24 Z1135 24),(R (R Z5017 u15 15) u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2010,(R (R (R Z5451 u27 27) u91 91) u124 124),Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z6350,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4351 u27 27) u91 91),(R (R Z7484 u46 46) u110 110),(R u65 Z424 65)⟩,⟨Z1409,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1409,Z1409⟩,⟨Z2186,Z5535,Z2186,Z2186⟩,⟨(R (R Z3050 u91 91) u124 124),Z6769,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z653,(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z7728 u46 46) u110 110),Z653⟩,⟨Z1568,(R (R Z5221 u27 27) u91 91),Z1568,Z1568⟩,⟨(R Z2426 u15 15),Z5716,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R (R Z7171 u64 64) u111 111),(R u65 Z28 65)⟩,⟨Z956,(R Z4926 u15 15),Z956,Z956⟩,⟨(R u68 Z1857 68),Z5372,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z5855,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3878,(R (R Z7388 u46 46) u110 110),(R (R Z279 u78 78) u86 86)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5037 u15 15),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2044,(R (R Z5468 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z6526,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z482,(R (R Z4735 u15 15) u78 78),(R Z7556 u64 64),Z482⟩,⟨Z1471,(R Z5138 u86 86),Z1471,Z1471⟩,⟨Z2230,(R (R Z5562 u109 109) u120 120),Z2230,Z2230⟩,⟨(R (R Z3181 u46 46) u64 64),Z6809,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z737,(R Z4825 u78 78),Z7757,Z737⟩,⟨(R u32 Z1618 32),(R Z5260 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z5734 u120 120),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3427,(R (R Z7023 u46 46) u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,Z7238,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5399 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z6002,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,(R (R (R Z3991 u27 27) u78 78) u91 91),(R Z7422 u64 64),Z329⟩,⟨Z1296,(R Z5059 u86 86),Z1296,Z1296⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2941 121),(R (R Z6658 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),(R (R Z7623 u46 46) u110 110),(R Z544 u91 91)⟩,⟨Z1499,(R Z5163 u86 86),Z1499,Z1499⟩,⟨Z2264,Z5662,Z2264,Z2264⟩,⟨Z3237,(R (R Z6865 u46 46) u110 110),Z3237,Z3237⟩⟩,⟨⟨Z773,(R (R Z4860 u78 78) u109 109),(R (R Z7792 u46 46) u110 110),Z773⟩,⟨Z1729,(R (R Z5288 u109 109) u120 120),Z1729,Z1729⟩,⟨Z2599,(R (R Z5764 u109 109) u120 120),Z2599,Z2599⟩,⟨Z3498,Z7058,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,(R Z7282 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4991 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1972 u110 110),(R (R Z5421 u27 27) u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),Z6214,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4092 u15 15) u109 109),Z7459,(R u68 Z365 68)⟩,⟨Z1326,(R (R Z5084 u86 86) u120 120),Z1326,Z1326⟩,⟨Z2138,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z2138,Z2138⟩,⟨(R u121 Z2977 121),Z6725,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4777 u78 78),Z7703,(R u68 Z583 68)⟩,⟨(R u32 Z1515 32),Z5194,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6910,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4882 u78 78) u109 109),(R (R Z7819 u46 46) u110 110),(R u1 Z825 1)⟩,⟨Z1771,(R Z5311 u124 124),Z1771,Z1771⟩,⟨Z2649,(R Z5795 u109 109),Z2649,Z2649⟩,⟨Z3593,Z7087,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3677,Z7150,(R u1 Z8 1)⟩,⟨(R Z913 u86 86),(R (R Z4912 u15 15) u86 86),(R Z7848 u64 64),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),Z5339,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,(R (R Z5833 u109 109) u120 120),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3859,Z7356,(R u65 Z219 65)⟩,⟨Z1169,(R Z5022 u15 15),Z1169,Z1169⟩,⟨(R Z2024 u111 111),(R (R Z5455 u27 27) u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2865,Z6382,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),Z4520,(R (R Z7497 u46 46) u110 110),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5106 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2194,Z5541,Z2194,Z2194⟩,⟨(R Z3075 u64 64),Z6782,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z658,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z7734,Z658⟩,⟨Z1599,Z5229,Z1599,Z1599⟩,⟨Z2463,Z5720,Z2463,Z2463⟩,⟨Z3382,(R Z6991 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7191,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z4932 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5378 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z5860 u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3882,(R (R Z7396 u64 64) u111 111),(R Z303 u15 15)⟩,⟨Z1235,(R (R Z5044 u15 15) u124 124),Z1235,Z1235⟩,⟨Z2055,(R (R Z5472 u27 27) u91 91),Z2055,Z2055⟩,⟨(R u57 Z2929 57),Z6550,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4740 u15 15) u78 78),(R (R Z7565 u64 64) u111 111),(R Z492 u78 78)⟩,⟨Z1475,(R Z5143 u86 86),Z1475,Z1475⟩,⟨(R Z2238 u111 111),(R Z5568 u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3199,Z6833,Z3199,Z3199⟩⟩,⟨⟨Z745,(R (R Z4841 u78 78) u109 109),(R (R Z7764 u46 46) u110 110),Z745⟩,⟨Z1659,(R Z5264 u120 120),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5740 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,(R (R Z7032 u46 46) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,Z7243,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4959 u15 15) u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z5405 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z6046,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z4031 u78 78),(R Z7441 u111 111),Z334⟩,⟨Z1305,(R (R Z5065 u86 86) u109 109),Z1305,Z1305⟩,⟨(R u57 Z2086 57),(R (R (R Z5490 u27 27) u91 91) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R (R Z6674 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4759 u78 78) u86 86),Z7688,(R u4 Z554 4)⟩,⟨(R u32 Z1503 32),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2269,Z5671,Z2269,Z2269⟩,⟨Z3255,(R (R Z6874 u46 46) u110 110),Z3255,Z3255⟩⟩,⟨⟨Z791,(R Z4867 u78 78),Z7797,Z791⟩,⟨Z1744,(R Z5294 u120 120),Z1744,Z1744⟩,⟨Z2607,(R Z5776 u124 124),Z2607,Z2607⟩,⟨Z3530,(R Z7067 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3803,(R (R Z7291 u64 64) u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4996 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),(R (R Z5426 u27 27) u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2808 53),Z6238,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4116 u15 15),Z7466,(R u68 Z378 68)⟩,⟨Z1330,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R (R (R Z5507 u27 27) u91 91) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2981 121),Z6734,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4782 u78 78),Z7712,(R u68 Z590 68)⟩,⟨Z1519,(R (R Z5208 u27 27) u91 91),Z1519,Z1519⟩,⟨(R Z2320 u46 46),(R Z5698 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,(R (R Z6928 u46 46) u110 110),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4890 u78 78) u120 120),(R (R (R Z7827 u46 46) u110 110) u111 111),(R u65 Z849 65)⟩,⟨Z1789,(R (R Z5317 u27 27) u91 91),Z1789,Z1789⟩,⟨Z2665,(R Z5803 u120 120),Z2665,Z2665⟩,⟨Z3613,Z7118,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R Z7160 u111 111),(R u1 Z13 1)⟩,⟨Z917,(R (R Z4916 u15 15) u86 86),(R (R Z7852 u64 64) u111 111),Z917⟩,⟨(R u4 Z1834 4),(R Z5359 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R Z5837 u109 109),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z244,Z3863,(R (R Z7366 u46 46) u110 110),Z244⟩,⟨(R Z1177 u88 88),(R Z5027 u15 15),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2028 u111 111),(R (R Z5459 u27 27) u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u24 Z2878 24),Z6422,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z452,Z4603,Z7520,Z452⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5113 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2210,(R Z5547 u120 120),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6789 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z666,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R Z7738 u111 111),Z666⟩,⟨(R (R Z1604 u91 91) u96 96),Z5234,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5724,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3390,(R Z7000 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R (R Z7198 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u24 (R u4 Z976 4) 24),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,⟨(R u53 Z1879 53),Z5383,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R Z5865 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z315,Z3886,Z7405,Z315⟩,⟨(R u121 Z1270 121),(R (R (R Z5051 u15 15) u120 120) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,(R (R (R Z5477 u27 27) u91 91) u120 120),Z2060,Z2060⟩,⟨(R u121 Z2933 121),Z6602,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4744 u15 15) u78 78),(R (R Z7593 u46 46) u110 110),(R (R Z518 u15 15) u27 27)⟩,⟨Z1481,(R Z5147 u86 86),Z1481,Z1481⟩,⟨Z2242,(R Z5584 u124 124),Z2242,Z2242⟩,⟨(R Z3208 u110 110),Z6842,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4845 u78 78) u120 120),(R (R Z7772 u46 46) u110 110),(R Z754 u111 111)⟩,⟨(R u65 Z1694 65),(R Z5273 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5749 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7038,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R (R Z7253 u46 46) u110 110),(R u4 Z154 4)⟩,⟨Z1023,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1023,Z1023⟩,⟨Z1951,Z5410,Z1951,Z1951⟩,⟨(R u53 Z2758 53),Z6102,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4056 u15 15),Z7448,(R u4 Z341 4)⟩,⟨Z1314,(R Z5071 u86 86),Z1314,Z1314⟩,⟨(R u57 Z2102 57),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2949 57),(R (R Z6694 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4765 u78 78) u86 86) u124 124),Z7692,(R u4 Z561 4)⟩,⟨Z1507,(R (R Z5174 u86 86) u120 120),Z1507,Z1507⟩,⟨Z2279,Z5678,Z2279,Z2279⟩,⟨(R Z3261 u111 111),(R (R Z6882 u64 64) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4872 u78 78) u120 120),Z7803,(R (R Z807 u78 78) u96 96)⟩,⟨Z1752,(R Z5300 u124 124),Z1752,Z1752⟩,⟨Z2613,(R (R Z5783 u120 120) u124 124),Z2613,Z2613⟩,⟨Z3563,Z7074,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3823,(R (R Z7303 u46 46) u110 110),Z175⟩,⟨(R u24 Z1087 24),(R Z5000 u15 15),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1984,(R (R Z5430 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6294,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4124 u86 86),Z7472,(R u1 Z392 1)⟩,⟨Z1337,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1337,Z1337⟩,⟨Z2171,Z5526,Z2171,Z2171⟩,⟨(R u57 Z3001 57),Z6743,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4790 u78 78),(R (R Z7719 u46 46) u110 110),(R Z620 u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5213 u27 27) u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2404,(R Z5703 u120 120),Z2404,Z2404⟩,⟨Z3351,(R (R Z6942 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R (R Z4898 u78 78) u120 120) u124 124),(R (R Z7833 u46 46) u110 110),Z864⟩,⟨Z1802,(R (R Z5321 u27 27) u91 91),Z1802,Z1802⟩,⟨Z2671,(R Z5808 u124 124),Z2671,Z2671⟩,⟨Z3633,Z7126,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R (R (R Z7167 u46 46) u110 110) u111 111),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z4920 u15 15) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),Z5364,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R (R Z5847 u120 120) u124 124),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z251,Z3874,(R (R Z7384 u46 46) u110 110),Z251⟩,⟨Z1181,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1181,Z1181⟩,⟨Z2033,(R (R Z5463 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u57 Z2917 57),Z6442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z464,Z4676,(R Z7528 u111 111),Z464⟩,⟨Z1459,(R (R Z5134 u86 86) u120 120),Z1459,Z1459⟩,⟨Z2219,(R Z5555 u120 120),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6798,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z732,(R (R Z4818 u78 78) u109 109),(R Z7753 u64 64),Z732⟩,⟨(R u32 (R u24 Z1611 24) 32),(R Z5254 u120 120),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨Z2499,(R (R Z5729 u109 109) u124 124),Z2499,Z2499⟩,⟨Z3418,(R Z7008 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,Z7205,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4949 u15 15) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1893,Z5389,Z1893,Z1893⟩,⟨(R u117 Z2744 117),Z5966,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z322,(R (R Z3973 u15 15) u78 78),Z7412,Z322⟩,⟨(R Z1282 u91 91),(R (R Z5055 u15 15) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2071,(R (R (R Z5481 u27 27) u91 91) u109 109),Z2071,Z2071⟩,⟨(R u121 Z2937 121),(R (R Z6638 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z532,(R (R (R Z4748 u15 15) u78 78) u124 124),Z7603,Z532⟩,⟨Z1495,(R Z5156 u86 86),Z1495,Z1495⟩,⟨Z2248,Z5657,Z2248,Z2248⟩,⟨(R Z3232 u64 64),(R (R Z6852 u46 46) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,(R Z4852 u78 78),Z7785,Z758⟩,⟨Z1706,(R Z5282 u124 124),Z1706,Z1706⟩,⟨Z2581,(R Z5757 u120 120),Z2581,Z2581⟩,⟨Z3489,(R (R Z7049 u46 46) u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R (R Z7261 u46 46) u110 110),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4972 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,(R Z5415 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R (R Z6154 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u24 (R u4 Z351 4) 24),(R Z4068 u15 15),(R Z7452 u64 64),(R u24 (R u4 Z351 4) 24)⟩,⟨Z1319,(R Z5077 u86 86),Z1319,Z1319⟩,⟨(R u121 Z2123 121),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z6710 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4772 u78 78),(R Z7696 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1511 32),(R (R Z5188 u86 86) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2291 u124 124),(R (R Z5684 u109 109) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6892,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4876 u78 78) u109 109),(R (R Z7813 u46 46) u110 110),(R u1 Z814 1)⟩,⟨Z1762,(R (R Z5307 u120 120) u124 124),Z1762,Z1762⟩,⟨Z2639,(R Z5789 u109 109),Z2639,Z2639⟩,⟨Z3570,(R (R Z7078 u46 46) u110 110),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3829,Z7323,(R u65 Z202 65)⟩,⟨Z1101,(R Z5005 u15 15),Z1101,Z1101⟩,⟨Z2003,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2003,Z2003⟩,⟨(R u53 Z2822 53),Z6326,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4328 u27 27) u91 91),(R Z7478 u64 64),(R u65 Z415 65)⟩,⟨Z1394,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1394,Z1394⟩,⟨Z2182,Z5531,Z2182,Z2182⟩,⟨(R u57 Z3013 57),Z6749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4796 u78 78) u124 124),(R (R Z7723 u46 46) u110 110),(R (R Z647 u78 78) u109 109)⟩,⟨Z1553,(R (R Z5217 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2412,Z5708,Z2412,Z2412⟩,⟨Z3357,(R (R Z6967 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z887,(R Z4903 u78 78),(R (R Z7838 u46 46) u110 110),Z887⟩,⟨Z1813,(R (R Z5325 u27 27) u91 91),Z1813,Z1813⟩,⟨Z2677,(R Z5815 u124 124),Z2677,Z2677⟩,⟨Z3644,(R (R Z7133 u46 46) u110 110),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R Z7142 u111 111),(R u1 Z5 1)⟩,⟨Z899,(R (R Z4909 u15 15) u86 86),(R (R Z7844 u46 46) u110 110),Z899⟩,⟨Z1818,(R Z5332 u109 109),Z1818,Z1818⟩,⟨Z2683,(R (R Z5824 u109 109) u120 120),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R (R Z7349 u46 46) u110 110),(R u65 Z213 65)⟩,⟨(R u24 Z1137 24),(R (R Z5018 u15 15) u124 124),(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨Z2013,(R (R Z5452 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u117 Z2847 117),Z6362,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4354 u27 27) u91 91) u120 120),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u65 Z427 65)⟩,⟨(R u32 Z1412 32),(R Z5103 u86 86),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2187 u110 110),Z5536,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3072,Z6773,Z3072,Z3072⟩⟩,⟨⟨Z654,(R (R (R Z4802 u27 27) u78 78) u91 91),(R (R (R Z7729 u46 46) u64 64) u110 110),Z654⟩,⟨Z1593,Z5225,Z1593,Z1593⟩,⟨Z2454,(R Z5717 u109 109),Z2454,Z2454⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7172 u64 64),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z4928 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z5373,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z5856,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3879,(R (R (R Z7392 u46 46) u110 110) u111 111),(R (R Z280 u78 78) u86 86)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5041 u15 15),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2050,(R (R (R Z5469 u27 27) u91 91) u120 120),Z2050,Z2050⟩,⟨(R u57 Z2926 57),(R Z6529 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R (R Z7557 u46 46) u110 110),(R Z487 u78 78)⟩,⟨Z1472,(R Z5139 u86 86),Z1472,Z1472⟩,⟨Z2235,(R (R Z5563 u109 109) u124 124),Z2235,Z2235⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6814 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z739,(R Z4838 u78 78),(R (R Z7759 u46 46) u110 110),Z739⟩,⟨(R u32 (R u24 Z1620 24) 32),Z5261,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z5737,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3428,(R Z7026 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3756,Z7240,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4956 u15 15) u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z5402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),Z6010,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z330,(R (R (R Z3992 u27 27) u78 78) u91 91),Z7434,Z330⟩,⟨Z1299,(R Z5061 u86 86),Z1299,Z1299⟩,⟨(R Z2081 u120 120),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2942 121),(R Z6662 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R (R Z4754 u78 78) u86 86),(R (R (R Z7629 u46 46) u64 64) u110 110),Z546⟩,⟨Z1500,(R Z5164 u86 86),Z1500,Z1500⟩,⟨Z2265,Z5666,Z2265,Z2265⟩,⟨Z3242,(R (R Z6870 u46 46) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4864 u78 78) u120 120),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u32 Z774 32)⟩,⟨Z1734,(R (R Z5289 u109 109) u124 124),Z1734,Z1734⟩,⟨Z2600,(R Z5767 u109 109),Z2600,Z2600⟩,⟨Z3501,Z7062,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R (R Z7283 u46 46) u110 110),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R Z4993 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R Z5422 u27 27) u91 91),Z1973,Z1973⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6218 u46 46) u110 110),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4104 u15 15),(R Z7460 u64 64),(R u68 Z367 68)⟩,⟨Z1327,(R (R Z5085 u86 86) u124 124),Z1327,Z1327⟩,⟨Z2140,(R (R (R Z5504 u27 27) u91 91) u120 120),Z2140,Z2140⟩,⟨(R u121 Z2978 121),(R (R Z6727 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4779 u78 78),(R Z7704 u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1516 32),Z5198,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2316 u46 46),(R Z5694 u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,(R (R Z6913 u46 46) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4885 u78 78) u120 120),Z7821,(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5313 u27 27) u91 91),Z1782,Z1782⟩,⟨Z2658,(R Z5798 u120 120),Z2658,Z2658⟩,⟨Z3594,Z7089,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R (R Z7154 u46 46) u110 110),(R u1 Z9 1)⟩,⟨Z914,(R (R (R Z4913 u15 15) u86 86) u109 109),(R (R (R Z7849 u46 46) u110 110) u111 111),Z914⟩,⟨(R u4 Z1828 4),Z5352,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z5834 u109 109) u120 120),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z225,Z3860,(R (R Z7358 u46 46) u110 110),Z225⟩,⟨Z1172,(R Z5023 u15 15),Z1172,Z1172⟩,⟨(R Z2025 u111 111),(R (R (R Z5456 u27 27) u91 91) u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u24 Z2866 24),(R (R Z6386 u46 46) u110 110),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z436,Z4551,Z7512,Z436⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5107 u86 86) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2196,Z5542,Z2196,Z2196⟩,⟨(R Z3078 u64 64),Z6783,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z660,(R (R (R Z4806 u27 27) u78 78) u91 91),Z7735,Z660⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5231 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2472,(R Z5721 u120 120),Z2472,Z2472⟩,⟨Z3384,(R (R Z6997 u46 46) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z7192,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R Z4933 u15 15) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5379 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z5861 u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z304,Z3883,(R Z7397 u64 64),Z304⟩,⟨(R u57 Z1242 57),(R (R Z5047 u15 15) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R (R (R Z5473 u27 27) u91 91) u109 109),Z2056,Z2056⟩,⟨(R u121 Z2930 121),(R (R Z6554 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R (R Z4741 u15 15) u78 78),Z7578,Z493⟩,⟨Z1476,(R (R Z5144 u86 86) u120 120),Z1476,Z1476⟩,⟨Z2239,(R Z5573 u120 120),Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R (R Z6835 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z748,(R Z4842 u78 78),(R (R (R Z7765 u46 46) u64 64) u110 110),Z748⟩,⟨(R u1 Z1663 1),(R Z5265 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5742,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3458,(R (R (R Z7033 u46 46) u64 64) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R (R Z7244 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),Z5407,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2755 53),Z6082,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4035 u78 78) u120 120),Z7442,(R u4 Z335 4)⟩,⟨Z1310,(R Z5068 u86 86),Z1310,Z1310⟩,⟨(R u57 Z2089 57),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,(R Z6678 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4760 u78 78) u86 86) u109 109),Z7689,(R u4 Z555 4)⟩,⟨(R u32 Z1504 32),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2270,Z5674,Z2270,Z2270⟩,⟨(R Z3258 u111 111),(R (R (R Z6878 u46 46) u110 110) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z793,(R (R Z4868 u78 78) u109 109),(R (R Z7799 u46 46) u110 110),Z793⟩,⟨Z1746,(R Z5295 u124 124),Z1746,Z1746⟩,⟨Z2608,Z5778,Z2608,Z2608⟩,⟨Z3550,Z7068,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R Z7292 u64 64),(R u68 Z172 68)⟩,⟨(R Z1070 u86 86),(R Z4997 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z6274,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z384 u88 88),(R Z4118 u15 15),(R Z7467 u64 64),(R Z384 u88 88)⟩,⟨Z1331,(R (R (R Z5090 u27 27) u86 86) u91 91),Z1331,Z1331⟩,⟨(R Z2161 u46 46),(R (R Z5508 u27 27) u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2982 121),Z6738,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4784 u27 27) u78 78) u91 91),Z7713,(R u68 Z592 68)⟩,⟨Z1520,(R (R Z5210 u27 27) u91 91),Z1520,Z1520⟩,⟨Z2321,(R Z5699 u124 124),Z2321,Z2321⟩,⟨Z3337,Z6933,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4891 u78 78) u124 124),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5318 u27 27) u91 91),Z1790,Z1790⟩,⟨Z2666,(R Z5804 u124 124),Z2666,Z2666⟩,⟨Z3614,Z7119,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7161,(R u1 Z14 1)⟩,⟨Z924,(R (R (R Z4917 u15 15) u86 86) u120 120),Z924,Z924⟩,⟨(R u4 Z1836 4),(R Z5360 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z5838,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z248,Z3866,(R Z7367 u111 111),Z248⟩,⟨(R Z1178 u88 88),(R Z5028 u15 15),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R Z2029 u111 111),(R (R (R Z5460 u27 27) u91 91) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),Z6426,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z459,Z4604,(R Z7521 u64 64),Z459⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5114 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2212,(R Z5548 u124 124),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6790 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z669,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R (R Z7744 u46 46) u110 110),Z669⟩,⟨(R u32 Z1607 32),Z5247,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5725 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,(R (R Z7005 u46 46) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7200,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4940 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),Z5385,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),(R Z5866 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z316,Z3950,(R (R Z7407 u46 46) u110 110),Z316⟩,⟨(R u121 Z1271 121),(R (R Z5052 u15 15) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2061,Z2061⟩,⟨(R u121 Z2934 121),(R (R Z6614 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4745 u15 15) u78 78),(R Z7596 u64 64),(R (R Z519 u15 15) u27 27)⟩,⟨Z1484,(R (R Z5149 u86 86) u109 109),Z1484,Z1484⟩,⟨Z2243,Z5586,Z2243,Z2243⟩,⟨(R Z3209 u110 110),(R (R Z6844 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4846 u78 78) u124 124),(R Z7781 u64 64),(R Z755 u111 111)⟩,⟨(R u65 Z1698 65),(R Z5277 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5751 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,Z7042,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R Z7254 u111 111),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4964 u15 15) u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R (R Z5412 u120 120) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2759 53),Z6114,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4061 u15 15) u27 27) u91 91),(R (R Z7449 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1315,(R Z5072 u86 86),Z1315,Z1315⟩,⟨(R u121 Z2112 121),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4766 u78 78) u86 86),(R (R Z7693 u46 46) u110 110),(R u4 Z563 4)⟩,⟨Z1508,(R (R Z5179 u86 86) u120 120),Z1508,Z1508⟩,⟨Z2281,Z5679,Z2281,Z2281⟩,⟨(R Z3263 u111 111),(R Z6883 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z4873 u78 78) u124 124),Z7806,(R (R Z808 u78 78) u96 96)⟩,⟨Z1755,(R Z5303 u120 120),Z1755,Z1755⟩,⟨Z2623,(R Z5785 u120 120),Z2623,Z2623⟩,⟨Z3564,Z7075,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3826,Z7305,(R u1 Z176 1)⟩,⟨(R u24 Z1088 24),(R Z5001 u15 15),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1986,(R (R Z5443 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u53 Z2819 53),Z6306,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4130 u27 27) u86 86) u91 91),(R (R Z7475 u46 46) u110 110),(R u1 Z395 1)⟩,⟨Z1338,(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),Z1338,Z1338⟩,⟨Z2176,(R Z5528 u120 120),Z2176,Z2176⟩,⟨(R u57 Z3002 57),(R (R Z6744 u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z637,(R (R Z4791 u78 78) u109 109),(R Z7720 u111 111),Z637⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5214 u27 27) u91 91) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2406,(R Z5704 u120 120),Z2406,Z2406⟩,⟨Z3352,(R Z6945 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z879,(R (R Z4899 u78 78) u120 120),Z7835,Z879⟩,⟨Z1803,(R (R Z5322 u27 27) u91 91),Z1803,Z1803⟩,⟨Z2672,(R (R Z5811 u120 120) u124 124),Z2672,Z2672⟩,⟨Z3635,(R Z7127 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R (R Z7168 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z4921 u15 15),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5365 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R Z5849 u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z3875,(R Z7385 u111 111),Z254⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2036,(R (R Z5464 u27 27) u91 91),Z2036,Z2036⟩,⟨(R u57 Z2918 57),Z6494,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z466,Z4707,(R Z7530 u64 64),Z466⟩,⟨Z1464,(R (R Z5135 u86 86) u124 124),Z1464,Z1464⟩,⟨Z2223,Z5557,Z2223,Z2223⟩,⟨Z3158,(R (R Z6802 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z733,(R (R Z4822 u78 78) u120 120),Z7754,Z733⟩,⟨(R u32 Z1612 32),Z5256,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2500,(R Z5730 u109 109),Z2500,Z2500⟩,⟨Z3422,(R (R Z7012 u46 46) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R (R Z7211 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4951 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R Z5390 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z5970,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,(R (R Z3976 u15 15) u78 78),Z7416,Z323⟩,⟨Z1288,(R Z5056 u15 15),Z1288,Z1288⟩,⟨(R Z2077 u120 120),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2938 121),(R Z6642 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4750 u15 15) u78 78),(R Z7604 u64 64),(R Z540 u91 91)⟩,⟨Z1496,(R (R Z5157 u86 86) u109 109),Z1496,Z1496⟩,⟨Z2254,(R Z5659 u120 120),Z2254,Z2254⟩,⟨(R Z3233 u64 64),(R Z6853 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4855 u78 78) u120 120),(R (R Z7787 u46 46) u110 110),(R u32 Z770 32)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2582,(R Z5758 u124 124),Z2582,Z2582⟩,⟨Z3493,Z7051,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7264 u64 64),(R u68 Z161 68)⟩,⟨(R u53 Z1039 53),(R (R Z4975 u15 15) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1966,(R Z5416 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z6162,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4076 u15 15),Z7455,(R u4 Z352 4)⟩,⟨Z1320,(R Z5078 u86 86),Z1320,Z1320⟩,⟨(R u121 Z2125 121),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),Z6716,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4773 u78 78),Z7699,(R u68 Z577 68)⟩,⟨(R u32 Z1512 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2292 u124 124),(R Z5686 u109 109),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z6897 u46 46) u110 110),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4877 u78 78) u109 109),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u1 Z817 1)⟩,⟨Z1763,(R Z5308 u120 120),Z1763,Z1763⟩,⟨Z2644,(R (R Z5792 u109 109) u120 120),Z2644,Z2644⟩,⟨Z3586,(R Z7079 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3830,(R (R Z7328 u46 46) u110 110),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z5008 u15 15) u120 120),Z1129,Z1129⟩,⟨Z2004,(R (R Z5448 u27 27) u91 91),Z2004,Z2004⟩,⟨(R u117 Z2843 117),(R (R Z6334 u46 46) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4329 u27 27) u91 91),(R (R Z7479 u46 46) u110 110),(R u65 Z418 65)⟩,⟨(R u32 Z1405 32),(R (R (R (R Z5098 u27 27) u86 86) u91 91) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2183 u110 110),Z5532,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3036 121),Z6753,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4797 u78 78),(R Z7724 u111 111),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2413,Z5711,Z2413,Z2413⟩,⟨Z3359,(R Z6968 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z888,(R (R Z4904 u15 15) u86 86),(R (R (R Z7839 u46 46) u64 64) u110 110),Z888⟩,⟨Z1814,(R (R Z5326 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2678,(R (R Z5819 u109 109) u120 120),Z2678,Z2678⟩,⟨Z3645,(R Z7134 u111 111),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3674,Z7143,(R u1 Z6 1)⟩,⟨Z905,(R (R Z4910 u15 15) u86 86),(R (R (R Z7845 u46 46) u64 64) u110 110),Z905⟩,⟨(R u4 Z1822 4),(R Z5336 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2684,(R Z5827 u109 109),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R Z7352 u64 64),(R u65 Z214 65)⟩,⟨Z1166,(R Z5020 u15 15),Z1166,Z1166⟩,⟨Z2016,(R (R Z5453 u27 27) u91 91),Z2016,Z2016⟩,⟨(R u117 Z2848 117),Z6374,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4356 u27 27) u91 91) u120 120),(R (R Z7487 u64 64) u111 111),(R u65 Z428 65)⟩,⟨(R u32 Z1413 32),(R Z5104 u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2188 u110 110),(R Z5538 u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3073 u64 64),(R (R Z6775 u46 46) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z655,(R (R (R Z4803 u27 27) u78 78) u91 91),(R (R Z7731 u64 64) u111 111),Z655⟩,⟨Z1594,Z5226,Z1594,Z1594⟩,⟨Z2459,Z5718,Z2459,Z2459⟩,⟨Z3378,(R (R Z6988 u46 46) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7173,(R u65 Z30 65)⟩,⟨Z966,(R (R Z4929 u15 15) u109 109),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5374 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z5858 u120 120),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3880,(R (R Z7393 u46 46) u110 110),Z281⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5042 u15 15),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2052,(R (R (R Z5470 u27 27) u91 91) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6538,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4737 u15 15) u78 78),(R (R Z7562 u46 46) u110 110),(R Z488 u78 78)⟩,⟨Z1473,(R (R Z5140 u86 86) u109 109),Z1473,Z1473⟩,⟨(R Z2236 u111 111),(R Z5564 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3183 u46 46),Z6829,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z742,(R Z4839 u78 78),(R Z7760 u111 111),Z742⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5262,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R Z2505 u111 111),Z5738,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3430,(R (R Z7027 u46 46) u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3757,Z7241,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u109 109),Z5403,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2752 117),(R (R Z6014 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z332,(R Z4021 u78 78),Z7438,Z332⟩,⟨Z1300,(R Z5062 u86 86),Z1300,Z1300⟩,⟨(R Z2082 u120 120),(R (R (R Z5487 u27 27) u91 91) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2943 121),Z6666,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4756 u78 78) u86 86),(R (R Z7631 u64 64) u111 111),(R u4 Z548 4)⟩,⟨(R u32 Z1501 32),(R (R Z5166 u86 86) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2267,Z5667,Z2267,Z2267⟩,⟨Z3244,(R Z6871 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4865 u78 78) u124 124),(R Z7794 u111 111),(R u32 Z777 32)⟩,⟨Z1738,(R Z5290 u109 109),Z1738,Z1738⟩,⟨Z2602,Z5774,Z2602,Z2602⟩,⟨Z3503,(R (R Z7064 u46 46) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R (R (R Z7287 u46 46) u110 110) u111 111),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R Z4994 u15 15) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1974 u110 110),(R (R (R Z5423 u27 27) u91 91) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2806,(R Z6222 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4108 u15 15) u120 120),Z7462,(R u68 Z371 68)⟩,⟨Z1328,(R Z5086 u86 86),Z1328,Z1328⟩,⟨Z2151,(R (R (R Z5505 u27 27) u91 91) u120 120),Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6732,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4780 u78 78) u120 120),(R (R Z7708 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1517,(R Z5200 u109 109),Z1517,Z1517⟩,⟨(R Z2318 u46 46),(R Z5695 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),(R Z4888 u78 78),(R Z7822 u64 64),(R u65 Z843 65)⟩,⟨Z1787,(R (R Z5315 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2660,Z5801,Z2660,Z2660⟩,⟨Z3595,Z7093,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3683,Z7156,(R u1 Z11 1)⟩,⟨(R Z915 u86 86),(R (R Z4914 u15 15) u86 86),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5355 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z5835 u109 109) u124 124),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z228,Z3861,(R Z7359 u111 111),Z228⟩,⟨Z1175,(R (R Z5025 u15 15) u120 120),Z1175,Z1175⟩,⟨Z2026,(R (R Z5457 u27 27) u91 91),Z2026,Z2026⟩,⟨(R u24 Z2869 24),Z6394,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨Z440,(R Z4573 u120 120),Z7516,Z440⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5108 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2198,(R Z5543 u109 109),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6787,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z663,(R (R (R Z4807 u27 27) u78 78) u91 91),Z7736,Z663⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5232 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5722 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3385,(R Z6998 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7196,(R u65 Z34 65)⟩,⟨Z970,(R (R Z4934 u15 15) u124 124),Z970,Z970⟩,⟨Z1871,Z5381,Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R (R Z5863 u120 120) u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3884,Z7400,(R Z306 u15 15)⟩,⟨(R Z1256 u27 27),(R (R Z5048 u15 15) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2057,(R (R Z5475 u27 27) u91 91),Z2057,Z2057⟩,⟨(R u121 Z2931 121),Z6562,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4742 u15 15) u78 78),(R (R Z7584 u46 46) u110 110),(R (R Z514 u15 15) u27 27)⟩,⟨Z1478,(R (R Z5145 u86 86) u124 124),Z1478,Z1478⟩,⟨(R Z2240 u111 111),(R Z5582 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3206,(R Z6838 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z752,(R Z4843 u78 78),(R (R Z7767 u64 64) u111 111),Z752⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5747 u120 120) u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R (R Z7035 u64 64) u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R Z7245 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),(R Z5408 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2756 53),(R (R Z6086 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4052 u15 15) u86 86),(R Z7443 u64 64),(R u4 Z339 4)⟩,⟨Z1311,(R (R Z5069 u86 86) u120 120),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R (R Z5493 u27 27) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z6682,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4763 u78 78) u86 86),Z7690,(R u4 Z557 4)⟩,⟨Z1505,(R (R Z5170 u86 86) u109 109),Z1505,Z1505⟩,⟨Z2272,(R Z5676 u120 120),Z2272,Z2272⟩,⟨Z3259,(R (R Z6879 u46 46) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4869 u78 78),Z7801,(R (R Z805 u78 78) u96 96)⟩,⟨Z1749,Z5298,Z1749,Z1749⟩,⟨Z2610,(R Z5779 u120 120),Z2610,Z2610⟩,⟨Z3553,Z7071,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3808,Z7297,(R u68 Z173 68)⟩,⟨(R u24 Z1077 24),(R (R Z4998 u15 15) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1978,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1978,Z1978⟩,⟨(R u53 Z2810 53),(R (R Z6278 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,(R Z4119 u15 15),Z7468,Z387⟩,⟨Z1335,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1335,Z1335⟩,⟨Z2164,Z5521,Z2164,Z2164⟩,⟨Z2999,Z6740,Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4785 u78 78),(R (R Z7714 u46 46) u110 110),Z599⟩,⟨Z1533,(R (R Z5211 u27 27) u91 91),Z1533,Z1533⟩,⟨Z2402,Z5701,Z2402,Z2402⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4894 u78 78) u120 120),(R (R Z7831 u64 64) u111 111),(R u65 Z854 65)⟩,⟨Z1796,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1796,Z1796⟩,⟨Z2667,Z5806,Z2667,Z2667⟩,⟨Z3619,Z7122,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R Z7162 u64 64),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4918 u15 15) u86 86) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z5362,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z5839 u120 120),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z249,Z3868,(R (R Z7373 u46 46) u110 110),Z249⟩,⟨(R Z1179 u88 88),(R (R Z5029 u15 15) u109 109),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2030,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2914 57),Z6430,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z461,(R Z4608 u120 120),Z7525,Z461⟩,⟨Z1447,(R Z5127 u86 86),Z1447,Z1447⟩,⟨Z2215,Z5550,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6791,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4811 u27 27) u78 78) u91 91),(R (R Z7750 u46 46) u110 110),(R Z676 u46 46)⟩,⟨(R u32 (R u24 Z1608 24) 32),Z5248,(R u32 (R u24 Z1608 24) 32),(R u32 (R u24 Z1608 24) 32)⟩,⟨Z2497,(R Z5726 u109 109),Z2497,Z2497⟩,⟨Z3415,(R Z7006 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7201 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4943 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R Z5386 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2742 117),(R Z5867 u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z317,Z3954,Z7409,Z317⟩,⟨(R u121 Z1279 121),(R (R Z5053 u15 15) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2065,(R (R Z5479 u27 27) u91 91),Z2065,Z2065⟩,⟨(R u121 Z2935 121),Z6630,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z523,(R (R Z4746 u15 15) u78 78),(R (R Z7601 u46 46) u110 110),Z523⟩,⟨Z1485,(R (R Z5153 u86 86) u120 120),Z1485,Z1485⟩,⟨Z2245,Z5654,Z2245,Z2245⟩,⟨Z3211,(R Z6845 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z756 u111 111),(R Z4849 u78 78),(R (R Z7783 u46 46) u110 110),(R Z756 u111 111)⟩,⟨(R u65 Z1700 65),Z5279,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z5753 u109 109),Z2560,Z2560⟩,⟨Z3475,Z7044,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,Z7255,(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4965 u15 15) u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,(R Z5413 u120 120),Z1957,Z1957⟩,⟨(R u53 Z2760 53),Z6142,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u24 (R u4 Z346 4) 24),(R (R (R Z4063 u15 15) u27 27) u91 91),(R Z7450 u111 111),(R u24 (R u4 Z346 4) 24)⟩,⟨Z1316,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1316,Z1316⟩,⟨(R u121 Z2117 121),(R (R Z5497 u27 27) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2951 57),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4767 u78 78) u86 86),(R Z7694 u111 111),(R u4 Z564 4)⟩,⟨Z1509,(R (R Z5183 u86 86) u120 120),Z1509,Z1509⟩,⟨(R Z2289 u124 124),(R Z5681 u109 109),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3293,Z6886,Z3293,Z3293⟩⟩,⟨⟨(R Z809 u96 96),(R Z4874 u78 78),Z7810,(R Z809 u96 96)⟩,⟨Z1760,(R Z5304 u124 124),Z1760,Z1760⟩,⟨Z2634,(R Z5786 u124 124),Z2634,Z2634⟩,⟨Z3566,Z7076,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3827,(R Z7306 u64 64),(R u1 Z180 1)⟩,⟨(R u24 Z1090 24),(R Z5003 u15 15),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z1995,(R (R Z5444 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6310,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4240 u120 120),(R Z7476 u111 111),(R u1 Z398 1)⟩,⟨Z1339,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1339,Z1339⟩,⟨Z2177,(R Z5529 u124 124),Z2177,Z2177⟩,⟨(R u57 Z3010 57),(R Z6745 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z639,(R Z4793 u78 78),Z7721,Z639⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5215 u27 27) u91 91),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2407,(R Z5705 u124 124),Z2407,Z2407⟩,⟨Z3353,(R (R Z6955 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z882,(R (R Z4900 u78 78) u120 120),(R Z7836 u64 64),Z882⟩,⟨Z1805,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1805,Z1805⟩,⟨Z2673,(R Z5813 u120 120),Z2673,Z2673⟩,⟨Z3641,Z7128,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7169 u46 46) u64 64) u110 110),(R u65 Z24 65)⟩,⟨Z944,(R (R (R Z4922 u15 15) u27 27) u91 91),Z944,Z944⟩,⟨(R u68 Z1853 68),(R Z5369 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z5851 u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3876,Z7386,(R (R Z275 u78 78) u86 86)⟩,⟨(R u24 Z1186 24),(R (R Z5035 u15 15) u109 109),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2038,(R (R (R Z5465 u27 27) u91 91) u109 109),Z2038,Z2038⟩,⟨(R u57 Z2920 57),Z6514,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z470,(R Z4721 u124 124),Z7537,Z470⟩,⟨Z1469,(R Z5136 u86 86),Z1469,Z1469⟩,⟨Z2224,Z5558,Z2224,Z2224⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6803 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z734,(R (R Z4823 u78 78) u124 124),(R (R Z7755 u46 46) u110 110),Z734⟩,⟨(R u32 (R u24 Z1614 24) 32),Z5258,(R u32 (R u24 Z1614 24) 32),(R u32 (R u24 Z1614 24) 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5731 u109 109),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3424,(R (R Z7018 u46 46) u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,Z7220,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 (R u4 Z987 4) 24),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,⟨(R u117 Z1903 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z5974,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z327,(R (R Z3979 u78 78) u86 86),(R (R Z7419 u46 46) u110 110),Z327⟩,⟨Z1290,(R Z5057 u86 86),Z1290,Z1290⟩,⟨Z2078,(R (R (R Z5483 u27 27) u91 91) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2939 121),Z6646,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z541,(R (R Z4751 u78 78) u86 86),(R (R Z7619 u46 46) u110 110),Z541⟩,⟨Z1497,(R (R Z5161 u86 86) u120 120),Z1497,Z1497⟩,⟨Z2258,(R Z5660 u124 124),Z2258,Z2258⟩,⟨(R Z3234 u64 64),Z6854,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z771,(R Z4858 u78 78),(R Z7790 u64 64),Z771⟩,⟨Z1720,Z5284,Z1720,Z1720⟩,⟨Z2585,Z5760,Z2585,Z2585⟩,⟨Z3495,(R Z7052 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R (R Z7274 u46 46) u110 110),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z4977 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1969,(R (R Z5419 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z6206,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u24 (R u4 Z353 4) 24),(R Z4080 u15 15),(R (R Z7457 u46 46) u110 110),(R u24 (R u4 Z353 4) 24)⟩,⟨Z1322,(R Z5079 u86 86),Z1322,Z1322⟩,⟨(R Z2131 u109 109),(R (R Z5501 u27 27) u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2955 57),Z6718,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4774 u78 78),(R (R Z7701 u46 46) u110 110),(R u68 Z580 68)⟩,⟨(R u32 Z1513 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2293 u124 124),Z5687,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6899,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4879 u78 78) u109 109) u120 120),(R (R Z7816 u64 64) u111 111),(R u1 Z819 1)⟩,⟨Z1764,(R Z5309 u120 120),Z1764,Z1764⟩,⟨Z2645,(R (R Z5793 u109 109) u124 124),Z2645,Z2645⟩,⟨Z3589,Z7080,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3833,Z7343,(R u65 Z207 65)⟩,⟨(R u24 Z1130 24),(R (R Z5009 u15 15) u124 124),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2007,(R (R Z5449 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R (R Z6336 u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4333 u27 27) u91 91),(R Z7482 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1406 32),(R (R (R (R Z5099 u27 27) u86 86) u91 91) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2184 u110 110),Z5533,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3037 121),(R (R Z6760 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4798 u78 78),(R Z7726 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,(R Z5713 u120 120),Z2415,Z2415⟩,⟨Z3372,(R Z6970 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z890,(R (R Z4905 u15 15) u86 86),(R (R Z7841 u64 64) u111 111),Z890⟩,⟨Z1815,Z5328,Z1815,Z1815⟩,⟨Z2679,(R (R Z5820 u109 109) u124 124),Z2679,Z2679⟩,⟨Z3647,Z7135,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R (R Z7148 u46 46) u110 110),(R u1 Z7 1)⟩,⟨(R Z911 u86 86),(R (R Z4911 u15 15) u86 86),(R (R Z7847 u64 64) u111 111),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5337 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,(R (R (R Z5832 u109 109) u120 120) u124 124),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z218 65),Z3858,Z7353,(R u65 Z218 65)⟩,⟨Z1167,(R (R Z5021 u15 15) u109 109),Z1167,Z1167⟩,⟨Z2022,(R (R Z5454 u27 27) u91 91),Z2022,Z2022⟩,⟨(R Z2857 u120 120),Z6378,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4367 u27 27) u91 91),(R Z7488 u64 64),(R u65 Z430 65)⟩,⟨(R Z1418 u27 27),(R Z5105 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2189,Z5540,Z2189,Z2189⟩,⟨(R Z3074 u64 64),(R Z6778 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z7732 u64 64),Z657⟩,⟨Z1595,(R Z5227 u109 109),Z1595,Z1595⟩,⟨Z2461,Z5719,Z2461,Z2461⟩,⟨Z3380,(R Z6989 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R (R Z7184 u46 46) u110 110),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4930 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),Z5376,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z5859 u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3881,(R (R (R Z7394 u46 46) u64 64) u110 110),(R Z302 u15 15)⟩,⟨(R u24 Z1205 24),(R (R Z5043 u15 15) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2053,(R (R Z5471 u27 27) u91 91),Z2053,Z2053⟩,⟨(R u57 Z2928 57),Z6546,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4739 u15 15) u78 78),(R (R (R Z7563 u46 46) u64 64) u110 110),(R Z491 u78 78)⟩,⟨Z1474,(R Z5141 u86 86),Z1474,Z1474⟩,⟨(R Z2237 u111 111),(R Z5565 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,Z6831,Z3197,Z3197⟩⟩,⟨⟨Z743,(R Z4840 u78 78),(R (R (R Z7763 u46 46) u110 110) u111 111),Z743⟩,⟨(R (R u32 Z1629 32) u64 64),Z5263,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2506 u110 110),(R Z5739 u120 120),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3446,(R (R (R Z7031 u46 46) u110 110) u111 111),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,Z7242,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z5404 u120 120),Z1924,Z1924⟩,⟨Z2753,(R (R Z6016 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z333,(R Z4027 u78 78),(R (R Z7440 u46 46) u110 110),Z333⟩,⟨Z1302,(R Z5064 u86 86),Z1302,Z1302⟩,⟨Z2083,(R (R Z5488 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R Z6670 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4757 u78 78) u86 86),(R Z7632 u64 64),(R u4 Z551 4)⟩,⟨(R u32 Z1502 32),(R (R Z5167 u86 86) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2268,(R Z5669 u124 124),Z2268,Z2268⟩,⟨Z3246,(R Z6873 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z780 u15 15),(R Z4866 u78 78),(R (R Z7795 u64 64) u111 111),(R Z780 u15 15)⟩,⟨Z1743,(R Z5291 u109 109),Z1743,Z1743⟩,⟨Z2605,(R Z5775 u120 120),Z2605,Z2605⟩,⟨Z3505,Z7066,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3801,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4995 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),(R (R Z5425 u27 27) u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2807 53),Z6226,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4112 u15 15) u124 124),(R (R Z7464 u46 46) u110 110),(R u68 Z373 68)⟩,⟨Z1329,(R Z5087 u86 86),Z1329,Z1329⟩,⟨(R Z2157 u46 46),(R (R (R Z5506 u27 27) u91 91) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2980 121),Z6733,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4781 u78 78) u124 124),(R Z7711 u64 64),(R u68 Z589 68)⟩,⟨Z1518,(R Z5204 u120 120),Z1518,Z1518⟩,⟨(R Z2319 u46 46),Z5697,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3331,Z6923,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),(R Z4889 u78 78),(R Z7826 u64 64),(R u65 Z845 65)⟩,⟨Z1788,(R (R Z5316 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2661,Z5802,Z2661,Z2661⟩,⟨Z3596,Z7098,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R (R Z7159 u46 46) u110 110),(R u1 Z12 1)⟩,⟨(R Z916 u86 86),(R (R Z4915 u15 15) u86 86),(R (R (R Z7851 u46 46) u64 64) u110 110),(R Z916 u86 86)⟩,⟨(R u4 Z1833 4),Z5357,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u120 120),(R (R Z5836 u109 109) u124 124),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z238,Z3862,(R Z7361 u64 64),Z238⟩,⟨(R Z1176 u88 88),(R (R Z5026 u15 15) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2027 u111 111),(R (R Z5458 u27 27) u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2871,Z6418,Z2871,Z2871⟩⟩,⟨⟨Z450,(R Z4575 u120 120),(R (R Z7518 u46 46) u110 110),Z450⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5111 u86 86) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2207,Z5545,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6788,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z664,(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R Z7737 u46 46) u110 110),Z664⟩,⟨(R (R Z1602 u91 91) u96 96),Z5233,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5723,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3386,Z6999,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7197,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4935 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z5382 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),(R Z5864 u120 120),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z310,Z3885,Z7401,Z310⟩,⟨(R u121 Z1268 121),(R Z5050 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R (R Z5476 u27 27) u91 91),Z2058,Z2058⟩,⟨(R u121 Z2932 121),(R (R Z6586 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4743 u15 15) u78 78) u109 109),Z7586,(R Z515 u15 15)⟩,⟨Z1479,(R Z5146 u86 86),Z1479,Z1479⟩,⟨(R Z2241 u111 111),(R Z5583 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3207 u110 110),Z6839,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4844 u78 78),(R Z7768 u64 64),(R Z753 u111 111)⟩,⟨(R u65 Z1692 65),Z5267,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5748 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R Z7036 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R Z7247 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1018 u88 88),(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1949 u46 46),(R Z5409 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2757 53),Z6094,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u24 (R u4 Z340 4) 24),(R Z4053 u15 15),Z7447,(R u24 (R u4 Z340 4) 24)⟩,⟨Z1313,(R (R Z5070 u86 86) u124 124),Z1313,Z1313⟩,⟨(R u57 Z2100 57),(R (R Z5494 u27 27) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4764 u78 78) u86 86) u120 120),Z7691,(R u4 Z560 4)⟩,⟨Z1506,(R (R Z5171 u86 86) u109 109),Z1506,Z1506⟩,⟨Z2275,(R Z5677 u124 124),Z2275,Z2275⟩,⟨(R Z3260 u111 111),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z806 u78 78),(R Z4870 u78 78),(R Z7802 u64 64),(R Z806 u78 78)⟩,⟨Z1750,(R Z5299 u120 120),Z1750,Z1750⟩,⟨Z2611,(R Z5780 u124 124),Z2611,Z2611⟩,⟨Z3559,Z7072,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3809,Z7301,(R u68 Z174 68)⟩,⟨Z1082,(R (R Z4999 u15 15) u124 124),Z1082,Z1082⟩,⟨Z1982,(R (R Z5429 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6286,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4120 u15 15),(R (R Z7470 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1336,(R (R (R Z5092 u27 27) u86 86) u91 91),Z1336,Z1336⟩,⟨Z2166,Z5525,Z2166,Z2166⟩,⟨(R u57 Z3000 57),Z6742,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z609,(R Z4788 u78 78),(R Z7715 u111 111),Z609⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5212 u27 27) u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2403,(R (R Z5702 u120 120) u124 124),Z2403,Z2403⟩,⟨Z3341,Z6940,Z3341,Z3341⟩⟩,⟨⟨Z859,(R (R Z4895 u78 78) u124 124),(R Z7832 u64 64),Z859⟩,⟨Z1799,(R (R Z5320 u27 27) u91 91),Z1799,Z1799⟩,⟨Z2668,(R Z5807 u120 120),Z2668,Z2668⟩,⟨Z3620,(R (R Z7124 u46 46) u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R (R Z7163 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4919 u15 15) u86 86),Z940,Z940⟩,⟨(R u4 Z1838 4),Z5363,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z5843 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,Z3873,(R (R Z7379 u46 46) u110 110),Z250⟩,⟨(R Z1180 u88 88),(R (R Z5030 u15 15) u109 109),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2032,(R (R Z5462 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u57 Z2916 57),(R (R Z6434 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z462,Z4619,(R (R Z7527 u46 46) u110 110),Z462⟩,⟨Z1453,(R (R Z5130 u86 86) u109 109),Z1453,Z1453⟩,⟨Z2217,(R Z5551 u109 109),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4812 u27 27) u78 78) u91 91),Z7752,(R Z678 u46 46)⟩,⟨(R u32 Z1609 32),Z5251,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2498,(R (R Z5728 u109 109) u120 120),Z2498,Z2498⟩,⟨Z3417,Z7007,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,Z7204,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 (R u4 Z982 4) 24),(R (R Z4948 u15 15) u120 120),(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,⟨(R u53 Z1888 53),(R Z5387 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R (R Z5869 u120 120) u124 124),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z321,(R Z3958 u120 120),(R Z7410 u64 64),Z321⟩,⟨(R u121 Z1280 121),(R (R Z5054 u15 15) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R (R Z5480 u27 27) u91 91),Z2067,Z2067⟩,⟨(R u121 Z2936 121),Z6634,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z526,(R (R (R Z4747 u15 15) u78 78) u120 120),(R Z7602 u111 111),Z526⟩,⟨Z1487,(R (R Z5154 u86 86) u124 124),Z1487,Z1487⟩,⟨Z2247,(R Z5655 u109 109),Z2247,Z2247⟩,⟨Z3231,(R Z6847 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4851 u78 78) u109 109),(R Z7784 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1703 65),(R Z5281 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5755,Z2576,Z2576⟩,⟨Z3488,Z7048,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7256 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R Z4967 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1962,(R Z5414 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2761 53),Z6150,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4064 u15 15) u27 27) u91 91),Z7451,(R u4 Z347 4)⟩,⟨Z1317,(R Z5074 u86 86),Z1317,Z1317⟩,⟨(R u121 Z2119 121),(R (R Z5498 u27 27) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4769 u27 27) u78 78) u91 91),Z7695,(R u4 Z566 4)⟩,⟨Z1510,(R (R Z5184 u86 86) u124 124),Z1510,Z1510⟩,⟨Z2290,(R (R Z5683 u109 109) u120 120),Z2290,Z2290⟩,⟨(R (R Z3311 u120 120) u124 124),Z6888,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4875 u78 78),(R (R (R Z7812 u46 46) u110 110) u111 111),(R (R Z810 u78 78) u96 96)⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨Z2635,(R Z5787 u124 124),Z2635,Z2635⟩,⟨Z3568,Z7077,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3828,(R (R Z7316 u46 46) u110 110),(R u1 Z186 1)⟩,⟨Z1093,(R (R Z5004 u15 15) u109 109),Z1093,Z1093⟩,⟨Z1998,(R (R Z5445 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6318,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4245,Z7477,(R u1 Z404 1)⟩,⟨Z1340,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1340,Z1340⟩,⟨Z2178,Z5530,Z2178,Z2178⟩,⟨(R u57 Z3011 57),(R Z6747 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4795 u78 78) u120 120),(R Z7722 u64 64),(R Z646 u78 78)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5216 u27 27) u91 91),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2409,(R Z5706 u124 124),Z2409,Z2409⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨Z885,(R (R Z4901 u78 78) u124 124),(R (R (R Z7837 u46 46) u110 110) u111 111),Z885⟩,⟨Z1808,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1808,Z1808⟩,⟨Z2675,(R Z5814 u124 124),Z2675,Z2675⟩,⟨Z3642,Z7131,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7170 u111 111),(R u65 Z25 65)⟩,⟨Z947,(R Z4925 u15 15),Z947,Z947⟩,⟨(R u68 Z1854 68),(R Z5370 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z5854 u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3877,(R Z7387 u64 64),(R Z277 u86 86)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5036 u15 15),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2040,(R (R Z5467 u27 27) u91 91),Z2040,Z2040⟩,⟨(R u57 Z2921 57),(R (R Z6518 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z476,(R (R (R Z4733 u15 15) u78 78) u86 86),(R (R Z7553 u46 46) u110 110),Z476⟩,⟨Z1470,(R Z5137 u86 86),Z1470,Z1470⟩,⟨Z2225,(R Z5560 u109 109),Z2225,Z2225⟩,⟨(R Z3180 u64 64),(R Z6805 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z736,(R Z4824 u78 78),(R Z7756 u111 111),Z736⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5259,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R (R Z2502 u110 110) u111 111),Z5732,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3425,(R Z7021 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R (R Z7223 u46 46) u110 110),Z88⟩,⟨(R u24 (R u4 Z989 4) 24),(R (R (R Z4954 u15 15) u27 27) u91 91),(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,⟨(R u117 Z1907 117),(R Z5396 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z5990,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z328,(R (R (R Z3989 u27 27) u78 78) u91 91),Z7421,Z328⟩,⟨Z1294,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1294,Z1294⟩,⟨(R Z2079 u120 120),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2940 121),Z6654,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4752 u78 78) u86 86),(R Z7622 u64 64),(R Z543 u91 91)⟩,⟨Z1498,(R (R Z5162 u86 86) u124 124),Z1498,Z1498⟩,⟨Z2263,Z5661,Z2263,Z2263⟩,⟨(R Z3235 u64 64),(R (R Z6859 u46 46) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4859 u78 78),(R (R (R Z7791 u46 46) u110 110) u111 111),(R u32 Z772 32)⟩,⟨Z1726,(R Z5286 u109 109),Z1726,Z1726⟩,⟨Z2598,(R Z5761 u109 109),Z2598,Z2598⟩,⟨Z3496,Z7053,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R (R Z7279 u46 46) u110 110),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z4978 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1971 u110 110),(R (R Z5420 u27 27) u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z6210,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4088 u15 15),(R Z7458 u111 111),(R u68 Z361 68)⟩,⟨Z1325,(R (R Z5080 u86 86) u109 109),Z1325,Z1325⟩,⟨Z2136,(R (R Z5502 u27 27) u91 91),Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z6722,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4776 u78 78) u109 109),(R Z7702 u111 111),(R u68 Z581 68)⟩,⟨(R u32 Z1514 32),(R (R Z5193 u27 27) u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2294 u124 124),Z5692,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z6904,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4880 u78 78) u109 109) u124 124),(R Z7817 u64 64),(R u1 Z823 1)⟩,⟨Z1765,(R Z5310 u124 124),Z1765,Z1765⟩,⟨Z2647,(R Z5794 u109 109),Z2647,Z2647⟩,⟨Z3591,(R Z7081 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3835,Z7345,(R u65 Z208 65)⟩,⟨(R u24 Z1134 24),(R Z5011 u15 15),(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨Z2009,(R (R (R Z5450 u27 27) u91 91) u120 120),Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z6342,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4349 u27 27) u91 91),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u65 Z422 65)⟩,⟨(R u32 Z1407 32),(R (R (R Z5100 u27 27) u86 86) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2185 u110 110),(R Z5534 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3039 121),Z6764,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R (R Z7727 u46 46) u110 110) u111 111),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R (R Z5220 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2418,(R Z5714 u124 124),Z2418,Z2418⟩,⟨Z3373,Z6982,Z3373,Z3373⟩⟩,⟨⟨Z892,(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),(R Z7842 u64 64),Z892⟩,⟨Z1816,Z5330,Z1816,Z1816⟩,⟨Z2680,(R Z5822 u109 109),Z2680,Z2680⟩,⟨Z3651,(R Z7136 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37019 ok37019)
