import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29781 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 9298086849239174463532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1022431475763118118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056363) (lf 7305739405685070168100) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 954857688062918700) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 138550545711156) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920480632667160590) (lf 15571116136) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023651) (lf 999913479236878398) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1135019265209892940) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 999903580410855438) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 208915598884972)) (node (node (lf 156132597465100) (lf 12482723868) (lf 156132597465100) (lf 156132597465100)) (node (lf 4228341791) (lf 1022401787740766228) (lf 4228341791) (lf 4228341791)) (node (lf 1859779) (lf 891800697484918810) (lf 1859779) (lf 1859779)) (lf 3440941))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 6862999539014284247086) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1022421581366280248) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 12617826342) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 927837189676056622) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 963883575726948406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 10738565132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852433461) (lf 122060556402776) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 14362386518) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 14227865684) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 882793497827508244) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 122606352326799) (lf 1144031961552699420) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015911243935) (lf 124809334931478) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074083391570215076) (lf 122060555894810) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309881))) (node (node (node (lf 581639) (lf 8925921308) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 9298086850338686091310) (lf 3154485291) (lf 3154485291)) (node (lf 927853687049044106) (lf 1022425979815510078) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 108863462883376) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198828687) (lf 12080685108) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 16912449590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 941365585509941392) (lf 14899314700) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986798647)) (node (node (lf 1677910037) (lf 1035953267547095140) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 16912449632) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 122060555845652) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178765)) (node (node (lf 8191210140627843072142) (lf 9371756724247253647390) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4765294659) (lf 124806382223408) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 1044931881311469616) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227975))) (node (node (node (lf 1646725) (lf 954849991481524254) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 927840484519755828) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 124809469624400) (lf 130306960629957) (lf 130306960629957)) (node (lf 129757943038128) (lf 14899675192) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14026940559) (lf 139646903238710) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 963872581281824826) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 1044923084010487822) (lf 121510599237843) (lf 121510599237843)) (lf 135256306679992)) (node (node (lf 7969822190145161576596) (lf 1135001672419213340) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 1022418279878557708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699579599) (lf 846777895082197014) (lf 140202699579599) (lf 140202699579599)) (lf 3211543)) (node (node (lf 1351717) (lf 9371972897029367824414) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1022408385884373028) (lf 125908377247941) (lf 125908377247941)) (node (lf 909355) (lf 122059079548998) (lf 909355) (lf 909355)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 9298113870836938735660) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 990899681167441956) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 11543085063) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 9371972909123995729972) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 7231790286609372577804) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056403) (lf 14765506622) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 13825515598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 116562057658446) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 118756785979406) (lf 65426915254295) (lf 65426915254295)) (lf 1139548161054703804)) (node (node (lf 34636696870927) (lf 1144026463994478620) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 1130507970007253012) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 1044923084815794202) (lf 57731139018789) (lf 57731139018789)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 837765192095285294) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 124807321976894) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 104464745218086) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 11678031918) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1144027563506122806) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 990893082486964236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007221) (lf 1818844) (lf 2007221) (lf 2007221))) (node (node (lf 84022336846697872777953286) (lf 1089632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 6789140490831622602772) (lf 135804116066455) (lf 135804116066455)) (lf 3162371)) (node (node (lf 122606218076311) (lf 16912449564) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015844126878) (lf 1022407285701640218) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 792723705108496420) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473723))) (node (node (node (lf 1630343) (lf 113258757996572) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 9371900848231422787630) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 15235268670) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040927441) (lf 14765391920) (lf 16040927441) (lf 16040927441))) (node (node (lf 7600842271574581174406) (lf 1135006071070359604) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 138546787385398) (lf 1450033) (lf 1450033)) (node (lf 12470386349580669698066) (lf 990874390923231246) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 2023639)) (node (node (lf 5972893717) (lf 1144039658738401380) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957843482) (lf 139653278580836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564384969) (lf 738678309885607958) (lf 14564384969) (lf 14564384969)) (lf 3326221)) (node (node (lf 10805821592) (lf 102265185058846) (lf 10805821592) (lf 10805821592)) (node (lf 14161584323) (lf 124807321747518) (lf 14161584323) (lf 14161584323)) (node (lf 1908967) (lf 12349341752) (lf 1908967) (lf 1908967)) (lf 3490125))) (node (node (node (lf 1384601) (lf 1035914784640122910) (lf 1384601) (lf 1384601)) (node (lf 11068532857727317475340) (lf 102266661453876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 124809335472216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 13289095238) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 12483338298) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 138550948364346) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785941) (lf 990883187016384526) (lf 121510330785941) (lf 121510330785941)) (lf 134155989614776)) (node (node (lf 85231410240267290920763402) (lf 918833285130780700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021045) (lf 1022431474018287628) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943757518) (lf 990896381692985366) (lf 139652943757518) (lf 139652943757518)) (lf 3162395)) (node (node (lf 88255274414894044227608580) (lf 810742497369554988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670172895966150788) (lf 1022424878559035428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958125) (lf 13959954512) (lf 1958125) (lf 1958125)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 11543511084) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 1022421580829409328) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 990888686185218086) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 1035922481355735084) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 963872580610506806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 792721504743063564) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 14765555780) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 1035941173053407310) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 9371909873022863589454) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 127552879132686) (lf 119311441748119) (lf 119311441748119)) (lf 1720444884832141422)) (node (node (lf 88521357615255) (lf 113256140750876) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148527) (lf 15234924564) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 990893083426488346) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1144009971319881774) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 124808529936464) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 101166881374256) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044522893318) (lf 1035923580867362862) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 1135023662652096566) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 990896381021896716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16443547861)) (node (node (lf 118208171548823) (lf 15436128358) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 9372081013107238862932) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 990893083023835156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 105014031999119) (lf 1144040757645852700) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650795946142) (lf 1130507970409906202) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608413863) (lf 11007164452) (lf 128108608413863) (lf 128108608413863)) (lf 3375425))) (node (node (node (lf 1106053) (lf 125353251864604) (lf 1106053) (lf 1106053)) (node (lf 11745452195) (lf 138550143057966) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 1022435875957178438) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906709681) (lf 120958897029176) (lf 15906709681) (lf 15906709681))) (node (node (lf 3288473615) (lf 117656670355510) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 112162668904506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 747685508603494414) (lf 14430134467) (lf 14430134467)) (lf 16577798361)) (node (node (lf 12416393367) (lf 1144040758250029158) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 9371981942711529554020) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 855771900197453846) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260687)) (node (node (lf 2617548835) (lf 116558836432926) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 124809066578008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908965) (lf 1540256) (lf 1908965) (lf 1908965)) (lf 3490127))) (node (node (node (lf 1138699) (lf 1144001175831429150) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 918833286473154612) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 16846094424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 14497054808) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 1035930177937129530) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 113263388508236) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 990888684574605326) (lf 134704738771093) (lf 134704738771093)) (lf 1007675)) (node (node (lf 86871821664394) (lf 112155286749212) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135011022429913260) (lf 16845471756) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556769360) (lf 14899396630) (lf 193520556769360) (lf 193520556769360)) (lf 3178789)) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1044959919126413348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 1802400) (lf 1941675) (lf 1941675)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1135001672419639340) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 124809469362224) (lf 5973352521) (lf 5973352521)) (node (lf 1941677) (lf 7010591501604692099110) (lf 1941677) (lf 1941677))) (node (node (lf 112711552835723) (lf 95666437537838) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 1144016568389681206) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 882793497290637324) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566549) (lf 14899789894) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 1026937272199315540) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 138552290541646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 792721505279934484) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902529086)) (node (node (lf 88521357582479) (lf 1144027563506122780) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638307647519) (lf 124807187447830) (lf 34638307647519) (lf 34638307647519)) (node (lf 130307497435301) (lf 990896381961420826) (lf 130307497435301) (lf 130307497435301)) (lf 3408183))) (node (node (node (lf 1613957) (lf 95666437472284) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 7600977388355065577518) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 15235530940) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 990896383437815856) (lf 1958095) (lf 1958095))) (node (node (lf 113811198713999) (lf 98964972421172) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 1035945568885194806) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 107761535320076) (lf 14027448521) (lf 14027448521)) (lf 8523800679)) (node (node (lf 963853893275631750) (lf 17046683653) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655833) (lf 1035945568885276758) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 990896381558767636) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 7010483411371519295630) (lf 95668115193886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 21475344440) (lf 124809469181978) (lf 21475344440) (lf 21475344440)) (node (lf 9076870068535266394278) (lf 11141382182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205))) (node (node (node (lf 1646727) (lf 774706006386376734) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 1135002771931267118) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 15235334214) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723297968) (lf 108863999754296) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 5436219409) (lf 125353251864630) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 116560715481146) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 891800696679612430) (lf 46734814781461) (lf 46734814781461)) (lf 16443580601)) (node (node (lf 14563877013) (lf 918828887084204060) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 1022408384273760268) (lf 105015911276699) (lf 105015911276699)) (node (lf 16913244372) (lf 1044923084547358742) (lf 16913244372) (lf 16913244372)) (lf 3227925)) (node (node (lf 12013838499) (lf 125354929586206) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 16846143648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 120959433703492) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 2885902347) (lf 837764097616855084) (lf 2885902347) (lf 2885902347)) (node (lf 103915728511141) (lf 9371900851529957670964) (lf 103915728511141) (lf 103915728511141)) (node (lf 43435743043599) (lf 1859804) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007267) (lf 15570796648) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 954875280114745420) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530148) (lf 117661435084876) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8117540287063797563540) (lf 855787292823371790) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072701)) (node (node (lf 837756402512576650) (lf 125351036895260) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150149804) (lf 1022431474152505358) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 828750302701617178) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 1022418281623388198) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 91270471270436) (lf 1958059) (lf 1958059)) (lf 3424615))))) (node (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 9371873825534146887724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 1022435873809694758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 990893084097576996) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 963864887183458348) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 16846225512) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 999917877283455038) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1144026464464650316) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 139651667968076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 104463134605326) (lf 1761367) (lf 1761367)) (lf 1711436586065756268)) (node (node (lf 1302559) (lf 1144016568389681180) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 124805308383252) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 972865490777735194) (lf 1859747) (lf 1859747)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 124809469427768) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 7231979452087373643814) (lf 16980484269) (lf 16980484269))) (node (node (lf 918828891648401540) (lf 954858787440328750) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 13825065014) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 846766899294666764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2072821) (lf 14765719640) (lf 2072821) (lf 2072821))) (node (node (lf 954862087250813060) (lf 1026938371710943318) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638441930791) (lf 125358553464916) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068487) (lf 120957017686036) (lf 135804653068487) (lf 135804653068487)) (lf 1148555360443547838)) (node (node (lf 122608365609119) (lf 786460) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866543) (lf 124809469149206) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 14765211674) (lf 1892455) (lf 1892455)) (lf 3359035))) (node (node (node (lf 1171591) (lf 9060139036) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 9371873826633658515502) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1022431477373730878) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 114361021104176) (lf 17114718415) (lf 17114718415))) (node (node (lf 6420178585566483398790) (lf 1026919680013271092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 17046683702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 720657313769357326) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 3825410071) (lf 1135032459349426276) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 17046683744) (lf 1531963) (lf 1531963)) (node (lf 12691760790363645214744) (lf 14765162516) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 837756396002263070) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5570617411) (lf 124806919094328) (lf 5570617411) (lf 5570617411)) (node (lf 1621353596925313064) (lf 11812470832) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3260743))) (node (node (node (lf 1253521) (lf 10604290078) (lf 1253521) (lf 1253521)) (node (lf 11068262641749675245580) (lf 12080037940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1044959922079203408) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 120959031279678) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 139647037456438) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 12483035194) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 10738581518) (lf 119311307530437) (lf 119311307530437)) (lf 135256306548920)) (node (node (lf 1269787) (lf 1144008871808172060) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 124807187365900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976598687) (lf 855787293360242710) (lf 122609976598687) (lf 122609976598687)) (lf 3227927)) (node (node (lf 55528357437477) (lf 95669054717996) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 1022418281489170468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811051) (lf 13288865862) (lf 811051) (lf 811051)) (lf 3342681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 9371900847131911159852) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 15235072038) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 122060555976740) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 11543830572) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 9371981916323250487348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 720658413146783756) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 14899724350) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 13825531982) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8412679181188222074958) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 122060555796494) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1139548161054572732)) (node (node (lf 34636696838159) (lf 954876376337989660) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1022425976996937748) (lf 4228243487) (lf 4228243487)) (node (lf 59930162274341) (lf 10738679834) (lf 59930162274341) (lf 59930162274341)) (lf 3408175))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 927837185984872494) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 138001461510206) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 107763280150566) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370651179753903570950) (lf 11678048302) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 963886874261880886) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 855787292689154060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549861) (lf 15571058792) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517438318590189256710) (lf 1106016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 1026937269984690260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 90169885884436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 105014032031887) (lf 17046683676) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044462) (lf 1022408385213284378) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 828752502127525924) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506491))) (node (node (node (lf 335889) (lf 117656804573212) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 117659421818926) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 15235317828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040927409) (lf 14899609648) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600842271574514024582) (lf 1144013270325116980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 1144039658134208566) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 82472901722126) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 5973155865) (lf 1135033558861054054) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 138553901154406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384921) (lf 747685509140365334) (lf 14564384921) (lf 14564384921)) (lf 3162383)) (node (node (lf 10805821584) (lf 9371783745845017919518) (lf 10805821584) (lf 10805821584)) (node (lf 13624729795) (lf 124807724400708) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 104466222415934) (lf 15638257865) (lf 15638257865)) (lf 3359055))) (node (node (node (lf 1646745) (lf 1035914784774340638) (lf 1646745) (lf 1646745)) (node (lf 11068532859376786243596) (lf 837768493180338228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8117504253868195217548) (lf 124809469689944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 13960183888) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 999890386271125518) (lf 121510599237829) (lf 121510599237829)) (lf 2056315)) (node (node (lf 102815008776339) (lf 12080021532) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 1022435872064864268) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609909481630) (lf 999903580947726358) (lf 122609909481630) (lf 122609909481630)) (lf 3391773)) (node (node (lf 99517413499043) (lf 9371756731943835041836) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167501956) (lf 1022425978070679588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941731) (lf 120960775880792) (lf 1941731) (lf 1941731)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 125355869110316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 1022425978875985968) (lf 5436416069) (lf 5436416069)) (node (lf 1941733) (lf 999895885439959078) (lf 1941733) (lf 1941733))) (node (node (lf 80999653353768227677749252) (lf 1135001673023848492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 12482723894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 828750301762093068) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224480056518695862450) (lf 14899773508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 1135020364721520718) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 13825212494) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 720658413683654676) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902529086)) (node (node (lf 88521357615247) (lf 1026933971449659420) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 1022401787874983958) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 855787293628678170) (lf 130307766132933) (lf 130307766132933)) (lf 3424565))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 102266258800686) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 14765490275) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 855787295105073200) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 1135002772535476270) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 1144030862041055286) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632502259728) (lf 999903580276637708) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16443547829)) (node (node (lf 118208171532435) (lf 15436144742) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 14362083414) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 855787293226024980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707)) (node (node (lf 122606218043535) (lf 1144052852273938460) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228325425) (lf 1022425977399590938) (lf 4228325425) (lf 4228325425)) (node (lf 131407143297191) (lf 792724804620124198) (lf 131407143297191) (lf 131407143297191)) (lf 3408193))) (node (node (node (lf 1187975) (lf 126452897726492) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 139649654702126) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 124809335324742) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906513073) (lf 12617973816) (lf 15906513073) (lf 15906513073))) (node (node (lf 5435957263) (lf 117656804573238) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526737) (lf 7896134307331279798330) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 828750301896310798) (lf 14430134419) (lf 14430134419)) (lf 16577798329)) (node (node (lf 14563877015) (lf 1144052852743716988) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 9372081023002843512934) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717709) (lf 891800697216483350) (lf 139103053717709) (lf 139103053717709)) (lf 3326223)) (node (node (lf 2885984291) (lf 954849988864278558) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 15235514528) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 120959031050302) (lf 15638241481) (lf 15638241481)) (lf 3244369))) (node (node (node (lf 1006739467) (lf 783720902088310828) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 113261777895476) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 15235530972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 14899970236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 837768498751226002) (lf 8486430127586663841868) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510330671253) (lf 999895883829346318) (lf 121510330671253) (lf 121510330671253)) (lf 2072827)) (node (node (lf 102265185853586) (lf 113254932594716) (lf 102265185853586) (lf 102265185853586)) (node (lf 138551150198964) (lf 124805308334094) (lf 138551150198964) (lf 138551150198964)) (node (lf 23623114840) (lf 738678310154043418) (lf 23623114840) (lf 23623114840)) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 102266124582956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 15235055652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 1818784) (lf 1958115) (lf 1958115)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 1144008871808598060) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 15235153968) (lf 7047094345) (lf 7047094345)) (node (lf 16980484325) (lf 7231952430489609371686) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552868493) (lf 95666571755566) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 13690830902) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 936836692819181580) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 122060556337232) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1026937269984591879) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 139651802185806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 828750302298963988) (lf 119311441649815) (lf 119311441649815)) (lf 140204310257855)) (node (node (lf 105014166282391) (lf 14227767324) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672815) (lf 1022421579084578838) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 999903581216161818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424567))) (node (node (node (lf 122887) (lf 95666571690012) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 112161863598126) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 127558584074344) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 999903582692556848) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911371) (lf 837768495663366196) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 786486) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 990910674673270796) (lf 14027448465) (lf 14027448465)) (lf 8523800663)) (node (node (lf 963857191877664902) (lf 17046741118) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511025036863824265240) (lf 1135024762163822678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348809) (lf 999903580813508628) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 8191075032088930599054) (lf 9371729702649489375262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 21475344432) (lf 1044959918455324698) (lf 21475344432) (lf 21475344432)) (node (lf 9076870067985174806694) (lf 828759099197292592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 1187973) (lf 783713205506916382) (lf 1187973) (lf 1187973)) (node (lf 6862972516324592599178) (lf 1144009971320225838) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 16845946950) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469257216176) (lf 990910677626060856) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9731956877) (lf 126452763508790) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 9298113878533520130106) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 936836692953399310) (lf 48933972254741) (lf 48933972254741)) (lf 16443449529)) (node (node (lf 12416458905) (lf 927836086473162780) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 792710506875322380) (lf 105015911211163) (lf 105015911211163)) (node (lf 16913244364) (lf 10738647062) (lf 16913244364) (lf 16913244364)) (lf 3277077)) (node (node (lf 11476983971) (lf 126454441230366) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 127558583844968) (lf 117111747289283) (lf 117111747289283)) (node (lf 893027) (lf 13154648132) (lf 893027) (lf 893027)) (lf 3178841))) (node (node (node (lf 9597722763) (lf 918828890909671468) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 117659824472116) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 2056412) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007251) (lf 999906882167013438) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 13691297868) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 13690994764) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002018649834406036) (lf 120958896685070) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065756268)) (node (node (lf 15944730714125) (lf 138546787041308) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 124809469083662) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 103364831690778) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 8412526040113757855876) (lf 918828888426643500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 124807187578918) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 990888686051000356) (lf 1859787) (lf 1859787)) (lf 3457383))))) (node (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 96218610196643) (lf 116559775957036) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489772093574) (lf 124809335062566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9224444023323630321834) (lf 12617809956) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 11543085061) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 1035926877187604532) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945547) (lf 720654015100207116) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023603) (lf 118760007204926) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1144026464598868044) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 9371981929517390020684) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 107761669537806) (lf 48934106587159) (lf 48934106587159)) (lf 139104127525053)) (node (node (lf 17044242358287) (lf 13690830876) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 1022408384810631188) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 120957017735194) (lf 1876069) (lf 1876069)) (lf 3506477))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 810743596881182766) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 15235219512) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 990896382766727206) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 97318524510375) (lf 1035941170838618166) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 990888684440387596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007269) (lf 14899937368) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 126458065109076) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976533143) (lf 122056529313812) (lf 122609976533143) (lf 122609976533143)) (lf 1148555359906676926)) (node (node (lf 87421577519247) (lf 15301640220) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 16845553686) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 14899429402) (lf 57731273252903) (lf 57731273252903)) (lf 3391803))) (node (node (node (lf 1237127) (lf 102263507337244) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 116559910174766) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 138003474792510) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 118759067680816) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600770206283894702214) (lf 1026919677798285319) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 125351037239350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 81373390077966) (lf 5839167571) (lf 5839167571)) (lf 2089207)) (node (node (lf 5972893719) (lf 1144039658604183652) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909034) (lf 126459138850916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210438467608) (lf 14899380244) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244301)) (node (node (lf 88521290481808) (lf 10603642910) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 15235252384) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 120958628397112) (lf 15638257893) (lf 15638257893)) (lf 3342663))) (node (node (node (lf 1384593) (lf 10604306462) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786292772) (lf 98962489393204) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 15235416144) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 12752224318) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 918836587491065914) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 90169483231246) (lf 119311307530389) (lf 119311307530389)) (lf 1108019664322756792)) (node (node (lf 32437673631771) (lf 927837185984806940) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 1130507969470382092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699579551) (lf 120958896750614) (lf 140202699579551) (lf 140202699579551)) (lf 3277079)) (node (node (lf 55528894341157) (lf 783720899605282860) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 124807187562532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 972891879459455056) (lf 614443) (lf 614443)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 16845684774) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 14765293604) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1026915281966759980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 9372080995515052818484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 720660612170072076) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 127556100358206) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1026933973664432206) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 8486466157483194499150) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 14765113358) (lf 122610110882003) (lf 122610110882003)) (lf 9335178535360133824700)) (node (node (lf 1288063580369010710) (lf 963883575726948380) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8523341871) (lf 1022431474555158548) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 990888685379911706) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 11677384750) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 124807724630084) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 122060555993126) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 1026916381478387758) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 14227767350) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 120958896668684) (lf 1712209) (lf 1712209)) (lf 16980549845)) (node (node (lf 84023517546404981246148614) (lf 15301910628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1035944469373648980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 990888684977258516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 122606218076303) (lf 1144039658134208540) (lf 122606218076303) (lf 122606218076303)) (node (lf 139650796044446) (lf 1022418280818081818) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 103365100175396) (lf 131407277777095) (lf 131407277777095)) (lf 3522875))) (node (node (node (lf 598057) (lf 1089564) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 963865984212058158) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 16845930564) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040730801) (lf 127555160834096) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187857) (lf 102263507337270) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 1144040757645852726) (lf 3288719405) (lf 3288719405)) (node (lf 14295916739) (lf 720660612304289806) (lf 14295916739) (lf 14295916739)) (lf 17114783959)) (node (node (lf 10268893333) (lf 1135033558995271782) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 139653412798566) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 828750302433181718) (lf 14564368585) (lf 14564368585)) (lf 3211535)) (node (node (lf 88521290481808) (lf 112160789856286) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 124807858618438) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 14765490336) (lf 15638257865) (lf 15638257865)) (lf 3440975))) (node (node (node (lf 1646761) (lf 1134993976576671774) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 9371783757939645825076) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1044959922616074328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 120960776110168) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1135009369001033786) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 91268994875406) (lf 121510599237781) (lf 121510599237781)) (lf 1024123)) (node (node (lf 102815008776331) (lf 1144013269854748700) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100905971885) (lf 124809469067276) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652943757470) (lf 122060555862038) (lf 139652943757470) (lf 139652943757470)) (lf 3490077)) (node (node (lf 125906229436579) (lf 11543167020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1022435873675477028) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 14496825432) (lf 2056429) (lf 2056429)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1022431476434206768) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 96768163708966) (lf 2072813) (lf 2072813))) (node (node (lf 81000833945388945089052676) (lf 1144008872278605868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 102261024309302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 103364831576076) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 122060556255302) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 14228168788) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 125358150811726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 720660612706942996) (lf 135804653084887) (lf 135804653084887)) (lf 1720444884832141374)) (node (node (lf 105014166282395) (lf 1035941170838618140) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 124805308399638) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 120958896783386) (lf 130307766132901) (lf 130307766132901)) (lf 3473717))) (node (node (node (lf 1220741) (lf 86870344319004) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 837765194645454894) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 15235514556) (lf 5302231115) (lf 5302231115)) (node (lf 1958119) (lf 120958896963632) (lf 1958119) (lf 1958119))) (node (node (lf 96217938927759) (lf 1144009971790233646) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 14362001462) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 104463000387596) (lf 14027448525) (lf 14027448525)) (lf 16443416757)) (node (node (lf 711652314142883974) (lf 16912523388) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 120958896734228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761)) (node (node (lf 122608365592727) (lf 94568603549726) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926021652528) (lf 1022431474957811738) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805189808295) (lf 828753601639153702) (lf 135805189808295) (lf 135805189808295)) (lf 3522881))) (node (node (node (lf 1253511) (lf 138547391594524) (lf 1253511) (lf 1253511)) (node (lf 11745452171) (lf 1026916379263762478) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 124809469542470) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638077617) (lf 990896383974686776) (lf 15638077617) (lf 15638077617))) (node (node (lf 3288473613) (lf 1089590) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 113262180548666) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 103364831592462) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577667257)) (node (node (lf 10805780629) (lf 1144052852877934716) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 1022401787203895308) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297895628) (lf 120957017702422) (lf 138553297895628) (lf 138553297895628)) (lf 3178773)) (node (node (lf 11208532131) (lf 117658348077086) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 16846127264) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908937) (lf 122058542678078) (lf 1908937) (lf 1908937)) (lf 3342675))) (node (node (node (lf 1812045835) (lf 810742499852582956) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 116560312827956) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 16846143708) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1802428) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 9371873843126332932172) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 96766553096206) (lf 134705007206549) (lf 134705007206549)) (lf 2089211)) (node (node (lf 102265185853578) (lf 116553870131228) (lf 102265185853578) (lf 102265185853578)) (node (lf 138551150198956) (lf 1022418280012775438) (lf 138551150198956) (lf 138551150198956)) (node (lf 23623114832) (lf 747685509408800794) (lf 23623114832) (lf 23623114832)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 837764095133827116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 16845668388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 6789149506826970382372) (lf 2056431) (lf 2056431)) (lf 3506533)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 9371972904725949218860) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 16845766704) (lf 7047159881) (lf 7047159881)) (node (lf 15906676941) (lf 8560118003799113007142) (lf 15906676941) (lf 15906676941))) (node (node (lf 774698310208405636) (lf 837765197128482862) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 112156629106742) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 120957017620492) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852564565) (lf 14765654096) (lf 7852564565) (lf 7852564565))) (node (node (lf 954846693886673028) (lf 1135023663256404052) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 9372081009808703979598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 103364831641620) (lf 122609976631495) (lf 122609976631495)) (lf 140203773386943)) (node (node (lf 122606352326807) (lf 1144030862041055260) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216672799) (lf 1022425977131155478) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229092) (lf 990899680496353306) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473719))) (node (node (node (lf 188423) (lf 98964972404764) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 113261375242286) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1859772) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 104465416306736) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 918833288956182580) (lf 113810124955787) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 15301640246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 122060555780108) (lf 14027432137) (lf 14027432137)) (lf 8523800631)) (node (node (lf 963857191810515078) (lf 17046683655) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622761) (lf 15301640288) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 990899680093700116) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 8191210140627843104918) (lf 6862999530218191224862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 21475295280) (lf 124805576917028) (lf 21475295280) (lf 21475295280)) (node (lf 1908841) (lf 120958091526192) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 1253509) (lf 810734803405406238) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1022435876628267088) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723101360) (lf 122060556140600) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10805715087) (lf 126452897726518) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 9371900854828492554298) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623812) (lf 120957017636878) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 15638143161)) (node (node (lf 14563942553) (lf 11543085084) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 1022413881831981068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553297895628) (lf 846767999477399574) (lf 138553297895628) (lf 138553297895628)) (lf 3326229)) (node (node (lf 12013854883) (lf 138549069316126) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1859744) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 936857584882286662) (lf 892971) (lf 892971)) (lf 3211609))) (node (node (node (lf 10403029131) (lf 927836090164428844) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 12080382004) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551622) (lf 1859806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007219) (lf 107764890763326) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 1026932874152804428) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 125358016593996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9002984002601856041108) (lf 12617629710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711436586065756268)) (node (node (lf 156132597514260) (lf 139646432886812) (lf 156132597514260) (lf 156132597514260)) (node (lf 4228341815) (lf 15234875406) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 855771900465889306) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 1368103) (lf 9371864818334892130348) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022421580158320678) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 96768029491236) (lf 1859755) (lf 1859755)) (lf 3539303))))) (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 954857685445673004) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 124809469280294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 104464611000356) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 11543814188) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 1135006070466150452) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 990869992742436876) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056419) (lf 122060556189758) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 963883579015348302) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 7896161339924160348238) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 108861181181966) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703836)) (node (node (lf 34636696870935) (lf 1026932871938015260) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 1022421578950361108) (lf 4228309023) (lf 4228309023)) (node (lf 64328477483045) (lf 122056529362970) (lf 64328477483045) (lf 64328477483045)) (lf 3522861))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 9371756733043346669614) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 16845832248) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 999903582021468198) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 963865986829303854) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 1135020364117164086) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125297806) (lf 96766418878476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007253) (lf 127558248792168) (lf 2007253) (lf 2007253))) (node (node (lf 47832447049751) (lf 1135024762768031830) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 10738630676) (lf 135804653068439) (lf 135804653068439)) (lf 9408965512754617893054)) (node (node (lf 105014032031895) (lf 15435874332) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551768223) (lf 124805308432410) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 747687708834709540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955))) (node (node (node (lf 1368199) (lf 102263641554972) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 9298113871936450363438) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1044959920871243838) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040714415) (lf 122060556075056) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 1035926879268028468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 126450683084854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151171) (lf 720658413281001486) (lf 5839151171) (lf 5839151171)) (lf 2023655)) (node (node (lf 3825410069) (lf 1144039658134208519) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909018) (lf 138553766936676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564384981) (lf 720660612841160726) (lf 14564384981) (lf 14564384981)) (lf 3260685)) (node (node (lf 88521290481808) (lf 1144001175226859550) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624713411) (lf 16845865120) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1044936279357980728) (lf 15638257893) (lf 15638257893)) (lf 3457357))) (node (node (node (lf 1646737) (lf 1026907585519583262) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292748) (lf 1144013269854765108) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960629901) (lf 16846028880) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 13154877508) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 954865384510095418) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 846767998940528654) (lf 121510330785989) (lf 121510330785989)) (lf 135255501242552)) (node (node (lf 32437539397651) (lf 11677319196) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399665325) (lf 1022425976460066828) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699514015) (lf 12617695254) (lf 140202699514015) (lf 140202699514015)) (lf 3293463)) (node (node (lf 88253503491431971867082756) (lf 98967589650476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 1022421580024102948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133264657432618) (lf 120960239009872) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 963864884700430380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1022418282294476848) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 846773498109362214) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1035922481221517356) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 954865381221548086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 747685508469276684) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859763) (lf 122060556238916) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1026933973798649934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 9298122896727891165262) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 14899331086) (lf 119311441748167) (lf 119311441748167)) (lf 2089087)) (node (node (lf 1288063580368977934) (lf 13825064988) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341855) (lf 124809469132820) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280612) (lf 96767358402586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 95663954509870) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 124807858847814) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 990893084902883376) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723245044590043142) (lf 1035923580733145134) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403519221927) (lf 116554675683382) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 12617613324) (lf 53331750412365) (lf 53331750412365)) (lf 16980549813)) (node (node (lf 118207768879251) (lf 15301927012) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1144030862041153620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 96766955749396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 122608365592731) (lf 1135033558256893980) (lf 122608365592731) (lf 122608365592731)) (node (lf 1144019321196232862) (lf 1022421579353014298) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777063) (lf 120957286219812) (lf 131407277777063) (lf 131407277777063)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 1105948) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 11677728814) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1022431477910601798) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709713) (lf 855787295641944120) (lf 15906709713) (lf 15906709713))) (node (node (lf 1140973581) (lf 116557158711350) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 1144052852273938486) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 738678309348737038) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 10805780631) (lf 1144040758115811430) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 103364831658006) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 10805772432) (lf 113260301500446) (lf 10805772432) (lf 10805772432)) (node (lf 14161633475) (lf 124808529707088) (lf 14161633475) (lf 14161633475)) (node (lf 15638257833) (lf 14899708064) (lf 15638257833) (lf 15638257833)) (lf 3457359))) (node (node (node (lf 7379454317793767374980) (lf 1144001175697211422) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 112162266251316) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 15235481688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 122060287737944) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1035930177802911802) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1144016568389992506) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 846773496498749454) (lf 119311307415701) (lf 119311307415701)) (lf 1040507)) (node (node (lf 837756402512576650) (lf 102258474139676) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916332548268) (lf 15234859020) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652943691934) (lf 14765178902) (lf 139652943691934) (lf 139652943691934)) (lf 3490079)) (node (node (lf 99517413531813) (lf 94564442882092) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 124809469263908) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 14899970208) (lf 1941707) (lf 1941707)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1022435874480783408) (lf 7047028805) (lf 7047028805)) (node (lf 1941709) (lf 846777896155938854) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1135009369000722486) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 855771899526365196) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566565) (lf 14765572166) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 126457662455886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 747685509006147604) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884832075838)) (node (node (lf 122606352326811) (lf 1135020364117164060) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705567) (lf 1022413882503069718) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 12617728026) (lf 128108474179749) (lf 128108474179749)) (lf 3522869))) (node (node (node (lf 1351813) (lf 94566925828124) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 9371783754641110941742) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 16846127292) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 12617908272) (lf 2089199) (lf 2089199))) (node (node (lf 113810124972175) (lf 1144009971924451374) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105904783) (lf 117654187327542) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858316945) (lf 990899679556829196) (lf 114912858316945) (lf 114912858316945)) (lf 2023543)) (node (node (lf 7895918115861830975622) (lf 16912539772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 139652339056726) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 12617678868) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 122608365592719) (lf 9297933719155262193694) (lf 122608365592719) (lf 122608365592719)) (node (lf 175926021652528) (lf 1022435873004388378) (lf 175926021652528) (lf 175926021652528)) (node (lf 9076870068535266394310) (lf 120957420437542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 1384583) (lf 774706006252159006) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 1035923578652721198) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1044959921408114758) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723298000) (lf 999903583229427768) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5435957261) (lf 1105974) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 9371873833230728282170) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 855771899660582926) (lf 1744981) (lf 1744981)) (lf 16443580633)) (node (node (lf 12416393365) (lf 10603446300) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 124805308317708) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832795852) (lf 122056529330198) (lf 14832795852) (lf 14832795852)) (lf 3195157)) (node (node (lf 11476967587) (lf 10603986974) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 15235530912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908905) (lf 12751994942) (lf 1908905) (lf 1908905)) (lf 3424597))) (node (node (node (lf 1812062219) (lf 94566925910060) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059277) (lf 954862083492184116) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 127558584336488) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 1818812) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 1144016568994218042) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 116561923440716) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 101164599672846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056379)) (node (node (lf 102264984453258) (lf 442396) (lf 102264984453258) (lf 102264984453258)) (node (lf 1135011022429913260) (lf 1022421578547707918) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556769360) (lf 792721505682587674) (lf 193520556769360) (lf 193520556769360)) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 7600977387255553949740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1022413883576811558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 7010510435711887654948) (lf 1958091) (lf 1958091)) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 9371981911925203976236) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 124807187726392) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 855787294433984550) (lf 15906676909) (lf 15906676909))) (node (node (lf 918813498284261508) (lf 918829990421299246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1144026463994478646) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 122056529248268) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 14899871824) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 1144030862645379156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 855771900063236116) (lf 122609976631447) (lf 122609976631447)) (lf 1148555360443678942)) (node (node (lf 105014166282383) (lf 14362001436) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 1022431474689376278) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 990910675612794906) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522871))) (node (node (node (lf 319495) (lf 98965106622492) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8486430111093989425198) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 2056380) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 107763951239216) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198697611) (lf 954862085975212084) (lf 113811198697611) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 15435874358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432081) (lf 14765096972) (lf 14027432081) (lf 14027432081)) (lf 7986798679)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 15435874400) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332377) (lf 990910675210141716) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 8191210140627843104910) (lf 98966650126366) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 124805711134758) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 122057603153968) (lf 57731273498665) (lf 57731273498665)) (lf 3342661))) (node (node (node (lf 1384581) (lf 86870478733342) (lf 1384581) (lf 1384581)) (node (lf 26941055131685) (lf 918833285130797108) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 124809335406672) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857454665904) (lf 14765457464) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 11879456911) (lf 138547391594550) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 117660227125306) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 122056529264654) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 135256306680024)) (node (node (lf 14564139161) (lf 1035922479140667420) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 792710508485935116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297895628) (lf 96767089967126) (lf 138553297895628) (lf 138553297895628)) (lf 3162391)) (node (node (lf 8338730055520019054755) (lf 139648580960286) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 2056352) (lf 117111747322053) (lf 117111747322053)) (node (lf 909411) (lf 972886381901316166) (lf 909411) (lf 909411)) (lf 3227993))) (node (node (node (lf 11476770955) (lf 954857687928700972) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 125356405981236) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 2056414) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056439) (lf 999907981678657598) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1035940073407561804) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 126457528238156) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002017000365523092) (lf 990896381156114446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 208915598884980)) (node (node (lf 156132597514252) (lf 927843783054671900) (lf 156132597514252) (lf 156132597514252)) (node (lf 4228341807) (lf 16845488142) (lf 4228341807) (lf 4228341807)) (node (lf 1892579) (lf 882793498230161434) (lf 1892579) (lf 1892579)) (lf 3391789)) (node (node (lf 56628540203047) (lf 113261241024556) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1022425978204897318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056395) (lf 7231952429390097743908) (lf 2056395) (lf 2056395)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p29781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0462d85310536141c4534757902e1d5a7eec4bf0ab631ea782cf0501d62f7a782c6dd0caa175c7ee8f0500dd3f762fa80430c02011c1608045184e30745d28b7f181a0c9c14d889a9fb703c40954f038dea3c0a7e6c15302693ee620184aa9e23204c3cd480d9026203433947df90221f7a3a5c8150e952a5e1c18389152d320e7d087a88e87205c3a1494d82ba23c6074806e8dd7243c7e386870cfe17d433b86590cae1b847dc823901da1bac478806f1e2201242dc8fcd12991bae37588f1806e00e46418bf50b123132375c0ed0cee19fc370823905923ee40378f110bea1a1c33f85b900921a5c30386770dc20cc437a86eb0dee3f34478895107060edc77186fc9f9b320c60685a518b53f1e33f85f50cee175432b842d0dbd3ef6075806e921f243c61f4fb98cfe19dc36f815f0dc1243e33f86771f9a1b8c4878f0582ba2f7a487c6770cfe3f3437085d50bae1b8c7dc86f517be243c63d85590ab6151c7de8c7e921f17fc2fa865d18ce3f1c074806f1e0a010c62d84a516fe11dc4874fd98e86205c3b04fd78ad231fa497c92f125a01ba7eac7730e6d3f362fa8fcd0cba2f7c7e9c15b1fa303ac0e74fcf9e5a13ea3e9c7d30e713f365ef8fcb81d23f260ad81ce8fa720443e94fc798ce17fc01c803308da31345b8844711f93f1602182c69f8725144a4806e9f731a1c2fa86f70cee17447dc86590b3a09e41b84fc181c201ba7dfceb5076d05d60af806e82e705d400e81729f7b12d42b44fbb84fa0dd27dcc6870cfe1aa42e886e1061616727dbc2d50a0318ec16144f989f219ec2804fb5879a0f1427b4fb38c1e1c027d8c2f105de3d327a8c6f50c8a3d427d7c6f50d9618f4390432f8d860cba7d6c0e903991f6640987d89f5714e47514fa982be08e47d3c0ed00dd3e963db87ac9f471e747d0c8090ff53cde37883931e6d3e7e1fe85b69f3b209c3d18f9b8dde1c4c33683449f333b9440c4f978de20df479b4f95832e07227c9c6f70e1219f41ae4f9183922f727c7c81d0fd116ae2bd85aa9f1b1ae431487109f170b241dd432f824e0cba7c4c3ef0b4d3e1e41487b09f0b12d42524769902a1da239dc73b009d1e863f287a09f07185c32b4f818c7619727bfc6370e3d3df631d82be9ef71b3438f4f798dda1aec38a472d8e5a206a7bbc6970e053dd612986048e2f1bbc38b4f7380ce3dc603581c69edf18bc38b4f6d839237ca7b5c6370e493da6376860f059a1c047b3c3bb1dc7206c40e87b28f973b8c3e547ed8d7a1c52397c72f0fd93d961c48e8a9ea7183c7a987109ec7133426780289ec31bdc1d287269ebf08ec16f4f5d8c1a1bea299c61906f114b629986830a590e6e31886ef0d7a0e6c3894f5b8c7218127acc43f087a00a237dc6ef0df63cec7abc6ef0d7218a43894f55886e3d0a7a9cf3b0e013d461d18720900715fc2c1820c8e671ccc40185e69e9f179c40c882910053d3621d843900513d2e0128170879f022c1e7810700513ce679c882c9e9316042c180289e8f1aec38847c790121f1a7a2c16b02da00a27a1c6251e2d3d0637787129e7f030412983a105853cf612982c29e773cd44134f3990261fe22d5c3ef0b553cde17383448e231bbc3884f35905220623c6c8090f193cce1058641041d1cee403873a8b5f0f1420042af808e16bc157820c863f00dc11581d503ed0c5618a867d063d3cc607481ce813b00cc13e809c9e5f03f407d86929bcb0ba41ae4ddf8c76028c04e8617010209543024ddd806a1a9c35481229b8f143428a86929b8337746ef840d1bc936ee6e38dbb045237026e3c225044e371a6eec40f08323772796c03502ae01ba795c5b1084a3c22794c57f0b661812793c1d503e93c9635483189e4701241e5843707fd3c862be858107c93c7e116822b05193c7624983cb07fd3c6e78c8f1b080a100c24483c508d13c6e20f842108d13c662498eac9e2f1bdc12686049e2b18fc789c4370c093c260238f089b53089c1118da89e23011c117806e9e1f03e408d4f0d875219141d64f0b81f2055c08d4f09841e009c2014f078a4614743494f05809210940374f038dee0eb2780c6a906393bfe18583409dfb3bec04f862505193bee019809c8ee7205c3b94ef5808e3bd277bc22b1ded3be60ad81cc9def011c0ea820e9de70aac7794ef5841e00440374ef3808e08b410847038e6620643814ef18de6186c35587089ddf10bc0374eed9dda1c0c40c880b8e661e8c40583450bc619ca776c5db0bba19cc1a28eeb901a204c3d34ee980c61542773c64709553b9641487a29dc720a43f34ee187f600a276fc4af0ae93b7616683ba9d7f184475f4ebb8af21a7c3058eba9db70ccc1dc4ed985d20c7276bc57d0b353b563b188110e9d1ed641983bb0e631cc43da4ed388521b7a768ceb30fcd0636093818c9d9f1c042ee83449d9b0f740144ecb83e215f41f085a09d931a6c30786fc9d8f1bbc7634ec18dde3b02763c7150e2e198c2ec86fc9d8b1bbc0b28ec19d821ccc40c86ff0cc6199c38a83471d8720ac3d2c81d0f493b0637787a3104e0d1c33687149d7f02441344ebd85ca0d1275dc1e50b2115c625785709d730f1420f86a50d4e0f9a75bc2cd0c620e341db87131d6b1ec4759c829104d3ac6356870c9d5f1cbc41841cb812205fa0e4c1c900c6072a756c3cb080d11f621a83ef08f9) (ReplayFast.packedGroup 6 0x396436388c7114222e272cc9350dd61e2471188091276094c37680390ff2230c34b86070dfa206441488271fca39647f4805d00be19f445c834107121b847ab85c9118d39661bd8f57118e15fc15548098d8a3d423c1c8090f05388e3c4805d05ea017c1a08fe506f2388a155c63b0b9216e41558f9c9c4700d401b8e199c0a34dc17b8e529b67172444747898f12014402f88030afe302c45488d503fe24c23fdcb8316ae1e6e0bd8ba68f1324d401c87f90dd61e6c3c487fb0e1e0144008805f1a42082c1d58fff1c5236cc31886ed189a1af40ff87131282209c3038f769bef18e432c47fb8f1200e43fc80510022017c1058fff0ff60e241c688988ff7014402f801104161fec6d9c8ad115e241e30386970df51fee3768035006e1fec46388db0d520ba46bb86bd06360d9c1988eb7111d1fee3188035006e1ae47ab8827105e20a440487b10ff6241c35482e906360cc41dc4907918622e40ff89069aef00d401b86a91db1313646c869710d11e263c4805100be00441058fff00721fe462686c51efe38741d481a31152014402f8011041623546d9893099071b0c7764c4d80a2017c008820b006e00e447088b5128a253c1d588f5070a15e431686c103fe388c6fb82450b123e5c64185a88f13014402f801104163ffc02e805b189a1e243628e1d074a07323c4c035006e238445a88cb129e0e1435482e90c5a07fc18e831b06ce0cc444a8241059a0a841dac3b51f0e1e22626c05100be00441058fff189a1b1470e8035006e35dc44b86a905d20c741a89005107135de028805f0022082c7ff805b006a00dc6bb8e190d520ba418e836705be36cc44782cd1b8538664638db383fe36e26bbc05b006a00cc01b805f11721aa4174831d06ce0d4416f887710820b3468ccd771a3205ec6484c4d80a2017c008820b00b600d401b88e1116a232c4a786a905d207fc18e836705be22541668db28f3724d401c87f900a2004402f820b1ffe1e6c34d8c4d0d361bb41c6863110d21af419987131b6b3ad41dc4c4d915a2264457860711430e2437d486991b2236c30386fa8f37014402f801104163ffc01c87f900ba016c375879b10d21b147bf8e1d03460732434c05d05ea017c1a080510022082c47088b5128a1ff64a7838505c60ccc2bc862d0d8207fc626832b0b7a1e7c2d487b70ff91e6e028805f0022082c7ff805d05ea0d0449a86eb10d21e6c47083ab116a253c1c28e188f371b147bf8e1d06f60ea4487856700a20184009840300ba0bd402f83410f36226445788a511420ccc1f78e588f371a6c37686ff10321e6c41488db11de1e8c6bcc2451f2d1bfe37686fe8f37207c40c881310521e6c3d18cd3119a1b040ff8fe099a7091475e486980a2017c008820b1ffe017417a834100721fe402d800f001a1bac66982df1af21b1431b8e1d0cb20e942de80c302e221a445688990fe621ca6bccf351289334e028805f0022082c02e805b0066003c0068037049a0a4c80086c51c3a0e941a88135018621a444c885b0666334a434c00f00ba014409a9007066636d44348cd39a9a334c0c28d78a00f2104802c03500663fea801cd2702f63282800c05100be004410588e1116a253c6dac33303fe36d27ffc5c90d8e2dc27fec26f0c093fee6938ca102f6362a7cec5c90c6a196279ac05b00be0b7c01b88b5112a0b340f28dfc9d1b1bf473ecf351f3935fe74685891cf91f3e40487ce9a430e341c1889c992b32540bd8d7a993300d401980391a4232640bd8d7e8e071c0c3d14ff9904a1cc41db4ff78a1e1a4a3f9c1e50fe51fc60f287f09feb01747f9c05b039d3fc602e805b074207127f7c2f30d2538660ff83331c313fb64198f569fd73e8c7f047f38c1615e434f82e30666163c17c87f310121e527f4c37906b93f9e1218f969fcb00cc01b82d504920a3a3f8c69f0af2182c16682410b1e09943f888130f013f8e2d48c830689240e16689029fc30b8c199832a9fbf17e432e4fd58f1a1ea2775ceeb0ce53f1e0f28be49813085c6044e2b85520ac41b24e1d8c6e1c8270dc033006e19646fcc5f9051d313601b80391bea38742c48e1a96e318d42dc490f8aca3dfa483c579006e00e46fc85a90b1238aa481c24105411fe62be89028f9b1fe440987cc92071a942e8859a91ff15bc6f946eb8c021bac4838037006623fc5b88033007217fc2368c4d120123fe483803300721bac2e4890f0bfe181c34b8fc708da00cc01c86f511fe313448148ff806600e437b8c4d11fe23941c186fa9f8f241c01980370dd618045b8c655051e19545b84c678a8e14aa5b8c887006600dc5b84bf590121fca5b8cc1d17ea09845b84c4d98ce31342238b709e0b1bd437b82b1075d1ce64088739009d12ce25987d38fa6013a638c04f1faa079a62dc6970c0e15e418d81e10b1e1bf45efc7f11026207a483c6770cfe3f1c37585d70bea3c1432e8907181a2f7a613c2ab041930364a688f10dc52e963ed875f902a1d7a478c15b11e1241e2fa85ff008601242528c0d0dba2e944838c6718b611dc5bf49078d120114024867f0a62241c638850718b52e960228ba4981b011446b8ba5181a0c9c6134c0d808e30327eec507120d3c163758fc71fba19fc33b8f050dc619542eb8fdf00de056c5ef4fdf98e23074344867f0c0217d40228043008e01245d28b7f181a)) (q (ReplayFast.packedGroup 6 0x4a2089c02d022502a601d80a8815b00ec05640ab807602aa058c03b016102be01d80ae840300fc1004115805a04520f4c02f03d1080e01f8202822300b408843f380820fca1fac04107e90fc602083f087ef01041fb47158dde1c523bfc81d0efd1dae40e876a8f7b201c3de4779900e1de23a3c8070e8d1d4640387508f83201c3e147bb90221eea3bbc8110eed1d8e40887628eb320443ac47b790221f023cfc7b70f3d1e5e3db87968f0f1edc3c347c98fde1f223b7c7ef0edd1db63f7876c8f27204c3c947af90261f5a264c7af09911efe3d787be8f8b1ebc3f147b98f5e1f123c7c7e510011dee3f2878e8e7f1f943bd400b902e002a39ec8170f711ca640a87288ce7203c33945e7900a179a264c7d50991013e39f804e8e6f1cf402747358e6e013a395c735009d002e395800a8f5b1eb43db88331e813dbe3778f6e868b1bc41a243478de20d1a1a5c6f106951c0637687008b1f15e42c745918af21642809c049202540560249014a01f010c8074ff18c323fc27e6c0451f991c4e37a87129c3b1bd470e4b718afe2dc279ac4b51e69396630b8e588dd71bcc3754fb784923eda7b5c6f51ed53dfe37a8f7e9ef71bd47bd42af845a0aba799c0471e650276072809c9d631bcc75845af809216ba79fc6471e7d40963178f469bcb1bdc6f24f1980923c6278ec0491e393c9e1158f269e1700d47854f2b84623caa787c0351e1d082e023820a841b011c106420f808e083a109c0470425100e0248402880f01242034401809210021ffc04907fd101602484049d5b012475647238dea1c8a390c6f50e411c9637a87248e3f1bd438f47278dea1c9a108c047042107d601b81f486cb1bdc1b2470b8de61c2a050c0330141027e019809e83bf160c0ef43d18b020f42090c0350241047601a811c823700d408d40c78086031a065c043019516ee2bf85ba826f011409b4139808a04e209ec045027904ee022813a8193010c06440c38086030a062c0430189028e01980a2823f00d408f4135808a04d2091c035024516762be859c8b7315fc2dc45b78afe16da0f9c03703e507ee01b81fa83ef00dc0fb41f9806e07e21f2c03907c90f8e01c83e287d300e41f443e780720f9a1f5c03907d50d7637b835c86bf1bdc1af43618dee0d821b1c6f706c53b263768ec88b3f15f42cf45a18afa1682386c6f30e191c2637987088e0f1bcc383501980864062802c6ed20091fe630987f89fcb18647f24803808e200a790c0391e413ae601c8eb88e531ca400544b381b210342595023818602140438604a0430c9c6af501f880616041e68692a03b322c689817b1a8d406e34981091be93abe2fe825904ae1a4c700c4d109a600a26fac5fd0bf602347a447d186661fcc0f28e010b4a37d238cc485098111fe377862f08fe1c6475787d0a0330384243900ea02f092407080e705823bdc14750158906404e1e58400a02319e434086dea01f021c062500d8086011c160500b8afa167437082351eed402635285d10dbd401e30581e504c940163778b4e9f3f1b2431c857f0b923e7a374c6e9009214b2800c5830bfa07dc1474fff8d4e153c3714ff185ba36ca714cd03053638a22cdc6a51da6166a7f6c6c90a5e19ec3714fe98d921a9c2a386e29f73008421f8fb88dd31b24296852f079a1002373c6e70cea1ba27f1c15d039d3e3e0a981510dc53e1e2a585309eef1b7c370815f06813d4635384e70d253cd631c8437094d3bb66808e8108ee39fa661cccd190a05ec6614e8d9b0a35540c28cdc9b3b005400b81709a7b34f46ce817b196d396631c84b50cb936ce31c84bb0cb935fe31c85d50972195a626c24307263cdc3d687b71fd91c0e3768702928b21dc439839110f116a62bd862d0d8216a247ac88f10ee21cc43c857b0c5a1b040ff82451fc523be1228895872a2252450c57710373e3c40d45a983fe16a244ac63110531bb474648279052209c7ab47a38d2e181c37ec6ed0df91e262bf8ffe8e271b1470e42ab8f123f9431d89350dda00e43fc86eb1142225415588ed111a090c1c188d90d7a3cdc3d687b710663d5c38989410c5e15fc2e486c70b723e7448686570b6e0a942418f28855724d444a87891fca228401c87f90c0e1a5c15587a307120e0c46647a38dda181c34b86fd103220a43d1803700721bec70388ef0b9235fa155cfe50dda1bf440c88290f4600e43fc837b0df623bc2bf86c7055523be626888f1fce23ba44ac9350f123f9445080390ff2017402d8033006e1bac44a86c51c3a0dec1d3894511da23644468fe70f4620a43d881cd11e925163c489351fca228437588950d8a38741d3837b0dda017402d8033006e181c34b81cd0dfa206440d8829103a1e8c3d9894511ea21e442b82e7068e059441b4945806600dc43b88f59b620eec1308ca0912b1bb401c87f911ea251444a88e10c0e1a5c3818fe691431e247f2893500721fe401a8037101224ec45086a905d20c6c1988e591b661bb4019803711b222341c48e07196a09841db8ee31f6536ce7f28db31d7b0e2446a4db38dda1a5c30386fd103620743d98033006e00e47038cb50df60edc6bf82611b65396601b82e90d5200d418d83311aee00e43fc837b1fe20d44711900510a1388e37686070d2e1bf440d881d0f660ee2450c9350f12388c404893b00721fe446186070d2e) (ReplayFast.packedGroup 6 0x6328d7c1271ab546b61748ed9062e055c08e51ab82ba3e228d4ceb31e8142f630f90bca2bf175c155806ea25f1b5c8af412f80460074097912ea34f054436d86d5234b04e4081c10302021a4a8d1c07b01b63bec04f8f9b0186468621b864722fd0026004800108ee02ac1f887538f721d4a8cfc2090c820afa8cec0dd032607128cdc4db233303c408944738bd217dc236446b88e617bc235519788ce1154302519585de095c1b1519382aa04728c8c3e707c6187478944598b2611641f2518f8046007c0bb464f8c9e1924302518d861e047a3bdc6b30b4112a626d83c107ad128e25184a885a31cdc3bd82d0a3170e348c4c37f070a2a623a4c3d70f7e1d228c3c42f085a01b403583410d521b7a003c129000e08028c2c4250809460e03381ce8e4b19141d38724a30317a42fb846ea2ff189486a517d80d6073a8bdc7b1077145e60718fe2a2ef13b48bad12b023a1aa4797517388221ce222fc44f08be18128b8c221005e00f40a1873aa2df154435386c70d2545b6082807d06aa05da8b5c59707cd45a60828692a2cf03c4088516583b207da8b1c22b04154586352859ca2bf1b44349515d81f204728a9d15307c9456e079817b02214566244852507fd455e03e809ea2ab02240b851538b8a10022e3c3c5128a171c1f3515180e602ac04a87430e99453e08791190255453603184c0a29713b408e4f9b80f6036c062466f9d663b947cd46698cd219bc8a4cf411d873b0c1a2514780fe039c04f4ee19c0244bc29581331dc1451611981f6a28708d40fa514185c644fe19982f8a27b068c0748ef8a277165c1f551398d6a3d8c27e466d8cda0d1289bc2e7158944d603b80aaa26710646314f0581be0ac47828c26a2631cdc3c785c2a25f3804297512d821200a24a2c41f12891f4e1b187d306bd449e1269127220544ae0ac8122a25309341b051278cfa0d8a892cf3b0e01448e1788362a2433cec37f44df8a72043426284dea23f038c051511d829e04ea88dc0dd019144663ab8760a22f18c47a04cd7830a335a88ac79305f5444e357836905d21c242f88362a2231a8419982e3221f043417d510d9dc63b6a885c2230e75442629c8572a20f1cec3f085428fd71fac2b951058d461b7a881c62306d61c22880c6a30e1143fe3068700a1fb03fc09b50fb87163da287cc83110463b1a87bc6630df943d60e481731b1543ce1d48720a1e3188c38450ef8d6a1a4a876c063023943ae31f86cf07fa16da874c1e50d3e163a873c39d0fa94396171880c873f0e7c871c6310e2d438634c86fea1bf1abc38450dd8d461b8a86dc5dd0df943661248290a1af092416150d584921812869c1f1063943461aa8692a19f375c1a88d8aa19b3d6430250338d6640ca865c6fd1e761c52864ceaf06c5431e3598ed6a18b1a6c37e50c38c1e0992860c14d026942fe1748362a17b07c42ce50bb83fe0a827d1c6c103fe16a47d1832aa17315ec360880ca16f0ba41af4ecb8d623b2a85ac69b0dfd0a8e0538633054542ce39c874ea1630b9c1a350af82a604ea856c0e308d91e5e3cb8672a15710dc2b550a9845e0842853c06500d2071a852c4cb09f5428e6b690a18a0e3a5284fc165068d42761748318a1370d440b95099895a15d2142c2850c09425e0a78134a12b07c430f85a08693090c1a450938c8e1812848c6bb0a72423e38a908d9da215ca762c3971d89422e126835ca1130ba434950878d3214e437f9085903615ca3e9c253076112c63e984b0a1071cb437e40cb810a032a840c24d1bc941fe12b907d84b23d8a83dc07f1df541e60f5828ca0ef056c03750758eda05fa839c38f1edd41c6365863d0e3d41be7618714a0db07246eb506b803e0bca834cf3b0df9419e1e283fea02f405c25788a0a0cb3e641a350638d96173436f863d0d96108c21885b6a0c3132c27b505f84aa02cc161505d87ca13da82dcde91bc611dc67150598462082a82bcfb307ca13f40ab90559e5e414e181811aa0a3136c6a2504f87ae1efc027504d8c361aac38345d38846109436f459b8ba6166a825c253058d412604180c2a08f1a8c78d84310dc541161b483a8a08703fc820c151026940fe11c8340a07b0b0c1628251041d40ee0ab811aa073094c1ae50378106032a81acf2f02353bf63048efca06707c418b50318c1e1bf2817c12d0e571d7c395502d8c421c1a815c083018940a632286c50e3d409e29b86e6a047155c38350178c1a1bf223ec4af08f9400607080c89fb718843844fb98c863dea7d9c6210aa61c1a7c4c0eb038d3e1e2a983e69ea708cc0fd4f1b8d461b8277fc0ff02693bf61ea858c9d9f190c38f4eb781be0322251c5f7094525161e2840291eb251447a4e2b835e05c2259c0410965316e3768c5a9bbf1bb47a94cd38dda3b3a613c04320450b4e1699016921f15f480048f1802a3ee240ec0331bbd205e0198efc902b1bbc75b459b8afa166a409c6bf1f1120460248f1a88fb18ac23e4719889a1c62407c6f71c55201e3788cd2900b00f47ed48018dea243a3f7c047184d1fb611c88f08fcb1b247c347e38dda3eca3ebc15106811f5637787ec8f8708d477f43498de20d222c6c5790b19043e016810e8b4f15ec2d341e7805e079a1ebc03107ad0f6601883d8812f00ac04b40938056024a04ac02b012904b601e812c825700f40954129807a))) (q (q (ReplayFast.packedGroup 6 0x49fe0bd927ea51b10ac1f3528b884a100a462c1f3118a07da944c0e31df54a1e1e2841f07c54a1622d84c0a50710a42a8528181ae111c04a527f80ea025293ec40d07e149ee11e806ea4f3057493bc0dd039948d63d0876697e3050491a8bf0a1fb064487e527580e6033c05552738ba2184c32c5271882e1cd2937c42307fd49b607f8138a4d701ec06d809ea4d33e6c1d0920a90df21c4437806ea4cf03e48a55173808245ca932c6a905d2371a931c00f002e01ba930c00d002a01ba6eecddd0239497e797811ca4bb0f1c1f2525b823637766ee8f2ea4b31b24363840286030c040fb411f823e0c0c1888692a4af0c34785525580fe020430252538b2e0f928b5c42b22d5494614f80a8a3cf08ac8f3524f88ee02aa926c185053602a289ac185226948ae016922aa49700b40a48419245541260d59048812f01cc22380969feb18647fa524981b63bea923c03301c601ba243c48709221812922c37f100d3efe1d3820a9f7315847dc42b58d7a0e241998fbf1e810aa615482b50c09490e283812a84d703cc17b810e84c7098c2ee826aa48310942d89012a47f019c03283e7247b009c0fb510b805e051401e841d221548ee24b900ea29705648a54ee980ce3ba291cc49b205548de26585470d4e13f291ad119022111c630b8470a467107c24d90669ddf03b47775231855a083400f80c6a45f01dc054522d851a0a4c072809e907f188c33c883f0e1130260a08bf181e204a210ec21d18122fc2915c73b0eb60442914c0db244f01ec0615225806e00cc149409380ea024a8a2c57d0b064512911c06b23052de606c80d116f148860e78bc29f0f3e1c1f2521f829a03dc08e521d81d2486e0aa81cea4330684163521782aa485607181cea427117404f421d844608745f04be9806200bc5f44c7183a231c2617c5a5185d045639a875702294846279846307d1483e00a8053013d483618791faa41701ec0634ccb8846332a904c14f240f066c0e2520582aa048a901c34702fa1db43d5520181f204828ffc6810cf21b828fec0cf0e751ef60a687bca3f715f42c18d1097533b943c84b81975a2ea417b8b80a3f316245e551f7818e47d61d581b8973b010401e8b9ca3e71a04346857f0b0214c42978489080102de05b84a6a3e315f42c1823703ed469e62584db18dd3fd616e865c9e4315f42c083e71f663c8241fc36d0c4620fa7f5c57d0b0213ac1f34ccb8afe16042898402907f1a0433c883f0dc2332c5ee483f8be6175c41f805b05ba243c073865c907f2f747fa91a68b531b041c285a903fe3faa41ec83d107e01ba41dc839107601ba8f7c457084e0f928f4c2db047a19628f1c1af02e53fce0ab8122952b0e0c54a4ccb9996056c7f951a78d0219e46658fe30dc542f61b583aca04f039c2604f098baa195a2e9c6810cf2174a688c23503ed34265e18bbd05ee2e0a683cfe317b9341616a83aa9a07315463585071745332e6658fc8952b0e2454a4cf785aa1962259c4770965339611e83409997019407480e3121d331603281ce96ff13b4895491b8d561c322dac6b32179040601e8101199514862f485f10585146e2a187c10fc104065bf8b7d008200fc6838ced0a4216c42da81010dbe1b8428d91a6918b187c76b4521807e33b40208d0716fe2df4462820f0046077408085211e1204e2080c6a7020123160208d0700da01a44628d090a36100c0128138918b00fc676822f0462409a3dec0f7023516ce1e283e68203010468381010a4a343a294c7bd0fc10406080803f19da01046838f2b1a2214a468488c500d601b409c802301ee16cc10748c58a5234240208d07007e33b47958d11118a47bc09c48c5820201046838025004603dc20185b3998a0104683803f19da16cc33a86a91d721a948f18d0519ca136c2c4891a8a530104683803f19da3cac688810102a604e407b86a91d721b6c3528cc51a0a33dc18f8ce505ee16244624101807e33b40208d0716fe2df408081530a36108c09c8025020616d4201410199c600fc67680411a0e47a401f8ced0082341c5bf8b7d0a5200940118101041e148403684028a53053c01f8ced0082341c5bf8b7d027204d4290819b03ba340c107822d045e33d41d98cf68a43148429486929e1301ac0348f08a3df054437351ed845e083a8f5c0f7029a04e28f4c5b10b6a1b7a8f3c1d503e53ece3568fb2a3cb039477d4e0f853e383a8f1c1f7063e08dc2dc51e185de095c1ae51df82aa046a82cc5bb20b216da8eec0e501da11b2856c0eb2159476e30b84bf23b3038c23751d781ba4122329c6530c9a18128eac0450086070a8e9c0e91fc5474611a81faa3731e247ce91cb045a46e28e7c72d0f4547363519102a39718d42e48656a393184c805c6a50ba2402a8e3c363035e0ec28e2c57f0d9e43ba8e1c4fd08c613ea8e0c5bd0fe546fe30a91bd86d2437a877c4cb21dd46ee1d287128cc31854880465f8cc217a432f48138af6204a7b0c6430ace3d82828c15102753ac62a98eb09e2b15fc78a4e939d26414475251b981da0b7a8dbcf410bc20d123fac5c50c6a195a3cbd14105c61e5a3e4c7c90fe946d611b81fa8fb340ec371469588560f92285c55b1be10cb633386630cca1a5478887d9065a142c19885370dc546ce121834487c30f843fc507d8d22465483e83629d97189476551b1873a) (ReplayFast.packedGroup 6 0x4d7e9af8364a6f7171432d5379898a320a99fc617096a4cfa9bbc3cd07fd4dd625a9373886e11b29b8c42707d54dbe0b28d7a8e571cac0954785a5b21e129b6c15d039940e61d19038a1ab188c41f90d4a6d710a41f547278d9a19142b2872687c700e401b85a083db07b41f15369870e0ee2393c3a70e4d4d9e029802884cf183c81882cd0482099c41053658c760ec29b1d20b09494cee12082cd26754d8692a80a082ff05940bf4c838dda0df41738c82a6bf09341bc535d82ca26aa9adc36506c20ba41bc535995860e145295355a6aa374a9abc17b19394d561a88dcca6a7094c1d08360a6a30ba4992534f83c245029a6c67d0d0a1b927cccf9920614d2e02380490b751de6301828e840308043bc876485470e2c15153498766374a087c0f3021d4d1e79781209fdf00940138fee9dd71bc41738fe70d863baa9a2c4db1bd54d0e305858ca1630df4858534180fa05da98bc19503891e16083817684cf1e0c133477b8eda1e122cec2eb04964c5a1f1c77b0b3a10ac1f1533f886e11ba99ec10702f1434e35990d2a67702443088266a67301a403182dea10308e416f43c7878e1102766c15722b9363612682e906ce0d8a696c367210132963598ecc88cb34b46c6817b1949114e22984650c094cde92a809ea45b48b403e8292a66b03940514f4b88520f9a386c70d06c507b60f680289b2300847a54d3187424c7a654cd311b2205ec6545333820e05c2998c29124d6435a997c04500860702996c46b08de00e47a64ecd8c3a3b5c8b081ed1d994cae16a8f3ea6530e3c7bc53278c2e18e421b8f350942482c2d9846ca64b094c1d08364a64701f4050514385d24c8c07c8ed922860c62991c2e9235a07d40348235023a0c62990c6190cb941e612282e703fe1e7619582a10f1a1e7256ec24b20f12a3e547838306fa2aca547cadd07122a3a98fc2531bc94c7607b8136a63718ec16a86190cb20a342de81e10b1d4c6635e8eb31dca3d042f08f968b1f181c34b858ea62f07ac0ef5315849a0a32989d3072329401e1668241200d4c4612287a31f323e5a987c6fd10323b941c186bd1f2e1784834530390321784981530d84921864302530b884a0ffa984c6fd1e76439a983c01f004605c2651c09119453e4e311824d1f251e1e3c38824a0d341a47a051b385ca46ca8afc5d522bd45be2bf916e9dc3158c77050c98dee43228c8c41f23211ee60a487b8a2d3050c8b4411f82ae047a757c6f71d5d407e024901e8f5b1af43d643d9881e0f62977c41d25dd0b160c282c4a4cb1bdc93252a181a64a82926c077249943060d181c88013034c004412f80ba04ba334c0f72181177e2ef8668921f17ac4874fbd808a3ef2135c14704d5493e069924ea4870514921409781a6025a978c197038d48c606f9230a3d318648f45151819e4542254c40f0951466e0a2919a8b8f10ac2e352b1846e4bc222cc42f08b1122e212848aa51f10ec9585139822e44e2934c0db24d10c0611a8300a4a710ac929524984624a3a91cc1ad247146360ab918c902718ac40947f58c261fd28acc42122b1449e1b59126900b050440248018d9a20023f7c22d0fdd482e03d9248820300ec08045b3883e16ca84ac0db24153fae2148feaa0cf1acc84a4eb18c423ac280ac41f20cd3cde21090148dd717b437545af883e16ba793c0371e4d1eb61c987ad1e6d4b5617692d4a1b30b5486c53058d8a3dfa981cee50689437e1b690de8b6b17442da53018ba2195a97fc5d90bba45220bac23902e94bf611981f287b305141e0850707b214a629485428623055c091831124bd4aae1f192ab07cd4bee07380a2a5f310842448404a5ef00f40a28738a18f07cc86381f4a057038424781ad20554bd631c865b0bde129a5d2c543174a04aa979c647094944ee215913aa5e3165c0fb52ef84524bb60a58738a5d7186432d52e981ca4aca973c74325594b96073845d22ad4b8e15b8604a5c317a42fc828ca5bf006c1f252dd81d63f8a96dc0e1018d3bbe11d8eeea5b3022c0448604a5af022c220448b8b5a122c20052d585d600a2969c02703e94b4607684c0a2c707548b152cf891e038426052cd8c7210dc5d4c6170c090bee172924517520bea7dec14f1f794b2e3668e1ca1131bdc84452c98c8a0e9c39052c78c2e10dc79a92c58552037c6134449886a1122961c67b0d061b8a960c42108014a5e0aa81c4858b44d407a9296857b0b142fc82bca57f1a8c385491b8c36246a386c5f10e194af64198716a55f4abc23452bb9e923ae41e2869305de00a295cc82117ea164295bc5810afa0f9a8d8d0e723621dbc41852b581c64ace03e8efaa5630264127808ca55f189477d846a8b6f18d42db4bf181e22fc28b3c14122cd48d62928136a323419c1e29190a2d30cec91a8128820f041c8b452ad80e64ab2662c06919894ab60678094a55718742ce52a984ea18120e8c1d104014a9e22f809ea54b108c037524f80ee493a951c6d50db63cba950c189249d1f860ce81c68f8b126c0d08f9a8a8b1cec3f085448f731f14088404f8f72013a94fc6c70b6d4a760ad8340a537060c0e4521381ce484a14ad22b0e8a135c04a844307c50a2e14585f1052944e600e8017001e008c89c52998da61a4a94bced502514a560ae9246a527168c10747c58eba1f142a15291803a3bea947c5b1041d)) (q (ReplayFast.packedGroup 6 0x2304695c1e5021a34aaa37c5591ce951b688a86fca8d7151c36f54698a8e1b24265815702a248dc2988f8707f616baa33c30d06811f3623e87cd102551962ea85d700dd3a7e74d8d0b08ee3a52687ce9f1d3211dc6874f858c72012402184371f09518e31e86cb269540b6351902ca8c318e42f784850cad517e2e4929e9fc31af41c48fe0a8bb183c1c69125222d516e1c48f56a8b30aa46134d718a0e35c2a2bc09f0146186492a52a580924a923fbc1ff0b561fdc3d28d78a8ab10dc1ed93c8a0eb024483a83488c6707f431954538b06084c60342a18c5a0a829e1c243072a4c3e31888288d7f0b4c26045df8cce1bf22d5c6bf0b55131626286bb0bbd4c2e36093c2817b10fc05e84aa9e9f15e43038f4f0f453f5640c87009f272fd47c94ec38d2e4c3a414c8291faa199c7614fd59e82198c41445b9870619b21e5c5bb0b720f2c98542a1872235e40ff8fd50541514611b81f4a89f0bbc12b8364a89b495404e4c8d812232328d4c6311dba3bf43d886632351480621c942c8b5718ac2d551238242480489150d38c1a4312819c3871db519c63c991408cd70d9c6c682e921a640cc7658ecc8ccb19c43358665279b0e0c981d2ff279a4c0c37e544b837a020c0e054498d5200dc01a831aa88f12dc05b431d8d520c5c188831c8c3710dc30d4c71807e31c2a10c607095e508286cca4526222ab277ed0311dc63b72304c4250801112630484491df9097e30c90d883a7087c12f81d303cd452630b933f04ee4522a22c44d0cad510e1c28edca88309c48f252d18cae4b4432c543f996e15d2a1ece3f0b1237f265bc81b0f4515762ae8cb6a87709a406a8264a8730e3c1c489c4a86f0e3438b47d587121f52871c38d21c51f2679d871688931f242244cb7812232da336c7170e2a17843365433898a50caa1ac61925c21972a19c53909b950c69f58efc9d9f159c76753998d7a4e62a17c631048a0e5473e90e0a85b185c9bf5085a10a4382a15c6a70dc550963529424a853174432f54278f260bf2a12c6370d8a166a847c38f211d508e21184029f531b24372459b8c26174493990090b36195c7d486e0a8431a5c37e881b0ae9507e0418178a83b1a5c818527b885e49eaa0dc30b0dcd50662b39304a82f1f9c2b953a98d464ea2a0ac575077612b4164865ca8270eac74554118e5a1c0277ac4cb0a8e14ba102c2051de9128625084a5018215b2a07c22d03b60a941054c71842e31c2003c7630eee001aa06c0730151502e13e92e8a81304ec09a86c90205501e3518706a80b391469784db1c7d37b66ed8ded09b6349aa01c1551e1d50063ad8112a7ff0074031811aa7fb185c992868f1f624dfa9fdc2531e293e0e25a86391f05424e1299092a7f316f42c7c58f17be1e8a9e2c0f124553e667cc8fe6a1b71e9439690db1f2d4e4616d93c4a6ff1bdc9c852a180ee4a82926c0d1249900262068008825f015409752b18c264ac29bac6cd26fd43a630b9374a1ab1bcc86a4efd8d3a3bf27c9c60b21d10c061b58f9283b3076418050578d0a415a95dc04925754fde30b8658a7870b9c9e18d78a7eb10b426053f3a41625149ba461b896a12821f1c61b07c54fc60488a02a7df035c258444987aa1122773c0c11dcd11262578448a29f03c48a753ed848a0d12832d0650dfd178e78885e2a7d72f7c37e53e985aa4baa9f3c3c507c94f863ac9166a433068c90c4cf78c3218ec67b537b8c721292958c63526f5433631c90cc8d6b1ad427b84fb07be4f823ffc1d525611dce3b987fea7971bcc9e553e5875606fa9f1c42909fd4f8608c806ea663092499850df8c46437a9eac64727a94f7e76a922ea7bb191c86b53db8b5e14c29ecc2490c760b5415f53d78c760b029eac0c105814e66173839327314f4e12482c0a7a317bc2fb8658a0eb41d43d553cf84da09ec30246b3849a0b7a0f6c6130d6607b29e6d2ff20d1452621b9148a797191c86a4a6b8c321962381c703068927d64fa8ec914d546b6174831d01f246b29e4c3fb07a149f602280430371445688a881e809f013c93e53c784861eb29e2c23525c247a29e1c1ff0f4e3c4419553c1898a2cca9dfc065016b02d481e413d820604f29decf3b20494eee15e823120794ee61188210a76f4b640bb5327896a4c9a8a4c639096a4d8c2d984688e670e543188245229118ce05282c6886b18cc21a87328e471c8439186430ad53b5e3098ed6a76b0b942ef53b38c320a3a1eec3dd07a146de7598ee5236d4ec630c8290912b090c3078894a46308b491853af81ba0312760c3831d814c6e124931aa75b4bec99a865ca7571b3434953a98c2a1c1a0f6c3e303d94e9e1828692a177090416690baa74b3acc3be53a38ea202a298ec60f261d05360a6931ca7430e241c68a2ea1d70e3488b50238b8a43aa357c6af20454e7e0718fc8a73b092430c82d526614e6e31c84b50cb5177e37785dea7334bfc987539781823cd29b1c4b526c64cfa9cac0d10589178e3d385e28bbf177c339880d1f4a178e41691b68bbf178c2ef4a35871a28d29c9c1c1037a020c06351218c620e348908f40a72318ec7ba538f9ce2399c26d8d36a71b183c834530d8c764c329c5c4250a594e26297852d09a210029c3d09503754e161c18a5b86fe296a9c1c22d05bd4e061728a64a67b4b6499e537f8aca1c8a9bec1651b15) (ReplayFast.packedGroup 6 0x253e02280471599240e5d58b93064e2eb23c5c66915990c862bf8583052e084c3c583ab17fa07fc10e8c2106662a2c52e82450afa2d441938b9b06421a3c33c93ed0f521e0c4818b53107e287c4d882cd0c16099499d81e1160a0c6c7d9921e920715fc2c1829704261e2c1d58bfd0afa07fc5a8931114b91e2e10e85fd0d1e15f42bf8b75129e0d8c3c581ff16a226c4481883f04fa36345a98a8b0d2e181c1718333175a2d840bd946c9207253c5ba868f0bfa0d8ca3b878b03fe15fc2be8b51043a287c4818a8b06d22d4c34b8efc92070ccc0f28be28f1715fc2c18297042608745fc83330d1e17f44a783630afa2e144d889ad12da18b41b3836912c626cc48191cf0f152e162bf8583052e084c4a78bab0d1e17f41b18b75172e09f45ac817b170a48745df4b9796ea0a5c2bf858304262efc5bbd3391e61253e2bf8583052e084c4a78bfd076206545df494f96ea0a5c10e857f286207fc4a791c7076230841938bc91736053c7d64b75852e15fc5f5943103fe253c5ba91c707622f2460891d705362dda5bac297043a17f4347836507622dd46078327172e066c5e04b758d1e17f41b2857f03fe087414d82cd143e3634545833316ea06dc6114beb8afe160c14b821317fa0ec42bf8583052e084c5df81a3180d2b365cc832717f5297657381ff146d22d6360862d072241e23b9c06b00da0d0210ec773116a1a0433c8ed3043a3c843b94a1d82b60d040328fc8929330bc62743bd97d62f3210ec773116a08744aa9011007215f42c08feb08520f942f985fb0bd60ef4a3f865a843b22d42f985eb0cae15f42c08773043a10a41f28a5d007222d41dec5f30bd612fc0ba8658843b29748c388b5129208743b980390be615f42f5857f0b020ef420f85af0b660f9423a8443096a196c3f68a1d17a22b342798463179e2ef45df802f007e2e0c5ab814927dd2b3611c85fb0d1a17ac33c846f09f603947964a1d943a107420d8c5c943b44cc63643bd94ba287456682c90afe15f45a883310f46209439883bc959b15fc2be8b510d2e2b344a48773116a17cc34685fd0bd6160433c865b084e316495b83e509f6116c25f810b051e3cb450f833d20622a2c40f82e303ca509a50eca5d0ee6461c45a857d0b0228746408c2f084e0f9425f8fc917d532068c388b50ee617cc2f584ad0cb632040358f3117d5320601c87ed17d531662be858123dd30be63185a518012fae5df85a517b528763b98a1d256e019c7e48bcc943b25245f58773116a0cc42f9868d0bfa15f42f585810cf230bc0368239067a0f9432d8c1308ae116c27d828f16ce042c1308a1d13d627c434b82e3222a1e8a617c8b514ba1dcc01c868d0afa160433c8c2f07ca316422b84bf1f9d31662f985eb0cb61fb45e64c2f8ee60f7c2ad8c5294bb461c45a857f0092254462c8c80929308d42c1857d03ea20fc8fd830b03c21dcc1e99187116a17cc2f5857f067e2524617895516a62b3ca4384270cb60b5452e81ff070a2ff48408c06985f181c34b92b90f4525262c1857d046a07d48fd830b0ee6461c45a857f12922d44a43841f185e30eaa33c15728cd461e2bf858323d91dce3b988b50bd617cc32c94770cae03b411c8681230e15f4808815f0b123f0a3b9c8b50d0219e4a4b86de8b871dcc2e15497916a17cc2f59497085a195aa4bc15f292e22d42f985eb0afe160c2c086790cae1964384823901da083c9319261055600a4952895118b3302c2d28c58a92f22d4640548ba38e4c92a43c5eb0bfa48942f9806f05ba4baca45828ca863238c4a881ff116d30be6178bfaa4330c347f945899902312c2c48bf2a3f347e45ed51c782d605b47a4513d8d3a50c2840c5fd0d1e471c1d54f45835e0d8a47bc5f30bfa17ac16c82c101c2197245ac8b50afe160c11e820f0be617f447b82bf058e037c7a28ef917b93d162f985fd17ba486463e48f7916a17f42f9857f0b0608f410788f70caa0b040708bdd1377067c77c48f797ba30b489e8c7c916b420411e94a10682521c45a88f714620e1c4dd48b5a90e08f4a508341210223dc2fe868f0b06160445a8a31116e0df451b8f4506c9521e6249081847a0eac1d894a106822f740ca8fc91b1a525a47bcbdd0be617aca5388f71fa6197247bc57d067e17ac84080e9107e521c696915f11c6255498888f6a94f019c7e454a5847a1a0433c8c0d1859528e11e83412943056c5ee549f81ca52769308efaa93715f42c19474a93317ec2be85eb0b023e1c23783e49863470c1f24c2d8be617ac32e4b6396c630b42238c30a863181ca1851a7a34e2e42a4bc5f30bd64204a4ac0eb0cb94d9e2c1858100b64d9a0c7c29b031d524e4098b1a841b08c4106479b8f362e0aa48c40d2455523e02f805b05bd2f9e1e984fc970f2f9c61082f7170d523634086790dc5522e01b85fd0bd60a440f780e700dd522622d83e4a90f0b6c16e8fc2a90b13bca3c5483829e0712a40c1831f5a2f72a3fc46f01ca05d27fccff90f451e1e8188787200d47e68fc8bbc8b1b4fac2c642f985ca0be2a3ecbf3183609845b748038462200aa3dc1cf178118262bf85810c1151e621492b6a8ef15f42c1827928eb08cc0fa54738be217e432c508181d242027e0c42d1f8136c66d88ca104c2370a3bfc77f0f154d7e071828e86bf4d7c1af5471806a00dc443892d122a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f8c34692b70cf213ec2f585fb0afa16041f289eb08dd0f7e01c868d0afa1604035806900aa018c0ae92b707be0f92097c5fd0bf6023401c86810d1a1a3c343857d0bd615fc2c185810cf2012420f89451bea0f9423784b7091204bc0e381331dc2521480d412f82ba04ba35ac0a5189617cc2fd857d0afe16040718acd14ce16bc20f8945094e0f942b18ccb08c61ad40e34a6798962c1462580e30afa1604533846322fa0f92533c0e31fc617ec56685f3014a129456780e314ce073c35ac0390d1a01ac0348055256e0f7e35a868d0cf20f7c27d815524c6046a533c57d0b020f94036842b18ee15fc2c18a67162d27c6071846313e12b3e2be858116a62b3c566846318bd2d4e2bf84750b5e11dc582cb0508c6314a5a8cfc90dc92c162be8581159f0f940359214959b15f42c0842729112a7e54f8c7c9597318423b8c548b1b1a5c303858c9567053c87e4a9f9f2a2f72545c6810cf208ec60680551f592a26346857d0b0219e42158c31251912c62df84b094cf16941078c0494bb03d4095489b8652226a514c4ed0ab1289e22e92fa93e3028c41f855a93d705547e849cb833249da4a3c1950391243e075948291ef0ac482448e382b64c5a465c19d03910c66347867928ee0c648a248b78506482a438c2c712060b0a407c3891131161e1c48a2886431ed47ab42cf8be617f40218047058d08761c3837d139502ee10e80bb144e0c8c1d98c0b1206306a10ec87101760dec2f985fd0b0e240c1908a31058e238c10e82d513e2526c407857d159608743478679059d203ea4d868f0cf2251c3478acd101e0dd2438c6790b0e20fca4d89f10afa2b2c10e868f17e62f740f28a67243a0c6a2c3c5f30afe02ec2c1837b0bfa0c8451882bf041e01a4032947b043a02ec2bf85f306f617f41908a31057e160c107806900ca0ecc910432191c2238c05d837b0bfa1a3c8c5838b06ca471c4e340bb843a1a042f985eb0cf202ec5ee86e3292a3f8a05dcc3d01760c8456780bb0bd619e43838a5d047651dc47088e30afa2b2c10e86810d1e1b8c2ea8feb129a312c4388a9f07aa2acc276858690e3087434086790dc602ec47085eb0e0e297411d88e30baa25347f5865528ee1a3c48781590b0f0c6c6848a66864315f405d8acb0592232a167c3171f8e299a05dca890b0e27ac19082cf01750c8605d858713d60c8410e86810bd619e437082ab0476175443888b7181a2f72438c5eb055607a447b8055290221c247bc5eb05aa240c47b86810cf2087437086e328ee1a3c8af8159128f0c6c1bc490f8bf617ac8ee846d24c20272481c57f0b0608b410741e983d2011c2f985fd07423f140f448cb9ece1e8a167c2d506e902ee2f985fd151202ec54582cf075a232c160819f036e2f5a465c57f0b06083c4a7806500d2073c5ed42cf92062a242fe85f3201a1a3c10e88cb03d23e4205dc68f043a240c46585fd0be62a2480689eb0b0e0c8405d81e9059e0d9434085bd043a19e437285f30bd6196c216868f0d0e15fc0e48bc3178236ec5d383390b86151c2a7813b203e2e545e68b9d064e10445df8ef705722ef44878b73005e0344859922e8b8715645e942cf86a207245e441e98d1e522a05dc58713d62a24481868f043a232c1b980bb160a0b3c0f4813f0bfa17ac19c8bc306ea4d7c0e742cf8b7a08743408679059e2fa20f4c68f043a232c1b98b05017607a2167d4850dc907a62de821d0d0217f42f586790dca52140f48375242e0a3a0f4c5bd0afa36a48fc8bc1177a2f2c4a384170b8607a41679130919751244654b05843a1a3c33c80bb0635243e2f985fd0afe160c160820f00ca01a40e28ba7172a06145b940bb8bfa17cc806868d0d1e15fc2c185811dee0c4c16082bf075a02ec0d881ab2259240e17a89eb0b0e2a24481890f043a07241998bc29207240c0b182f513d6161c2fe868f06ca0dca481c2f50bfa17cc544900d13d6161c10e857f1206243c15f82c3175e3bdc5668b86921f0e841b9490385ea17f42f98a89201a08742bf8583121e1ef448182c1041e01a478783331759240e5668baf0572240a566c0350b06160404180f90051243e17a8a8913d6161c2be8583159a243c03481f716092b3617a821d0be617f42bf82c305823bdc566490f8bfa17cc544900d13d6161c10e8b5316a2243a5a9c57f026a2d4c01b8ef71e92020c4814b53970e2e041a8941e921f3e6c17a85f30bfa15f42bf8583001e00740628065041e07dc48782bf17020d441bb4b5185ea2a244f585870be617f42bf80b9160a3bdc15f8373038a0d445d34b0585ea27ac2c3821d170e2b365c0835106e52a369ae89de951717cc2fe82bf129e311a381c2430e052a261908a5293d7161c4f58369107e0874340868f0afa17ac2c186790e0e1b8482386e30bae51444a7831b02b2452c93188f70756312252ec21d23fd27ae4f58a27843a309250fc19f039927ae624832113d60ccc51383a11f2127ae2c3883f06dd253e2bf85830f1708c410745878cf217ac1908c290e12087460f8587066608743c58a27074207245e2478b8d1e17f41b18c1f129e15fc33c9449062e0c648e38ef70f15161e2c38b99075a066c5e24587943e087460f85fd0d1e15f42f5857f0b0619e41938bfb041e3bdc1188f1f062e2f9461d89eb15122a3453685871f31287e10e8333183d) (ReplayFast.packedGroup 6 0x15fc2d78945256e2b340758c59014a1ad409781910a8e47ca056c0a5189600e434085f30bf61a3434786870afe19e405783bd009216bc4a280ad094e332c2928a8903c50ef605285f30bf615f425289930bf617cc05284a50afa160462580af08564a3401c868110920ef4a528fff189610ac42485bd248e52642c643bd814a17cc2fe823b0462304c5ff82c105362592057c5f30bd602bc0aa8f310cb502be4ad80a5077a2e2c62b857d0b02232c5b3802d015e106c2fd85f3014a1294069803b0afa17ac2bf844308de4ab47f5899513261d1462885bf02921ce21dec0390d0217cc2fd868d0d1e1a1c2be857f0b0219e402485af083e25142d984a707ca332c29291c303c73e5480d40af814a17cc2fd868d0afa15fc2c08679189e16bc20f89450b66129c1f284d7199614942218b9f015a2e348e1916716d21d6c3a392ac815b17cc2fd857f0b5e129c4a285630afa160420f83e50b6617ac27991d90d6901ce25880a5189600e434085f30bf617ac33c83ed03c60ef403980ad094a02bca4288490dca196c91187ec815f01cc0568c63082217ec1f685f3014a12942fe857f015e310c3a0890312923004163829f147d1d062f985eb0cb502be5c685fb0be60294252857f0b0602bc3f78949132902be0168c630076029460a8b79044e1e6c3a08c5d02921ce43a287b7015e48ac5cf80ef033641023dbc57d0b02135c1f48c5f0886118c9568b688e83056c2fd857d0bd616042148feb0e8251e23cdcc63044e17ec2be85eb0b020f7c2148feb28f205743a0c3e509ae11bc05780e3240e2e7a1efc6810cf21b92056c68d0afa160433c842718b203ac95b83e5088602b48a8818307be4db427d43df82aa02b42be8581084e0f94221915103063e22057c141278901ce1f68073019e03441ef8acd0caa2d72039c57d0b0210ac1f2844307da01cc3a2874f255a0f7c62c80eb159a19545ae8741015e1d360c186b48e830a5c14d880316b10f7e2be858108560f9405285f30bf60f7a039c57d0b0210ac1f2844307da02942f985fb00e6060c8a880ad07bf12945b4846307be2124923823b04621e6c60a829b180102b65668b6e80e70fb405287410f6e02b4039879b18b203ac35a40ad814a0fb43db87410afa160421583e508864a3434080ad0e9a1d0c04a879b01d63be47ff81cc8f3715f42c0842b07ca17cc2fd85fd094a2da4231884907be25943cd92468f6f10ac01c8a8a8e8310ac01c829710061d04600829b151630523a0c29710062b3432a874100562d6414d8b5c8e831d040758297100600ec5fb87b717f208941fb936d18051ede0758ef88e8303ac01d829b0caa1d0477c8c0e8e83086c1fb936d182d0fde20792ec877b15f42c08bcf084e316456692b707ca2d5c221802b00e6033c04a91510e8a1d040c1874b015a0a5c1de8803177e0a6c32a8bc0877b1d643db84d700762f6c208898b17a252145c19167172a0ef45e1814704521ce21ded18717b610441f683bd07ee140c828498b882200ec34686790a6e4bbc27d8bc3241a2ef411192f70cd22e520f1c3ed096202942f985fb095a12940f18c4b17a60fb42be85811326262c2de842b1f0e16362c68996931715fc4ca85f30bd60ef4481865a83c7312c0f1895b81c627c41ef81ce9197488c1f241e3989612c42fd83ed0be6029425684a503c6232c7f58f950d021a342958ab31a062632465c57d0bf617ac2c0846f07be0f9403392f118e5078e2fd83ed0be6029425684a51896212401c85eb1bea2b3c0f1846f14cd078e62583ed0bf617cc05284ad094a212401c8df5159e262c340868d0cf21a3c343901b153e256c07780d300763fac0f18b6b18d6053c2be8583033a1f8485380e903ea305c1308bec83c7135c465895b0afa264c2c18b8f249608540f181f517dd262e34080a50d1a19e4424868f00721a1c80d814f256e51e44c580670fc214ac4c68c6b0a722642567c3ed0d021a342be8581290a03dc298898d159e13cc95b83e9131626447b984430a72060c8a88b6a959f31a42838ba0953f17ec2f984a50afa264c41f89970c0e1a5c567815527d615f44c9883f132e1a5c30385fd0bd62a7a567c57d132620fc4cb86970c0e212462580390d021a342fe868f0d0e17ac33c901b029e1bf44108bf5153f16440f08f31051d299e346857d0b0219e41f483e5085213ea3cdc23105811ad61ef81c48963312c54f84b10d6a2f4c56685f30afa16047f5921108c62a241f28067178a028c13e92ea8d6b1a042be85810cf22d5c3cd948517a62f142799219251a1b92258ca9f18961ad453384b109e64adc033921a8963312c0528a67159e12c42fd85fd011a00e4340868d0d1e1a1c33c8b050212406c9b38b0b80aa073a582c0a514ce2c1488e819d16da05ec5c74b05959e3fac340868d0a56232c2984acf98b200e42f985fb0d1a1a3c2be857f009216bc4a285b31bea129c2798525021112c65aa80cf0056312c5338c59176a3fac5db803b014a00e434085f30bf61a3434786870cf212945d9847709622b3c298901b1fba2e4a567c5fb189631642f984a5007201146fa8acf02660722567cbb9033a15aa258cbb318b22ed47f58bb708321a04346857d0afe160427983e9251a487c2218bbb0a622e4c0a28507161612c45864a6787be460c2fd857d0bd616041f2846f01d6)) (q (ReplayFast.packedGroup 6 0x22641c6805f0022082c01c87f90f1221a23cbc1ff1fc11bee30b861910f5157601c87f90f122502262c38900be04dc008820b0d7a1a6437f88191d6643ac7ab8789115d0f8e1ea8914872f3b9475983970cd904de7f288870f2e1fb41f1869d0d3204dc4238853126904de3cb813710861aa43f684d700ba01849e3862f0c52252448689410b921b1c7cf85510dbd0f8e44383e30f2e0ba409b84c511aa4f1c47444c585c21e5c17484c509aa04dc314893089ab1a1435486150b9223dc78d44c589aa1fb409b88df11e62a5c9e384c50c5e18a449389131f3e252a1f1c84d026e221c3cb94490662135446a83890d7a00cc01c83e30aba43a4489862f1b6a3d022d0c037007218742d0455d8aba24d21f1c1370fda1e5ca24833111aa24741f18853121223b437d88e4923b0e2498c917a921323a409b803300724f1c31790e912111bee019803907aa024465c44d58c1e1e5c35487ed09ae04dc007801311aa1af41c48f99271a1bec474862f12621bdc17489090afe1b1c3498f9f09a9210601e85448f2f1e5c7f288868f2f2474497895b03ca1fb434e857900ba017c1a087971081256e3f68035006e34aa3cbc7ed026e1bbc01a803700721af419987971a5213646ff492f84ba24742c287ed09ae017402d805f00c251c441e49238d92154248ec039123a1fe4461491d923a248c02e805b00be0184497894987c624d2491c0390ff2256c46c49159d922f7c75d455d8fda24041ea889309ae00cc01c855d10a91fb602e805b00be01843f68923122a0f8c497492380721fe446c4915922a1fb448e89350d5604dc1c48039006a48dc4a4892292b704dc1c4860f1d921a6c40f86fb1e2225047f081fd0f11252609b87e310323acc7bc493580721fe44a149298e5a1f8a48ec0390ff2252248ac7ed00721fe448c48fb8d8e172436f47ed931a1fb446a8929132220c439787a3126a3ecc47d9099122a3b7c48449158c8e21347d988fb00ba00cc7f28615110e19740488f3119411fb64678991119e2634416882b0f261e9448a887f0fda256c4734915922a507448e49159fce24540f282e30d3e44fa3f6c7ed0f4624724adcfe712b5264e16482b493231f5409b498d91aa04dc4c5c6bd10323acc1c4871492cb1e24447495b9fca21fa48ac8bf11ce24546bb459f8c26167a4a4cfe51119248615a88de922b22fc1b488e690c70f540f28e088d6300f48174347806e00e435886130b4104de1a38137127506361c3818c90971834a08413788f604dc4314849830a355a3f7cce31ab606146c54727a1aa0dba2f3c69109f907366be8cd71aa104de01c8035246e017402d8183039a003c09b8921235e23521a3c3471275162e34c9378868f0d1c48a447b874e1c4a196c12706590d1e42686c500ba016c01a81cf068e2024964884b11d221244314347909a017402d81cf006a00cc007800d00c215443938171068e156423ccd2326ae36121a3cc990e4e218c362864500ba016c01a8033001a00dc1f1880920521c847dc892d11aa23a4289837b018a24242bc82e70de205943f78cc3068e35cc6c088871f4a162c23c847b0486179a481cdd9268a348a424c1651092326247bc2ff0e11232e312828e90a70da46bb484b801e00340bb48499b06136c68a484791da0f8c479484391b20f8c46f47ed86d61fb2401c3671aed1c0e34c860f0e051aae01c87f887c71aac1f147ef90c600d43f6836d109a07144608165021a34523f6c2490c4648923efc0470086180c2fb82c68f6f107c9f3479b82d60bc4992474d805600ec8fe47399e66435c10546b5871e0e0451b458d8de61bdc1b9454389ca13c434944b184e241ea20dcfe309f90ef61ae8176859f03340e742018afe160496041e387820fc2097c201025103ce06f88f6807f461c01f40ad81e648aa01fc041007e2ffa039c07317ba312c01c86810cf204bc0f182cf085602b2167c12f2021078e6258c5918f104be0ae8fd11fd6521453380390bf617ac23780e302ba160c2c08b7d008601ec01481c70d1a1a3c0cc8193021102be0ba86e0815b1b8c0ad94a500a6073a039cc4b096201cc0568c4b015e488c95b40af989617ec2be85eb0b0202bc097815509e6078c1f2921508dd078e09794850856019c340867916a104be0e4857f08ea16bc56580a500721a04346868f0d0e19e40ce8197059e078c097805520350b3e340868d0d1e1a1c33c805301c6406a097c5fd0d1e15fc23a85af1596065c0d18365025e1a34340819d0a62029401c86870cf2078c80d805900ae214c42382cf109620ec42183ef072231020f1c68d0cf204bc4f884fa825f3fac2fd85eb0afa160421483e522f211ba057cc4b13d6316407580ae81ef05048a740af8d1a19e47f184fa815b15fc23a85af007215f42c08bcd08ee2f3c5eb842718b22b3495b83e516ae135c22192ad0e8a1d643ef80ad290a2f4420780af172a141c0a28542815f029402280f71bea06a433440ad89ae1a042f9868d0cf22e0c27d9167172a145c2b4856b036a1c82039c4b1189601cc0568bcd015e15f42c0841f07ca16cc2bf89450b5e02942f985fb094e14945ca812f08c62f4a097c44309ae17ec2f58b5708de4ab4279874527c22e0a057cbcd0afe16bc2448bd6815b312c2be8581015a109c62c80eb159a0f9422180af16ce1d348a840af884e) (ReplayFast.packedGroup 6 0x24ea007c8210e0100368dd843500261aa401a80371db20d9c09b805d00b6017c030800d10760b3441b400d80261aa401a80371db20d9c21a844500ba003c09a805b038a003409b80c300661314439871305560d4430b901d1986227c0c28c8c898b10d400986a9006a00dc76c836700b601740e2805f026e00441058033059a259443b81ff0e26323c68b835102f635d2222c13710b60b3442b443580ba46ec009805b0d5200d401b8ed9026e0d9c1f1805f00c210d441a883721f620ea21ac01300b601743548035006e3b640e2813706ce523c007800d02e2203a1f1c0130d5218f40288137006a00cc01b895311660f8c4808445098a3b641b3889310aa184412082cd01224cec5ad8b5f0efa10d448986cb0d8a3d82365c63d07c6240400984c50d5200d401b8ed906ce224c42a8091026e22cc166844500ba016c01981c519211316262863d11e6237c02f81370022082c45982a10f12252a262c63d026e22cc16684c4888b11142cfc6190555111609b948e87c7185c155c63d0555099e2f487208073180c236401387c618f400988c90dda04dc44b80390ff2172446182ab118e1a5c30b86190ca218b445e887504820b341338f4f088a38fa1f1c63d00260f8c09b889705561864a478875059a39321f1c013026e225c31e8037007216f41f188c305561864a478875059a50f21f1c0370072167a009c63d026e00e43fc80131166250c34f82ab0c32224c80381e50f021e4c8a088de8027004c01c87f9125a1b2c09b863d0556186437d88a307c621ca37dc63d05561864443869b200e07941f187810f26450446746cb8c7a0aac30b869b00721fe409b86fb0f0e227a009c039006a48dc35387f900a204dc02e805b0022004c02f806104160d043c484030d961f4447087fd1f851f4602f863d0d8a0aac7bb86190b7a017c09b8011041600e43fc87d10fe215742d488d88fa3017c09b8011041621dc2d489648d97017c09b801104161e2401c87f90c7a00dc4568899115e1f44155861910e518f6330863d00ba016c40181cf026e0db4a478369001e003444e8879108a0b340bb880e8c7b200c1b487ed026e00440098061108618f436590711f5e20a482c4843908616f4378805b100604dc008800d06d20db412d948f0fda1bcc019803700c21854a0393050c6e197438c860528fa21dc17388f49087200c09b836d291e1c5c3f6483d86fa4c2a41cc7070c460dba414c3a91d9e15941ff42a1848a0a82401c80300ba016c0e781370d461fb4881948f0de60184414834f260a18dc5ee8615280e197438c860490531c4c3f6480f806a00cc68c48038fda04dc40183a90e25200e3f686c50d46017c02e83410dc6004400782f30de6018430a940710021544270836f107e1a4a3f6c05112751c5e30a86370cb116861ca8806890705ec6c7434785ca1cca028c347071a120c16685a100a21af446f86b90d7a120c12e81370c2a46e446d46ef859a0e342d0c7b521d5120e24180510cc2131644986190555120e1a3863100a2120c4498619098a09143d688de898b0d1c3188051006600dc479824d10060a3c46482c91241120e2d0836b098a1854379834700c2501c24186ef15ce22ec38b85bd0b52233238bc3470c2a18c470d82c9056a2332377c4c5068e0e54318871710561e9440388c08cc7511496844838c6a17247ce878928be472c1378f290906113496845a1898a21d430a8347026e0e348dc888f1eae20ac3d2880710f220dc02e805b006a00cc0e79003219d13161a3863106da0da443c82450f5a21da1a3c137115107b61ca884280a300e43fc805110a6168409b81ed112e21cc45681e5026e21cc37c8033006e20e41bc8ca283db214c0f6888d0f462064759839b10ed07b602884c503da1fb476488191d660e6c46c41ed848218c42d086ef00ba016c02f80610f463d3c4108bf503da02442228ebb107907b63d188191d660e6c41087830b420904306826903ca22e2028c8530b42110c09b80510cc607b4423887283db214c2d0844300a2198c306863103da22344768241105107b642985a108860144331860d0d2e07b4477887883db1a5c44a87a310323acc1cd88cc80a30144007800d00260d1c0f6466385d2512419881370cc622b44078e228cc70ba4a2483310b4221a44468851102a0244331826690d30e3431882e928920cc437b85a10c1a131434b89071ff241a416686bb10fe223c8e2888290a700d401b88530d5221a41b38ed890d3214c01c90670b42183409b8869113a23b4318838d0d2e41a435e88cc90d300e483385a10c1a04dc6908843115a3b0c44c4853898a21a442986311d7a168430690690d761af44688035007248dc46748698d2e1a6c3f648539d7a168430684c5026e225c451869b219604dc01a80390d7648dc452484d8c6a517a2d0c5a10df61be41554843848a4c3a2d0c4c5108616843078137115200d401c8631246e1c0440c8eb307363d1c4684829872a20a2423c8ad113a226434b931c8b431aa447c85a112321a5c09b88a3059a0e3444a8ff911ce0cc417494489087131409b8843114622fc31882cd056a233a421c137068e210c44b88c30c620e343e487a290870d1c09b869b108622b481881e5103e1e4c8a088988f0f1e1c47e48438c623b2440c8eb3286d1fb645f8347118513162628699026e))) (q (q (ReplayFast.packedGroup 6 0x3c9c9e7887d24b91ee607887b8959f05742a8461185ca1a6c30844a18c8e12824c6c01f1319083e0ee820e959b15a47404acb80d6046c47c4ab9a58613f254fc6bd0d721aec55c4a8b837206f40608568951305ec68f4a6781be01ba52dcda7199e35246b98327058928fe4eb8ae302ca268a4f8ccbd1b4205ec6a049bb8a8e132c36487bd24b63bd429885630c111a561e9869500e63fba4cac16520e926468ea81c3037a0374037498d803a0bca4b2c047046201ba4adce6726e239aa3eccb7f0fb1254e083869320d605da4a6c6a312971c2c4a4cfdb0aad12ae2f785e9008601242554943a46e1edc20b49418d923bd249dc0c10a4124d6364938b0dbd0e4e1c98a5b15dd0e4e51a8395072628ba498c3311e350cae35e832a925f009401382f2925b49849318176924f01b4034855092430adc80c86048e1b1aa417483690e192476418872f1dbd246617581f4922b018c1a0491383c20cc418b490d841608bc11886e08fd71ebc3f5490987121af417386cb25fe3f52480c237047a04d22e5c4bb05b202e42e5865c8f0316f43c048fd8b8a3b5a47cd3e309f50f9e21583c907cd23de0da866891eb185431b865691e7039c13a88efa4aa4a9a476c0dd24711d261c48db50fa904be1b191950d1e0bc445640a9a502111c3a440078afa1a9434940039d6a3b72000c219000e1d3c0548001000604ba474c15909de4a0a0a6c19d0299239e0d18fac91cb08cc18b48e18fce505246fc6a30b923e748e5934b1e361b7c216815f006908b636385c91f3a08b47bb48dd86d61bdc31c8437096a3e0c72c823b05be019c06f91dd119e3cd42528f21259a0d4c78348db8cc2156246cc6f30c6a185430240b7897602da46aced524e908b611d822d16e1234635684fc919f10dc8ee80df128a1292466c0a10146007487648c98d8a1b8a463c2350681230e1c18f4110561e9439686ff0cce334a409c8131e724092335c61f049a0d9c6c681f10cd648b2007c783001d05a607a818702d1017e0a8819b00bd2306108821300da009c200400d801a3f020f4c00d03d122fe00691c6917b0034a5248bb801a519245cc00d254922ce00694248b3700342cd48af801a4ff2456c00d219922a60068ca4914b00347de48a3801a4b520bac00d02e9227e00692ba913b00347774899801a41fa44bc00d20f9225600690c891270034700488f801a3aba446c00d20350f3e00683ce910f00346064883801a3ec243fc00d1eb121f60068f4c90f700347b14879801a3d22014c00d005101be006806e90ef1bdc0b948758522093c126816e90e718dc9b248698dea4eaa42dc00d0d160bc4177824d2199215e10890a904621b9a09ec68d0d061a2433d813c8f9317742f087c90df92156006842d1f4d214e0a181288a7f14fc8b1485182b245d21fbc04107ed00be0178c708fa318e43e8411fa90a047a05ec56301790d2e344834a908f1bdc84948458c0e3b0a10ec3890439210e06e89ba8fc3053c3f043cb8bee0f2a21fc57f28a5085e21b944683c7102c0f14051887e01420e8c21703a120ee2c09200906f13449e4483589a25152414c0cf2819203e354909c90071aa484443178d520c5a3fec15702b21b9a3f8c6ad20ad1fb635491428faf4b6471547d1886e4d8a3c3c639258d1e063548c5a8efb1aa48d646fb8d42443a365c38926311aae00684310476253234fc72d0f4a0b9486285dd068918f636490ee8c231aec9e644df8d42137a305cf8d21ce23722cfc4cb0b3d0f8e265854707c5172e2f485ef094916ee33a867b0a61167e02480450a8e157636485308a873e0c72c84b50c2e10dc31c85810afe01cc94583d3094a43a48ee922705aa482a29fc00d0c763bdc36385c919ee479c79386a90b350c6e0ac84ed124604ee0ac9176826b1aa418d41038a2e42ba064c151026a04ec29381028023185c42687890afe1bac7ce91cb0022503c7918652818b406406480c50982021431d8ba8898b003493d43f182b2150c8ba40058ea21f04055800507e111160ab9052823f13bc0ac84290aa21b6c36a86dd2546047c8c684d1255510d697d809f05024952027c0410a7e14e4027441789961b2463343fd801a1a0c36f92c3047a41da099c0c10c8e0e8482540bd801a191c36783fd0b763b9c05e82091eb23804099853487c71a9c27d434b82b213948ba42fd853a0a6c71242f999e233a414c8cfe8557133c0b842698d921a9ca3540ad84860b940f2869f0c16208440f881917ea1e0c3c98ee51d760994a1d826905f20bf41a58417044a05ec0a380ac84ab00343458fb11ee904de010802502ed04ae6eb83b31b91030e20a83d6817f034406a8c86815f05140a18e5a80c3054402fc7d70d52502202ec1a72085016e0a2812a80a3095405f808c806f0034037817504761b8201ac00d01da3bbc05740338c2617448b0401382f609aa008c6170c6a12f42e58656801b04dc4548011001a004c2cf88788023167c00987ed001a04dc008805f0e264c141058877075215942b3896511061fdc43e4013801a004c1bf83851199004e355813704ba523c16683e3001a004c4768ff9119a017c09b801104161fb40068713260a0ea40da90211c29004e3558241059a0f8c09b801100be004c3d1820b11b20a842ae4013802620644128ee50e620d141db82e106625122006c051001a) (ReplayFast.packedGroup 6 0x322e7148299053a33b22ffc76310090fce20683f28907120c69745ed8bda17fc236490d8aca41c21fac3c108160fd20eec1dd121931ce6ed87531bc5296e1308a5b18e5322666c8d53030a360229ac5470d92156429a870508d9216e6938ca11b16216c6ad4c8790ee4cca642c805000a1d9242dc8051fb249fa271c68f10b5084e85482128793138c1e448df811605da05bc639016d172e30a88de8a7f18ec2e54445808e14fa07dc0fb0889317e1c691a8970705048cc4b0d961a317a438c5f310e123660a08b828b2f08dc2cb48378afe23621eec43907b9186e31c861a86971a0c1a5443d887a20da3f8c68b0fe100d62168034990301aca344c778d3651b244fc6f7113d31ce6d58261192531c662c81728d6b0e2c35a4c1fa4aa307a636c6f518d131ae3798c698a965022633c3510755318e18f93d498c315947bd45359e9616cc2688534837f06e428b81be91ab32fc6a18d0d1ade235440248c18b62230262fc5fb0be6129a62dc4230801316637b90d098af1bdc1aa88bf0d2500066e18ce301a2000262ac6a70dc1314e1d98e888e8f035c3a34c1f983e3bea628c60303be21fa627ce8b1cc20ecc7254c4d9d12397c1d98e4898973e6c914926b241610dc9e54c4987a601cc15d82b708a5084e8b1821305d60c5a392c725270d311e1ba8373050604d2621c0d301b233d2620c921184d20e641c837298771aa436e833d06160f245fc4bdf992632146458bdf191d30c66d18d4302f632fa617c6f50e3a30a6349835926792dbe0ac8b6e83e707cc3024c258f6e49742524bab8e362eaa000cdc319c630846ad80011b7130866e48d5b064e36e260fc62504ee181260bc43725e5305613b919690f3010c8d1807b10f12ed63128bb5182713ac2364c1182f632b2607c17b195d303635190f0981733846c481851ab1301e1588eb6980b039401b4c039b16356c0c38dd6980313c41f84bff892e51625fec09f051249525fdc27d26692fe634986e105fe3dda5f4c0df006d173e822836e85fb173c03742f985fa0be45f48e3897ef4d6c1ba4bf390062eda5f7c14317bd00e62f88038975b51e45d6408d88760232107cef7041e04d25f6d44b02ee06f25d6c5eb0bf611a218ac3151e492d8643e8b611759246612c8028862b246418a4beb9ca20ecc71a48718bfa21c25f4c29f1c212f0637a810717821e1243cc68f0d1a21e25f1c05900aa1542143cf25062a1a3c1434bdf864e00025edc15922b92f461758134879310a41e492aa84ff09fc7fe43f187e20c1c5db4a678476299a17ec2fd05f12c366658b0c979f026404d92ae979b0c4c14742ab80fa0aaa149c5eb0bfa0a4a5b7cb6f24b52f2e0838351276d2f0e13882810c092f061d28170977f01f407c8176977b4abc04f4bbb8dea1e125dcc42308090a161398284976f056481a40cb8492032a5dac62508dd270e10e89c30706271a0bcd26324c205e25d9c87f09492ebe6b08e4f0652385a143c28725511de62f78778975b00a443d83d0973f00b4018802b191123164629165173d051e0a38d130286346a5d5c3590d252ea65d4840090f3042443c4ba98b023fba5d3c4a716bf128c21e8402839b07345af8ccd0316351a5d0c34d0d252e7e2c18692807700ec664452b8a5614c25cec8a3021109462f882510492431a08ac02d0229051e0a381411a991d1e3ad874724fd299e0218a66973703345ca804300dd23e6023806e89ff13fc47c92df00dd2e66390856c972f3c3497183a8846708cc11c8314972b2e5406b80d319092e5664d80cf19b52e4e0fa8134971f08cc11c8134971b10ac1e291529717190ca0c90f2970f083c77b8f008d9f1b3c77b4b81808e2e025c2c0d101aa32125c1c0f102592e06451802903aa3c025bec8052232459a5bcc031209d2dd606e81ce96e72bac1be8ac28153104c1e080a896e317ac2fd846c96df0c1c1f8475388ee493c3a981e286131aa4184869296db2db4717821f1c052db611082251bf5017e0cd8f0300bd04f628f813c8a5706a42954b6b99aa35ec0c28d4e96d3325468e4b5f839a06240c38cc680030a6c00048499b0e212466f471f833e446a2efc71f03461c8226cccf508ee390226ac6c51c3a072436281a31efd120e2418ca6860b437c4d1830509aa2d7c26c897712ba269c62689aa89b313545af868512ae25dc4d3880128324b244cf898f0fee259a182c1830392060c2ef82ed05d21a1433e86150cc2135417f86e30dc23f341828fb31ffe3fa42de8183130a267c4bb884f134e049c3e688bb1aa2263c1d482d91b650c1626a82eb0cfa1a1433082ff0dc21e2c2de818305da1b8c7e68307060a00cc5af82e10de225dc4cd895d134a269c7f3869d0f521e9c85c8bf52686136468b8d13064e346a182c3050cc12d9e0e483ad1bad2d861ed802896bf0ba44c045df85d2177c4b7837b07121c4c4c145df86f61c4c2ef4b5d90fa11b22efc37d0bbd1a9609c81b88bbf0e0c4be434586063c2a121c2430c1e177c1a2459b8d4a166a5adc1e9108d237e36388de96b321f47a14b578d363d72262c15b01d6131212ac68f04a92d5635493a696a7183c9e1400d808600320f9c1d703e52c362fd85f309492c16274855887e711dc950875307e5165e2cb92d324a52bbe0738427250907662cb81d90d26132c1f342af83aa0abc023842b0b2e)) (q (ReplayFast.packedGroup 6 0x152c2a386c907a213541ea86371efe200430a87170a2e05cc32e85d7001a1fbc9d48861162e155a1eac0b707a2135435186f50a961b2431b8e1d1efe200430a871724e631b4286865d185216f42eb800d0fde15c443289d9162e11244e643d1816e1bd42a585470d920f541e886371c3a4c14059850d0a2e196432e86d70bae46ac0068c290fde27421e8c3d5016e152c29b86371f7202cc32e8671095a2282059d3050a262134286863724e61b2470e86f50a96151c2f785f10c2e18649b5837107a21aa46e383a905fe0bb4175900d0dc21e2c01488bb01660b02338d2730cb219742de8b19126e2d1c45d8449097e2c021eac801016d081639690b4816f02dc2a58547040a1bec1ea85470a6e27443388795a1ce2ab2338d08d16410f562a380b70f52151c2a580b7040a1bec1ea8b4113ae0e3c87088191d6641cc7ab8b131f3e2cfa1eac5370f920e3c1ea87950a6e2c647cf867116951f264ee90e110323acc3ea89c48df714dc3e4891f165e1bec59893a906d6155c0e48a0b1cb22c5c2b7863b1b7e0b3452446fb8df615cc50589290fd11f2658a87a9a752155c0e48e5911fd199636e865e85f70f4c3fc4205816e151c10282fb0cca2c8430a8f9d0a6e274459286718d72423a332c547072f2b644e88b271d8a266a17dc205016e152c17d8615072e24ac3388665162519c60b984750ade072451f8d86872f02dc10282fb0c2a3e742a58537152e15c484785730d721f9c1cb8ae68ae318544328665139d0bee482853705f615c41c786710f2b15cc39790f88ce314dc5748397282d15c64ee89cf139243847cf83831032209c4ed42fb85f60f56846907285f718bc4ee87c9139108162a38b29016e151c58a82fb275205cc2ab8e590ade2b5c0e4820485f711d42b7817303922bac102ca8d1b0d02de17d80b70a8e081459042bf8d3629da102c5470a6e0afc55640b785f602dc2a585470d9214dc10293a906d20dac2ab8615201615c44958abb134629f45088b3d162e444431d879507aa293a2b8c6151f3a0afc3d48abe857f42343ea42058a8e02dc17d82050ae2155433890e1103e3c4415f8f9f1035143e1c68f56857f1b2415f8aa30f1221340fe850f1fc2200c53946719632158c75445719cb219c415fcb1921c2206475987d51f1a2a92102c2fb0c5e081415f8b410d322bec55d86bd0712183483442bf840a0bec31780b70a6e0afc2b88699202e27e454d89318d7a377a2b8cb01158215c476887d4857f18641b38f9d057d081617d80b70ce208141b382bf90362b046508a80840b02dc17d86710c5e152c2a4881b158224dc50a8b4b07121f54417878d2176294431d942d04a60e843cd82bf277e081443e481ba1c220647598f8d0faa2afa17dc54705f62ca237dc36714f215cc40d90b485f702dc2a585470d920bec30a93a906d20dac2ab900b127e2b0c50b8a83169226ac58b83330df618ec3ca8a5307ab1e0c80342fb816e0f541b382fb15862d3c5418b491356043417183330c0e31da338c6171f390f5605b837924ca0f522bbc1c106a206ea1eac5470ab23aa217dc03303c22d3c34c90e1103e2b0c3388a82816f02dc2a383d505f62c849d485470a6e15dc2ab8e59161115de30a8f9d12610bee05b85470a9615dc30a8f9d27521b242ab8ae3134624ac59f8b170c76293c5a2836d192a0bec53e4b4594220b341508aba962f185464d457787aa02dc30a8f9d2752151c29b8a970aae396456a8383162e3d5c41588310f4a1cbc2bb84ad0cba18ec51e8d7915452a5e30a8f9d0a6e24c64988383194524c657387a9a11a3e321eac54707aa2ca2332c639198619621eac0b72752151c2a583d50aae396458d43d5a7521854364855715d60f541b68665127e2a0c4d58a53192a0bee08686a112620bea332c6150c76435426ec44d0cb90f567ce893f169a285c561862b06fa3f9c3d4878d2176329452940b7816e0f542a384dd0cca242455646658a8e2b6226ec547164d0f562a38b28816f0dcc1ba85b5152e2d1405b83d516822c4c5718b3d1f3e0e0c4838b3e87ab14dc663869921c2207c40c87af1d6633341c186651eae0f5426e40b7952e2d142a58549016e2c6a5a2ce5916362c6456a869927322a8a54bc537162a24148428a9719452c565a18537210a2d3a1eacb451f3e2bc41ea8b14968b2bfc1ea8b44999b2b547cf8ae71eae33261c48a92998f151c2aa854b15d22c6458083831f3e2d2c7ab88310e5e331c309936b168e0f547484cc78c7224dc29b8cc30cb612b42bb4cc39b6622ea4aac5c90cb524165a08ae30d324e6455d47c98d3243841c187c88957185c9cd40b78d9218e42b180b7120a196430c84ab06e201bc354833d0dc102de05b85ef1b6524164828955117532fe239865c99730cf40374ca58c76326a64ac6150ba222ec25f809b192a3fd2651d08d1edd328619987488f931f2473e4c9ba7ee197425f88ba914322848704c998c0e284a482c5d10bae16f445d8fc3227a241264ac4730bf248fc14746fb85c61bea056c821015a3e4a649cc5919230d340dc4c8fa01e0aa262bc1c1037e4cbc2888c5712a52fa60218be891ab10ec063458d8b1a2e841b945e99a1a3a5c74e847711a90ace2fb85e908de11cc2758558854f0a9c1598604991b1bcc364854b0d46041c01b801502ed00d6364854b0069) (ReplayFast.packedGroup 6 0x2e8e368865e8967156c74d8d0b1cba35b465e8e47044a2dc40a1802b096638b474a820b004e49ba5bdc6a70dee444c8808707176e0d34270888c887f308c5bd8c1917462dc421f4be7a3a62c540d18fe325ba45e4774930510362e845f3863b07552f9e990865d0c2a156c1ba8e729743476c30b8c12973b1b2c199917a9737340472b8e3b1ad6389c5b8c0d117dd2d7e14e829f1c252d4e72383b31cb92c568e98b15189d2d2e2f785f70cad2d1e3548f25168b1a143704b318cf61a0c3704b2f9b2634cc0bd8caa962b1c4c8bc91d3162a15a433087a917d6398a58cc5211f012c5696e8b150e26474c0cb85691fc645e47748b190e0a36ca58cc4eb0ab610dc5da803917ed119e2338bfd0145119e2338c1e962b474c6264b0198aa249a504ca091ba92bb606782c495b718547824ad78cf21a345f38072956301cc1e98b70954b22641b245c78b8e43a254bc1d728e929e6341867b0caa1b7a251ca7909464bd253fc5ef0bee196a53cc639094e4bd42e48b5e94ef06246c24471a02a3c8c23846b58d6a270a524cc7f232d291e36c9298947f17c42fc865a90a70c9442944a3884a128a1f5c06503ed0fa61f583e900da48f221ac0ed0869286611491729417039c50592fa886b10d45e18a0ba0f6117a504cd87030e355a33bc6770cfe1b924fac0e722ad276e54f871093a72a7c38a49cf8c1e32624b2c6bb0d7a2ada48fc2d52661246619f8cb8920b0cfc19e88aa91d719ec34186de91bf22ec36f48ab897e12f403748a180d64532447c5c91ded220e125802890db07ac18e48638dee093430c84e3025e06bc84548619b1a06bc696485b90560f8439687a314fd212666f818b1aad209e30c8f5a903717bc2fb865c8fd3366c69d817b19651f9e32c8db312c902de31c84b5016e39622f6c5ed08e61e123e4cb9d16c11ea62ac855b09d643a2381cda5198205ec6a246fb81322d8236bc45f0cb91a7e69c8d9902f632c2338cc012255173e1c68db521d514d66928c9f02f6361a288c109289e24641b240c581c20312286c637264111263db92b10b5d0f2631d93bb0cb10dc638a882b0f4a1cb41b883c90d3e090c4f443c9950e46cc50c437193ea2bb2179c42d259d05e6218842d0cbd00de30b8cbe801b003401b80531a0d00de0bc82f30a92151c00692b70be617ec2f586790a961b242ab8b1723ba00da179c5470ab205e663c800c816f4b1425240359f4a4af2006c00d0a961b242a482f30d462fa405b91d327521bdc2a38557089200d428685171b8e0d346498e1d0add00d605b854705e64ea42ab800d0a961b242a486a317d2474c30a836b06d21bdc0bc837128164c1c6ce8c59190e0f3c97e803525b211b432583c886e302dc17986a30d920da400691d30a9615245f4817906e2212443286c9016e0bcc35185472752155c7bf8369001a474c2a5854917d205e41b8803705b21444348888f07620d92288c54b05e6152435186c9001a301401a8be92752185405b83690a8e1bdc428888d2016220c29a41798dee15dc0bc85111741143e17883531159112637b92cd1f0a0d4c44743718dee31a2179c00d0a8e0b868e981bf8ab237c20bcc6f718ae06fc1aa8dc6816f00342a586c90a9202dc37a86371c3a4c146308fb9180e145c47381790d46185499e82e101661fbc43242e18dea4c143518dc70c6e318430a86c9267a152c2a482e105ae0b64931806f003223ac179830526fa2192170c5cf1c3905e605b86c91c3a003431b8c6102f20b541d44179816e1b2470e800d0a964c1447385170c6e31847dc8c0706f61bd42a3854906e21aa46e383a905c20b5c16c806f02f223ac48b87ef10da1c0c42c41fb871a0c8205bc0b7001a07ec9d491d30a961b242a486a30a8e1bcc428850302e6155c635844317d21fbc4328037180a033442d40b78a92152c00680b7016601140fd86f327521a8c16e827d05b6060c8e986c917d2151c42885030aae323422181bb0a1a2fe432a8b9b10b502de05b800d03f6474c2a586c90a921a8c5f486150de60b24224863b05ae0b642e5878500de06fc1bd8321126502de006854b0a9202dc006854b0a92143c16b82d9127e01ba287c1fb089300349d491d30a961b242a486a317d218543798547075606fca0581070f0a237c1b785570c9619342368c3b1e3507ee006854b0a8e15240fd8449122e02cc287857185ae0b64037450f8a1e2b645028b531489143e5048adb148e18c49e38ab0889315242a5800d03f60dd416d82d505ba02cc45c884d126e438440c88ab12663acc28743d181660dd20fdc00d0a9615241ba80b7927e02ce16d82dd00dd00362a386c9016e1bd40fd800d0c6e387498288011f7220241a683510a1a145c6e3912f0d46197c9fb91ab2002155474689d6801b07ec05b854b0d92387498288010a1a145c05986a30c2a30bc31b86150cba1c5c2eb800d09aa1fbc4eb40b3816e4c1428b850d0d92387431b9273100207ec2a585470166196432e86d70bae46ac617800d07a21fbc4e943d18b7a2cf44958b41227a457c25f8afa83f702dc37a86c907a207ec3518e1d1efe0d346e341fb87a202dc37a85470d9218dc70e9305100249cc7dc8809069a0d44286851724ca44bc32c865f27ee18648d590010aaa4fd49b58e8d00ca07ec4e889d9136a26fc43189cc87ab0e949ba43d1816e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc0f4879b074218ec16a930d27b2403443e81d50dae0a3a359cb330bc6206485a8a7c810f081c0438b41063f1acc3888818810f186412686f703d20e8416a930d26563edc9ec808724d60f1c14787f9063d1c462f18b328d6743fc85a8a708bc71aec75987110c62293a285c6bb0e2220ac4948b4084ab18ec8068254894310dc5ad44539422293c59e90eb274a401a103c20715c50e4e99d877f2175081e5a18453040e051c59986a311f6308c3308b21167e4f042bd839321be284455d8eeb0d3a2cf401985d128350e4e9e083830de229f41c98aba88d316f4409445395c6081c3568fb3028e23ec5a1820708a6437c2348629167d114e10386610c2a1bcc1b78453107e18ec67b82d504924c342ea865d05a61304a2b93d5092b11143bc44539846293c1a38a7c879320e495f439385ce1a84888880b0f210cae30b8f3527e6186a15fc0c112760f22103cae316822d0c15f820718460dec19587330cce4bfc8db8fd486570dec25042bf840e0dec0a3845312ca1e242e486c703fa0afc354832a857f0afc1c94453840e051c4b2837b0d4e142a103c14712ca081c35985e3152a1ccc34c8453155e2cb42da862909291ace54a86b3040e25943998697167a16d41f083750fa3156c7314733a7322b1c3148907271a2b142da89ee8d67081c0a385e3952a1aa44b2850b8f12172436381fd06571b941988abb05ce178c1954207840e259454a84a189420e4e9cc93812605081e10382bf2732142a103c393028e081a285cab70c222992103c7890b921b1c35382070dca0d0454a837302b6372a259c7a30dfa183c50944a18d362a1431488c2872725941c984a10966142c5178a57273218a434b93c714aa16d44f2450b83da1ccca17860d0c0e2c841738a9d07c22b12259c78922c600cc25981ed0e66181c89b44b3945e211452a44a189420b941738a6489431ccc981869b144912569e38a0688d32aec9e38a10857f1a6415f44538d321a5c5954371a8ae3fea179c0a31df6282c8cb84530c2e02042344233892a3ab20eec2530d65051e5fc81470d8a159c964871303ba0e942b3822d966607dc57141dd8e260e9c3c4884d24de077401389271f7d07762a684cd03b907de55d8a4f167e1fdc5894147828e268a0bcc6c305ce20320a3cb4303ee2fe40a381790d4619849d48615237e08b41198be30aae185445788dd0ad108ce0bc93a9028e46fc5bf91cd0c2a198435186f703ee2fe4259854f0a9a154c27085690c7230bc9d687fb04660dc432b94610ca60d3c17943718dee1b44533912f234a3242119c6390dee36cc32e8659090a22ec327834f24f905e60a381f7096608cc1b88ee9124e1564250847902b2154408e879b05be05e2250c1f7028e08cc1b88559124e3ba45f18bf901463bec30b88af003e082c3c488110fa215a21b8c371096637c21e8c6f717e50dc62a6854f17f2156c2b487a9180e3962119cbf9028e2184119912b1dd22f8c0fb86f7096615a42ac863910c60f4423c42f3a7422a22119cbf9028e218430c86f703ee12cc2a7854d0d4e15a431c83710ab608cc23c8bd3176e3c5c368946084673fc431c86191802301c8af8a6a828f07dc5fc84b30ad208cc37993a90c2a35fc28581470aae154472c8437096a054c99c84a11516332c1534147846619845fc85690c72142c1b786151afe4ea435186f303ee12cc0c1854f0aa6138427584ed275a1fe43fd8a11028e0bcc3688a67234a06e41d5892b0ae10bce31c946117ce181434286d5152e04d20a3c7fb1afe18e423a86590fce197468c86d10dba0bcc5c28b55234a051c52d8bde8a174ea433086f3107e142c2ab8e5904de4b32285c6151afe153c60f8ff10c72196449588ba846712cc5fc85690466142c1ba8dcc8a172fe42b482330c7207dc25986190a163ba43758d7f0aa2056423c8dcd07a309f472c8bd328ad0dc62a6854f17fa3962119c55909da156c3d4854f0a9a13ac72c86171f0a10dc059949f07a247742b89383046628d43c48c2306e128d69c28a34989f0dcc6e64c3b8c760b549904c238d761ae459c4c1386d644a21a4c82b0e5a304a0fbc9a3168612cc5fc81af03ee2f8c2b4863906921bdc45f8c230cc24ea430a855706ae3c4a611c5591ba630661c48aba86932fe42b4863903ee06b409b83492752172c2ab9423086e12d49bd434982c6306457141f796861a9c2a6854f17f2058c61193a91f66138427585690ff218e42e581f7069230bc614cc29166530be79f8133008e15c2614c6bb15f6284452790eb274a4cea1a4ca1115c62a7c1c1906f069107de8e68ff103ee0b6c4964c2397f215a4259850b1be2156c3d492e91cb1142e5fc85690a9a153c259850b183f24ac059450b9cb2142a60ccec11681304e3d18b3c980f039460088bb01663e0c99a4c019f0a483a5fecf8501652a266be8a89192d2fbe1b9837505d607ac09a43eb87564e4a0fbc615275219843799103107e437c5f7918f07d61b442eb878503ee37e21f5c65f27a251cc413828f07d64fd25fcc4b31be52fbe37592e522da197c99085f3225d2f9e370833d17f10776353854f0dd61e2436381dd22dd2dee2768e74896712cc58ac6dd25ba474c32f4aa58d222a92259c183162a067c0d181950336474c5f383a11fc64b748bc806500a63ba4251881b174210fc259861516f6) (ReplayFast.packedGroup 6 0x359467d8fc91c6a02bc9ca447d821a0dcc2b48c3908fa39cc0f484958b0e2b7a23ec37318721aec73981e9078f0f1c34d86110efd0f1e35d892683d318ec12482d510c50436043810d150604340f48b36870b0b34120837f8d820e12131c053161507de0bd8d3e83d30dfc8e681e9021a172c13181f6870b18b41c24263821a0dfc9d481e9239a1a8c05d86150de61e6c1d0825326fe1f7c1e388ad289e058c5818a1704c61dec0e543c781764dfc1d086a50c76155c2b483a10f3637cc8ef870302da4b5c0c983c7099a3cf48e984fc86ff0434541810d166e04342d086150b961254575847d0c72294c1bf92450f563b9439787b1282911f65818b1b095e15d45a687cb08f916860868a83021a2cdc0f4c10d03d10d1e9228a5283d34ea42a981e883f718ec86a82d513dd07a626f8b28821b043453d86bb068e04340f485a10c2a172c8e681fb0c721c445114347821a29ec2d083a10c2a07a41a3810d0de6172c35f8f3f0ed60b243ea83890f691afe2b48e8b0712297c35f8a6083d304340f493a90aa629ec3f5838d144507a62d081e90f3650b41d0863b12761f7c2b488af1eca27fa2d0c10d0c2a168440a8a7b0d761c5441888330e5e1cc4a0a863911c315a4a0945a18b42125240ac38d070628822d0c10d14f604347d9892a821b32840868ab4868f18ec30a836b123d0436650810d068e168435d86150b9647340fd8639145a1c461c690eb106220cc3978731282907ee2b48df3223e33040fd86bf102907ee0fd902510661cc451d871113f107ee51c89f703f62bca2d0c615068e07a49bf8ca1021a1bcc2e591cd0ed615a475685a11d321afc1f78afe8ed70e840f4937f0fbe094c3cd88ad289e058c54d876b0c522afa3b5c9db105627b43b581ca8b430d1c8e6810d0c7618549d68569102a33021a3c10d194224741a38a910b0f161c3188a4a8b0f0b9401a8a4a868f1aec30a85cb068e18e42d08ae71f1a20c4419872f0e62161ca0a45a185ca0e0c8db87b111c10d1e1a38ad10d7e2b521a3c6bb0b420d1c35f8a3c923b043424a46bf923a409224ac63b0c2a19842e5836f19ee0b5424a85d50d7e1972086ca07194225944fe93a90e66154c2b48df3240a35140868aac83f70b340fd4a07994227f40f4879b285a0e8431d893b0ad21f7c45789ffa752172c4f7855308a23ab46f991d302423a4c74c8ab31d4a35c455549fd93ca25964b293a91152154c2b48df3240a35140868b1e93df185426e93a893cb0dbc330496589be32847d98aac92771884250492b94d20e0c3f5d09114e9137e26f85390fd50246506809115f1172e31a85ca806b0e5401a93ec880f2ee42034301860206bc89348a98c7210dc3798661107e09fc72c412f8c2e12d47c286390dee09347aa88bf156204bc13e8e588c7f1a9c37b857f0c7e1b1c9a588a89253184c9804495907e18e43798ff128ae03049e582d5092a4f4a352d323223e1a92493ca51068e2ba2315c62b10421e0c131ca1716061f3c4938ebf04c609041648f3f14a5249e0f081e500662d223e7c7cf142d22a63638f1506a6226434948638c4a2924148484581424ffc051483d9ebe195a0fbca1714a62d34561935903ee2c0a41cc47906a2374a3e7c09116051e761c6838914590e160ff838505c60ccc3ce4633966e20e452544079f6a101a315cec921a627f22d5c3850c5a42ea240c62b07de1f3c7d084810c6616aa3c9c82d10561e4c39687a3107a1a6c8698afd15364d3c019483da1fe29ba41cc39b15691a9605080a32416007403186a4902b2bc404889fe9017409455143c98d460f222d0caf1204a20ac3d28a3b0b4229ba2f1c6a90bc51fe68f591a50fcf1a0c27e47919dee4f4a3bfd1211465178e48c86e282a305448d24587871a161a1c9c2c914d5051e3fb8a44810f021c8dd8146845b3ecc1f288d083ef18b41c94147810e50645718087045a051c3bf87130d460e9c464833103ee178c55b477f8c6e172a285d0e9128a186a116c0872376021c28593050e26159c1d3822c8bc72b8459c883d1499142e0438147260a1c4c0d183a511f60044354855b189d11a608b8108810f021c4d143498d0a1b8a043c0871685081e0f483a1285a1f7c4574087840e021c8df850b010e259410386f70efe11a40f482530f360e84a1692cd08761f7c5a08b33162640941a485d1115111a650884690bc61bbc52c45e38c1e1c042f188188eff2594696866b06f61c541a48b408a17021c10391bf040e021c174855b08a630a499293230742284457d8091183232c2234cb3b141e517452644539a5a36341b381951b99021e10386f7028e021c285845303d2094ca1692cd16662c4c35193a911f611345a58469167d114e1038087239a051c22947338c2a1a8c33091b911b91c461c68edc88a72ccc53e8a4f14221aec229881506621744373450b810e185410386f70a1630a40f4863b26c218541d081e926fe1f7c3cd82530dee29f45088afb012233042b48f3f026622b4164820915762cfc31482b48a17081c8e68086863f0ccc40a4087840e021c1bc831f0a161ace0f4879b074250b48f087df10f9142e0438a110d662cec5438a590d761c4440a431f810e081c1bc855b063e4d4c7398f951b990c7e0438a11063e2cec52c86310a151c461998ac8810f021c10387110d662d02388c619049a)) (q (ReplayFast.packedGroup 6 0x340f486c90d461b7c37987850bf2192c6eb828f03b237b454741e98d461bcc36484cb12a506fe0008099032e04847858dd106e606fc0b5c16b082e48da086c0010d92026408686f3060220fc35181072681043604c819702423c2c000810d046e455c0f4800d037e0ef6265871083d308dc8ab824d02d601f436481a9035e3c2c17091e103d2137c33e868f00aa057c3f286df16b2470c1de85590c9211aa086c099032e0484000934106e604142698df1187a30fc2ac8a4704d102660908a1d0002158c09088630602188c41d86c90d4644041e4800d0dbe08f46728587113e155c36486a30c46440400686df047a161c6728237107e0c0437985630aca402c2e581fb021a0eac8fb87e50372007c042843b01320f9c6888605051e1934282489f89963ecc91b8b8d0fc9218e00081211076216e0df8ffb1be2132c35385472386156a422c2690b921b2426592370a8e4f6a41dcff302ae33941344793a4824f4a090c1210f260002405c6c90d4644043f5c00d0dc51e4e36486a31fd21b8c006894a8eff0e8423ec2530a0104863bf8001024204c479887ea869319f41a442e19e8a0d72090c0010efe04847f482e11fd904863bf80010ac61b247f481210ab2202c07491d324463e540d186e70dc61e4c32a85c90cfa3ae4200901306be00841b98bbd08f92056126907a8eff000436488151016211400683730efe1b8c0c8819b107521160008fe928dd20ee33e835e82433fa43de81212256048c01286e70f2601ac2e48400902b00047f485591016068c626480b80021fae7f481be86470c8c5d78d63064e387a3efc5591b9914f60a1853c8ea71d4c72147cd9b1631cc67147cb991638f470a829f19e91e4e36492c30a611dfe0068fec8ef74fd4260842711a11d4e7208cf51c7e1d4c6c7476b8be23f7a086c5230a3a0432358c8451f661ac2359c0e50d6513de29887b709ed0c8e5d7832506463572388c6a723851afe37980e5266a20fca2b46b3892a4cda106c5b104191ac6091812100c64a4228ac515176d1a9612693b08ce3039c477462d92821562257c299095d12c672784b11c6518ae30b8a7f08d9187613b82890c0918461998aac8b9b342c6b68e2d1c8e2dc472e4347995203a41a384648b7319d433d852e88fb32b423e8d9488d711ac43e8bce8b4338e467f8e551ad22dc471241e98d22134c0f4458782620d0229ec3250d61146628c8ff68a1333746db8d551b8a2dc46de4505a6e6235423642fd8b9a0bf227dd09527c9137e81f88c7102d0ef60b583bc896333e46b18b711c3d12be14e8ce6845f08bc7994201826e100421085af0bda0804558424b8496224a20bc54709961b2429583bd82da227a0f4c07d077904362128ba8813748dc2d784168003026c982809b096212bc38983a527521a8c33085cb06de20fc04d83a506de1c6c0d781b5036e0e9c37a81831ab6043437086e31b92175c338814304223fec0f48000821b026c1d2836f035e18dc37a91e9021a519c0f444b1813612c48dd837289633744257c09b260a026c0d187128943383c677449581ca12c48cb447d82f634d21d9c4fb08a213f21b8c9eb02aa3cc432e42c5858a365a1a3c3b30d3d08de032891483e746d411b861d03e50b166078d3683d31bd438e81af182a3fea086d1e90682519c031837080032fec00040af91423f4204dc09b1506026c59b809b03d202bc85a88250e620d1a057c10d010e026c0f490b510461cbc162855b0aea12b4057847d06f218ac146447d8dee02ec995930d05aa29fc2de85c916362c0c3e68b4c858b026c0f490b5104a1cc416283470d6602ba162c09b03d242d44128731058a0d1e9ac8edb15850b16057810d06f20934043809b03d242d4411872f0aea12b44108fa10dee02ec3cd83a123424c3441d863b05aa10ec3ef802925d6467c2de9493169907a6086809b169d02be0868373010e026c80284df169e42d434d881f10461cbc2b985750a7a07a423a80af0ab639cc6198dcd0342065c0ce8cfb1b2a359406982c50a12141487240af821a026c5a790b510323b94057834715d502be086808701360dcc26f8b4f216a07a430b8b2907c202bc575893d169202b450b41e9a16a206477280bb0ad20a342ad855907c224f45a48aeb015a491450b81e914a504be31d939c8137043404d847d025e2a0453790ff10323acc3ea8a6288fb026c53d412f821a021c04d847d092a421c53a8617095e04bc25089e718be288a257ca7310b6409224ac10d01362a0223eca7b150229a435d838311863de42ec91248137043404d837908fa156c1468dcd08ea447c6568dcd186a30dc6508e7303423e540ce8cfb1b2a35946088aed1a6a04fc0a18145023639449518e6c88fb043404d8379194211f424a90b510323acc55a8f790d661e7224ac10d19422b0223ecca1158242d440c8eb31dca16e4549409b99422ad4086809b08fa328435d849526562b0434d9121145912560868ac10f26202a23ec09b021a328455a812f19422b0485a93bd1545026e08683730136156c6e68e730342068c7318fb7078f0e341c18a32851b15a4739409b821a11f4146862506e6328404d855907c202bc24a428d8c4a0dcc35d8ca1013615641f083c7015f092416a8c630519026e21b863908ea30dc739933f186a37340cb819d0342026c5e191791b2a) (ReplayFast.packedGroup 6 0x19e601f8f428cc700fc7834613807e371a302c03f1e2d17f601f87d68bf700fc30245f3807e1a4a2f7c6c90bc517ae4bf890912e5174e17487d326261fb224bc03f0c7217c430184968b8717c42fc86568b2f18ec9f44497892e12922c4c5970269160e01f86f517551606309865a8aff186412482d5179a097a2bec11902c1055e01f815720aa291a2a8c03f0dee200c81a45439702167228bceb7007e037c64744e3870625ba25bc03f0da60c42118c231041d0a06140933488e300fc36c80c8806b18c401a425584a6095221fd33f08e104562a481148863186427143df84da2a5a149c61711b9013e206804e846b17bc33141d98d8a2e2a0bac4b7119d05263538ab8822b16e449a40bb81da10b40ba4073833219a201fc03f04c62f7201fcbdd00e64b7401f4073a91a2f747e9803f80e62f748e9803f00e62f7421880bb0bfa1a3c2be85eb0b0645e4662829103ea0c5c1494073807e30d401f866117ba01cc1e985f30bf617f434385eb0ab611b490b81d8807f2f7408a92dd007d04563408679022a1b8408a803f046a2f748e9917907bd045601f8bdd0be617ac355865c807f2f743408679007e03ac5a88bdd007e1314a46403f8d0219e43718bdd1f961d0434086790dc605245ee80bb0afe160c45e85d3007e528c17a830d061647b408a44318dba10c21efc5fd0bd60a3c03983d30afa162211ac07307a61a0434686870afa19e411a830b11890ef62b583a50ad10c660da905085270a4c03983d30bf617ac236857d16c62f944c3896903ca256210fc0e50cb905260398413082a317208ac07307a631bc8d38c6518362e440a480d9043e0452141c001039102ee14180bb25ba0f7a141c0bb07be474c61640bb978a0f7c05d8159050610b4006831881772f145e98bd7077a1fec1ef800d05061a042f9902b0a5a2f2421f8721017615b4000836910e20f1a21fc3bd0ff614b41ef800d0d0217cc39087a90ad10ef62bf858107be0034a1182830b06484c5138015003a20fc1de4283850610c62f985eb0cad0a0e63e83df08620a0c0ac831907be1b742f5880b1fd2170a18cc55109da2f4a141c3df0dba17cc34785eb0506000409a83190cb90a0e1ef86810be60a0c5e287fb001a14b45cc428387be1b74347857d0b060a0c1ef8ccb0dba1a342f5843f0a2e202c7f487e50a8615645d6443fa3e20f7c21886810bfa19e421f854f0a863ecc2b5856d161a2fa491480db00f6205c40483728a870f7c21886810be617ac33c920f180a197221fc5f30bd619745e985f3087e150c2b5443f8d7e157a1efc3df17ba27ac5ee86810cf210fc3728fc901d230b221fc6810cf21b8c5ee8fc900ce014c45e43df8be617f43478bdd0df61f9c41d83df0392060c0008191032a064c09a894f058e0c6421f483b97ba17cc2f58fc900ce014c07580e9117a196a3f3d48d0df61f9c5ee8ad700e60f4c2fd85eb1f9242b42ab89f08fcf2f74347857d0b06038c7e483df03920a0c00046fb97ba3e545ee87e70d021a3434786870cf207240ce86fa8fcf2f743408679273e1b8a141c901026a3c9414181f4843f087c10c8be08fbf3b3437147cd80020712258c01700aa0472191c6150e1104362588323021a0f1c518471182e645546f245898b1251f450946fb8392098c0d0888c8db706a40b946b58c7640f2358d16317a2082a34accb51c0e098471e46098eca016a24bc4970c72123c962865c8a4f149c28f88028a6744645c1452d835e426a282c6f50c6e137630b84dd0c0907de65d81f71b3d13c635a8dd6820b1a2c08293b689bf18dc36b4123824613d481a44af8e0a14ca242c6390c0a121432e44a1803e005400e824f115911ae30c8637266e039c7fa43d19f660f4222ec41505a1105e22e902687fb33e46b181851b250f46356904d20b90ef62ad86fb0ab10dde8748437128a02da180c5590242156a162c6370c7215ba0f4c6750fcd07662ac8ad7232d048687484f3267d00060908a1d000105ae364852d0b7214bc024893507f9043625784a0800300046f9409982623392000c12100020434785819703b205ac0f486a3060200340f493a900021b240f486a30dbe0b1432a810d013200040ec8121046e4acc0d68197172a07a435186f70d921b7c6728055117e3c2c0b5830106aa3c1c0d4850303060dda162c001021a048478581d902d6065c04c81e90d460c0438286c90dbe339402a816d117e3164449835506ae06b40d782c486ef37046938ce31ab6416c6428de2858b11f41624301929237320f4c10d0132065c1bc8dd083b302641b7810d032e3742086c10d000204840ec86f703d228747fd42c58b96402c42b91d103bd07a67f98157137609a20ecc10d013207641b782c483b3000404c81211fe6055c13489bb0de60ddc61f41bf89e20f42086c121273e0004090810d001a151c36d894b0fbd04360008563037e1bdc08686a30d921b7c0908ce5047a161c04c823701463f6c90581b9069a076428e902d08c6289c28181830f9a37a20ecc6c90fca1824349410d8002043442d41bf80021b240868099037e1bcc351836f12963f6c36f8ef109961a5446841bf821a026400083771b9a1f7c1de855a821b0264000812120763fcc0ab86b1003a4a2413489bb0dee0ddc6e84099821a02640cb81af02423c2c00081bf0602159441f86232202))) (q (q (ReplayFast.packedGroup 6 0x48bc0258c430406390c2d192f881f7392c0d181a104d603ec0ed850081f709ac14b8047023e140c51d8d5f1c96065c6c780f5034638f40d08cf5147e060c60e8223045e39140ae8acf252a3f8c26b86a7194e20a43a787590ec6214c71886d51e660d0482f82f510f62e0c2f980fb1a5d08be08f8a3b1abe141c7208a3f1c96068c0d0826b0a423ccc9248658844709ac14b811f1476357c72581971b1e068467a81a3007a28fc0c1840907e639142838e410842109420f8e431c9a38fc6218031245e1d3c97792f71c62088c1178dfd04a20b0a1f9ce4b0346068451f81971b1e33d471e842d0852108c7218e3f1c820f0494983f284d728fc1058e4b032e068ca278e4b034638f451f82111f5e261a08fce4b032e363c0d08cf500ee28ec6af80f5034638f40c1811f1c8a016c3b2875104d6390c621924f24a248bc0558e411c2a0a5c23a88c11c96065c6c781831476357c07a811f1c8a016c3b28751034233d41358e431886068c71e807724a2385491782971c9a442c8b18dfc84d7392c0c181971b1e047c1358e44823f28ec6af8e4b032e068c71e81a119ea28fc0c1815d095e047c0758482823f060c7258197034212bc0ae8d8f034628ec6af8a3f1c86047c02488b90a264a547748f1d194e116c71f844715f22ed401c8fb317ee38da22dc513146e23a43a785ff1a5d047e72581a11c86310c51d8d5f032e363c07a81a31c7a33d40c18c1d1c821d4c26c840d08b632143b28d2f10a6047c71844af885a10a4211875288b71d443e09275249e078c6538e4308b638fa241c8f900de385415e829f113509ae51d8d5f01ea016c3b0875701d6058c29b81cf1f92488c4f58e31090634bc8b380f704d6392471b84d7280a0bd46fe84572276228431c84af0cb1136626c81a11c9528fe6628dc288b72bbc31c845a944f123c0624483983a289c2414a3d85ea000251dc1c9033a392a4e5c14f13951e763ce9358947303fc0c8909680db01b410a83ff077e2de251bd233202a33d4621847522690aee0839340856f06f40dd9095056e0aec22f445b983a039c22d8870944f392420bd213144e105c250c61909410bde078917105ee500240ec615103928d64e88a75073a2ab2493c617086e18e472c87ed124e4792359c64b124d19060068fa8825303d419481288b5f191c32085ae892b205c0b842818d66125414047d98d0e1f62402c1b7247514ce29988048bb3132c3568868876f0ec41b0439d8d361bfc1ce910c856b0ccc34d82b5076e176484187b294670e2c77e439f90c234b46c681951be5000e1c78003073d28c62b68dee945f06546c649138d921a9c26585f284cb209439888210f06099448983b68f63132c364854707c617cc29883070f7919b61dd87b30f621e94759866c944b0af44c347d1930e2cba148c263144104be18185f2821b28840d08197034600049118cc504c61f4430c8a25021a0cfc48c924701d61dac148410d830628846628001144a068c0cb81a1033a1f4430c8add0e721c4c85b812f021928968e98fcb1e6205544bf47d1998a1f448e98fcb1e620554511c3151e4a17449a647d1a16e19843898a230fa2261e8c589869447331431d8501207a17244268a3f091202ba510c6611423156c6e64a0d871225da4c3c3c7130d220e1278882800b034c23b8004941706ec0de83a7018d281e5468aea93ff1dac16044a78c72129a4fec98306fa25f24fbc2231c0927be31c8ba6828f2c9458f8aad1612051c56c49db854e19724ddc6190c09261e518837d146d25fe1a48f2492e73a0c73d84db1a7525be1c18cc892d31f5455649659876200c80c8fb692b3032437149538d92224c3f8494f8c6e11ac9d6494b81064b6a2bfc3730afe0dd2293d001057622f201fc03f0a4d128601f84a08c9f00fc3274671807e19c2082c03f0209137601f84dc8a0b00fc28244df807e137a1bbc03f06ed048e01f812288d700fc2354485807e12120f9c03f03e5146601f8518892b00fc24a46b3807e1aca30ec03f0c3906fe01f81be8a2b00fc28a4151807e05423fcc03f0ff1119e01f846685e700fc1794945807e2b6a49ac03f149124ae01f8a46861300fc1844435807e10d2436c03f10d902de01f80b6924f00fc5e14921807e282a413c03f104d17b601f85ec923f00fc5b7450f807e143a2c6c03f0b190a9e01f82a68daf00fc36b491d807e31c248ac03f18b123ce01f933691df00fc620427f807e09fa46ec03f17fd235601f91a4919f00fc5e048c7807e2f2a142c03f05091e1601f878487e300fc1f848c5807e2eea461c03f176d22fe01f8b9680bf00fc02f48bd807e2482157c03f055d22be01f93b6915b00fc4794061807e0182064c03f019104ee01f813a908f00fc423488d807e50b2062c03f018921a601f8868869700fc1a5431b807e0c6a31ec03f0c79214601f885090e300fca2b4863807e513218ec03f0639216e01f933c907f00fc456483b807e4d1a40ec03f26fd205e01f92d8900700fc9864311807e0c423fdc03f25991e1e01f87868fe300fc40147ed807e4952243c03f090d0aa601f82a8820f00fc08347e7807e497a3f2c03f23211f5e01f8ddc8ca700fc3294741807e43ba390c03f23451bee01f917e8d7f00fc8cb445f807e117a349c03f0fe11a3e01f8c268d1b00fc7a84687807e3cba340c03f1039) (ReplayFast.packedGroup 6 0x225202cc0151125015e00a83ce80ab00544434053802a21fa024c01510f9011e00a887a805300540144045802a01ba00dc01509e6045c5ae40178036005402284bd097e005c1b382e90c6e331445281c913d63f241ea83a50bbe04d47b58faf0d063e5497c8511289e0f740fa4045802e0d9c31b86170cba195c11d801b01d2202416f401ba37e0ba46f8801b00871bd436687410ab1006e00b8df30c2e18dc37a8713074a0d3c85585fa802f005417486a90c2e18dc37a801710021b34434889509a6125200bc2e920721aa430b8713074a4c1400890ab0426005a00cc92706ed005e37a86c5260a1e242b58d7f203e02da00ac26300321be4427805500a601240238017002a010c02b80590036027c0b8892d000201147c281330ab60a440d788610ac610f4445884d153e0be42778dde808b014c02a80570036213c02c892d002a005c0b88001038e006437c8049008e011412d88610ad221342cf855911ae116c6db83291aa9096e029805500ae006c02c892d002a005c0b88043008a096a148c043008a15dc6e6425b8aee373a04fc1c7127d006e04f81c700aa014c021804500ae016400d87ef10dd006e148837b04b6006404f81c70086011435c8629120e3d04415872d216a1f8c19083fb00360ec42d284d918161744509432190ce21742da88588523096c00c809f038e01540298043008a015c02c81cd10de3e34415872d216a1e8c42e88670b6a1f8c42c425b813e0124021804504b60734426886a84b7027c0e38019009221344a8886b0c1620ac39683b109b21f8c448409f909e0114021800124fa060c00c86f900a6011c00a805704b6027c148855b08f20c34190837526a20b7c2844321838e13646c683aa84b73e1412d84d7109e12c40228001038e006437c805500a6005402b80590ab211e4a4e84d91b1a47da12dc045008606ec7c281c70932245a0e3c05500a6010c022825b0306071c3f7840904b71c4c362930528c6098c12d92c90ace159402480471b72378c24b848284b7098c1bd801900aa011c022885f1ba236e46ad8c21064e1f0c711803310cd046e04389d68033006449b401b808e010c02284f68033005c08d8015003205bc0298055038a010c02287ef10ca00669d4805300aa015c08d8059125a098c93e80190aa6213c0298015000219841b68efb09623fea00cc84f00a6015c08d8263052200041b68015013e1854379801906f6006c2fc860304b60a9c93981f51b62222a00dc05300aa015c08d8059125a010c02282630376155c2cf86150de6005400d8321088215a428ac6370bf50c86021805300aa015c08d8059125a011413181bb0092213430a86f328321214164893f0cda0c84573411b909e046c8df8000823746fc6ce852100aa005c427811b00a6071400a8c130a29148602a8017109e046c02981c5002a19848e683510a2b3bec7fd451386d60d8a280cea51ae23a6227fc2030ad913de6a58cd1030a35d2277c6291161136612482d50c764032257c2a7076112662cf8568892f24cc1f7890a8907234c45381ff124911c62b49392887b014c02b81dd087a0b7a22dc93f08b620ac7c68f6f1221116e396845b0fc6220222dc72d0d3240c4445443d808e010c31d82c68853428c2b944238de64ea420fc63b072510260c18d9c87f70124021804519110fe636290dc87e71b14882422f85ce22d41178fa2849f1aa445185f2849718942fd824f04950e4e30c8c3b19ee200c16a8f9d05a610bc38c43238b66125a14fc669118614ba133c38f1531080e1338553053e1ab416282030ade176419192cb072624bc4c684410e4e0ea21c9c61505fe202a101c2c50d5a1bcc10180490a46198c1fc83fb0a261854265859b0d26202a101c6f312261584342861509961bcc2a382030a6211c440540518fda0142133c39304ce188c3568547214a0a7c379836f060e18f2133c6ad0a8e42941c982670ade0a7c37986c912261a1c183859f06de1ec424c83fb0926220c2fd43938a8e1ab448d8eb10996418485287b70cd21572133c6ad0d9a099c7d9904d0a8e0e4a1e8c2cd00950e4e85288f70579099e35686cd04cd0a7e356829f0d9a17641c9870b069a099e13387068727132c14f86cd0fe2158435686f304d23fa43ec8471113e339214fc6f30ade0a7c1a0868505e20bbc33083530e0a132c2a3859f04d23fa443f84710bf6126429843418de6244a14fc6f312261c3435686f30d0a0a7c758891b07c619a428a82bd899613da14fc29f00420bc438684cb0d5a0af4565851307a10a7e17782f10ade0a7c41a859f00510a7e17782f10d0a15bc265904d053e00a421e83fb07c619a42778530857b1ab437987b0853f1ab402b805300aa154427f426b8de6185441f4251a29614ba117c5bd0725088e2b78437111a1cca101c2690ad9074620c814b0e6d04a60068ee88097370c02581c8823f16b424c91848097012c6e140fb860e17ca025c1831476357c72581970342068c6c78cf51c7a03d407d8e15057a0a7c194804b0e9e1d8c3bb8853181207447188d2f1bfa0c3c058c00112cd012e0c18a3b1abe392c0d081971b1e068c71e811f01f638540258e4502ba33d414f82bd00ee28fc9178829016203346218ca71172390c720842d07de4a543c488b080970ca467a829f0a06051428381291c821d9c3b2873f0ea2)) (q (ReplayFast.packedGroup 6 0x17ea18ec6a701923fa2128c4cb09ea19a43438250849f253421185d5049e0dba178c6a70d923fa4134900902ae250a177cdd3035e37ba0f7c1ef00890a4e3f883ac84ff156c27c426b85d218f212cc56d1be50906113910682731bcc21b86391cb204e413f836e821304240144207896a18e430b883d1cb1054616a8249276504e649d8292818f000c33093a902a21adc1b48001040e259c120836b018e18e4318838d12d625dc4c99272818f154c0a8824106d2081c1b580010e1e1adc34289670c621bcc2e589130ad2031c1bd8f41105a3c444b58977063e1e5c4af40c78de61a1448986830c2a1ab41b285f904b209ac96886d10ba20bbc1168025018e04e40a78df2818f070c0de80dd018d0bbe3de8371037909ae033806b0a9a3c2491184270ff24e4a0a8c369040e090438786150d5a1bcc13582f10be60bbc1a6835308824ea42a9831d0baa154c18e85d70de61ab43ec85f302a248dc27e85690a9e23544c841518aa61ab437984eb24ba20dc1a486df046e28746728c8102a211c2178c3690002081c4b393a909c2172c47585bd12d625dc2d489a6859b133c17885f284d70da48e4420786d2094c40e83a1040e12c4a27879b04d64c94342863b0d5a1bcc2e593a906520c743ec85d50f1649747be88d10a9e10f2120c36900020dac120896704a618ec1d0879b264a081ca27826b0d0a38744b1896d12fa0ca418e91c1135909061b4800106d60e141d2896312da25f4166824106fe172c4d8438586d200041b585cb0e2626c44be8963070a25b21c6c38d12d6445c417878312ba401c4bc831f8d7a0c7a070c2231be502364a691cd10121b1435186f30c6e172c9d4825b260a1c4c2ab83a50a5a0d3c1a680e10e66141435f808d0be60ef47798f5303be01621fcc437108d00e601c856e87ab17442c043cb8976120a05cc263097602e429f8f2b13fd0e5e26c806b0929038630a894501c2197218ec6a718aa1b7c0af903f046e4fd432f420984120f2a151c1152711099613b845e8487201c4c040e181c223ba0a3c6150d5d015e2ab93a880a7000c593805316520e5c02b405380064c143898559218237c2001c99b04862744000805306da28140a38b2900062b642e58b250c524f1c55642439336000c56c818302ca43d20a3c14713a213540018ad9133605cc9be405388f61be41218a050a422064132805316510996001852f15b1090e0018ad900ae20647728fe71559015e02b882b00062b643d18b2304b62ca41c18ec680af000c56c86f90f4a1cb43d18b2304b62ca41c1852104862812029c661164e000c56c825b16461e8c4108bf500a6281498d90d880a71984593825b16461a5c0018ad91f322ab2001c0031335003e3b584c528e5000e001866105460ba40018053148a2c9c02b8a05059a0904307800f16520e34a2e826521ed003e5938a050c1e014c522824105460ba400186f70d8a0c740f0800f21850e2e31b850e80af0a8c0018d8d0efa07ac1c58b290d8a1fc402b83b58c6e26ea1c5c2a30cd62c8c59387a310323acc029855085470a8c59380030cc10a8e55682a3165200044e88053148a0e2c53a833304b6388c59142a3876a014c5228a750c22173a001c99b00060a8c2b88b28876b1af4556400385462ca40298a450002274451a8b2706d6000c50242a38aee014c522800d08a647341fc8fb9140a0f541988b09059a09044e882a307160ed2229c5771642014c5228b2704b60f545918fb913a21a5c58494211466114a2bbcaad163e1bdc3899305074a0d3c1de89d10ff6049c2ab8df1223a35ba029c05310122ca2029c99b00a627440008d310ae30d9c1b48a05164e1f8c1cbcf3b12d1014e5568053194229d2029c05303060da41b38b27140a0e5c3078b230d2e4c22029c1830e1e15c417487d302c6198459383970ba646c42bb8053163d15de07c880f06621d222b8c183146a11ee3308b2680a718ec98f82e90d52094c37b861913760b5412f931515ba014c02b92690be61b3c1604147a832200423d85cb260a1c4c1de814688a7281457b8aad08a615c48e68b268ae3005c53a8577040a1eca229cb29239a2c9c22985708aef266c53a800106664da44e845719336000451a43978df20e5c51a86a9155a1bdc3358253140a24c431386290c5e2c9458488fd204617143f2929e8aa32ab41cd8a4488a7148440c8eb30aa215642b8845315b115c6290852f103115463ca89d08a5f1b2c5564521964e1e8c59190b50b6a29d2172c5f90be20384347403585ca00d2288c6c906470c8c134450f9a5a363435486f50c32205c467404980921bea191c4cb0d4e3fa40ab83e281770fcc62a88f501761c5a01cc7fb096a249c1918038849f198430a833f0d5e411421e8430802b0054127424b802a092a135c01504d5142600a888289ef00544a940bb802a02ea277c0150bdd136600a85e2898b005426244bd802a2eca17ec01505f912c600a8aa4893300544824497802a1f2224ac01511bd120e00a891888b700544554441802a143a21ec0150ae102ce00a80b28863005458b4409802a4cb21fdc01518a10f7600a8c04879f00545b04329802a166a190c01508610be600a8854817b005405e4291802a1aaa131c0151175096e00a88b28427005445141c7802a491a099c015113902de00a8898813f005444b406f802a) (ReplayFast.packedGroup 6 0x13040868f728127043c73880131ace141c20780c30f7234da042c4ad021e39c40618d3709ae4e3c26d8e7508ae0e344ad40758126004c0878e711ace01d4734850708ea030c69b80851ba203ac0a0803d0152017c733851b03c502a60169106810b043c738840f1cd201d62448e76809f013c73b405f884e0622027c11b021e39c4027853b0099013e02f8e69010a39ac6e881a11f2a037400980c3187e365c054847510f232bc09181690236043c73880c31a6e004c6b3818901e20504016803d02f601d49158185077e013a054c0dd021e39c40098d67018634dc9d78f9b004201c46578c0f0152048c0c28189842a0abc0ad8044830b03c40a0802d007a4bdc14a412381ba3dc2042c10f1ce2004c6b380c3187e123c6e881a11f36289c6578427085e4e3c120405f9ba2017c24d8c3f01ba1f140d088ed275e48ec657911b1b2e02140918421144d048e0098d67018634dc0788141007a30fc7358e7502d216bc2fd8461250e1edc26b85930b32048c9154169821e004c6b380c31a6e0504733938f088e0dfa08dc10f1ce2004c6b389a3023639dc2838e6902d2017e6e880c31a6e1f14476805e82d3004c73b8dd119fa359c0a6831f023505360c5812da182399208dc10f1ce2004c6b380c31a6e03c40a0804d023604b410a80930a821f743ab811305ea4a746e8412d809a043c73880131ace030c69b8141005a210208dc04d021e39c40098d67018634dc0a0802d007a1514729810f1ce2004c6b380c31a6e05041578e67271e15043ed87dd0ebe1d5c46c8335233501360878e710026359c0618d3701e205040268419082a107420783851cd6399c73c8e691ba21314729811b025a1d9c3d0814d1c320cea0a6d25308ae39d208dc0131ace30fc19381db1c41043e73b810f1f2a3742087cdd11b2e043c04981011cd6030c69b815d029a046c8bc8c0e8237365c0098d67018634dc078814102222fc43aa874b0ed2255c0d081a319fa399403b811b072205a20a6c0131ace030c69b80f1028200f40c18185030e33f473292290e3e239c4218caf181e126c0258e5301ae39a411294908237034c917410f852e374408780930026359c0618d3701e2050408d8cfd0392060c0cb8d97245e1d3c3ac8111147a044a08dc1a124f1043e6e881011cd60334069936d034233f2002c40d0009024e26b809282034b746e840419b2e030c69b8c3f008239d2077c6551cf1030e6e8818901de37440098d670202365c08780cd01d20374071804b19fa32bc0c2802b029a39c40a28419061211d423b8e69202a399c06187610eca1d0c3a8874d012e0b2c91740c381de04046cb810f019a3744074804b01ba33f40718caf005605347388419061211d403384771cd20ffc01380131ace061403280f500b6030c917924d052e082c71040c39ba2043c0718caf01de04046cb80cd01d2012c06e8cfd005605347388419061211d423b8e69202a399c223806707fe0efc0098d67030a1d3c3dd80c30a72046a184c0131ace061407a91350e9e1d8c97b9243044e086473482cf9cf23cac710414d9ba2043c03380ef16f62b3a091c9f71cf1043e90d8dd0820337440808dd101f2500c73b90c10e2103be6e881c91ba203bc080c1971ced03be73b8d9701de39a473a85230a3a004c6b380f5021e399c0a68e71082a140c6e88155187e048c08086a90612016c3318e050eca0c0c72982cf22e103be0098d97029a0fb42dd835d09ae03ba1aec10f1cce004c6b380f5029a39c420a81450a0604045d2414d96f605320c4c9eb1cd505362a48c3f10a237440aa8922821f39d42798dd1187e464c012801d01fa48143648014820337440098d670306061494b80dd19f903be73a809592921562049c8db1ce9004e0098e7680bf303c6cb4041882e303a009cdd1033a040c6e8819d0026010465780d7121e39aa009c013195e01061e28dd08027017c7298e71029606241ec8d971ba2053c0ce80131cd214941e09235029a00940778d3722b239ac020837f088e399c08082af245501060158e531ce2052c26b938f020248cc157928719fa1cd422192e6802706246cb80750056017c7298e7102960f646e8819d0082103c1ae83f70e761cdc3a2875b0f1e024c04a825d08860fd426b86691a6e4e3c009810f1c0a0bd489d83e923ce39e42c28e210b4a17021fac05f1ca639c40a5840f005601041ae873b0eb606246cb8dd1033a456c3348d3686bb06246cb807507b2017c7298dd1029e067411282290cd20abc71b8e79015204cc73541899472374202fcdd1033a30fc064867d00be06241ec80ff0db645541ae43d99ba206743348d371b2e303c1e2c0e30fc1017e0ce805e83130f1467e8dd1033a255c02f8e65031228e46cb405f80be019477c43c59ba203743f040a99cce4e3c05442af9ca608841578e04878310641c291591cd50e36778855e8483399c1ec803d1cf2399c28381450822146c1208e37082200ac1fa81e30b4616942df84751c42441c91880cf19f90906208802b01aa0902157ce53187e086c11282291c4238dc73c82af004a0e32080c041020248cc734438d8ffe45ac15782ed022e3c9213dc27b0b2a51421c2c40f082a39a41e28e6686ff1d1c8ad43538782102c1eb432983ae09cca28431f8a06046a073c0e70089076e1e2848b08b249242d881db1e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x17481c86371e4a08e4067809505be120c30c8f08812b017431b82e9012a08e40798de5019e24a478083a505ba4c4c0fa40f386b61c4a04ac2e91e02033c04a836280bb0ba478080cf00ba03cc1b1405d85d23c04067805d1bca03ce2fc809592520f7a02ec2e906b6075c02e8df305c21b241d882d902d101760eb850305d23c9402e80f3019e1aa437b815f03e6184c28c86830996045421e83dd0762060c04a85e883e71b542f941d786b60ba4080cdf305c215b2076cb5f19d60a6467940cf81da0cfc40781550232198406784b50435033e076833f101e0ba418b81010ffa1864076833f05d20c5c37b86490caa033c352410182aa01a437b87fd0c9219542e881f503ae228426e8dcc81db03b419e81010d52175c7d482e9047207cc255880f052a27ac6e741f381da0cf44078661044103b622d866105d207cc07681dd1bca0d8c4a38a1083e7116c33082e903e63c04110c55b13d637320f9c29b08b6198408082e90d520c3c152804504c6109ca39849503e6088214dc45b0cc20a6c152c0eb14210a6e08082630dcd0a562b483bd0e2508e611c88e485231c843f7428781c623ca13dc9fd0712138a136c30d1ff5095625a8c16849713a40ab402d82b600b20dfc6f5260a172c0df4241800225aa11bc533147a2df211ac6a90dca1b1c1074229a7e22bd2016c0010059088e6878e930a022c1a110c1e90437157c6e642198d4e17cc27286e4842b185c236420d8dea145201dc03d007507ce6f288e306c5078e4c3941283b7244c18383e283ab1bac49341c586ea005c1bc41b18aa626a44ae81b1135625dc3f188191dca3f9c4c0801706f2004a0dfc0190ad506ce1ba8012836325dc35e81b3036226044ae8ddf0dee18c4314862f12ce269c4c7861727f506ce2a989a88363154c4d4890912ed006630b801882731b24330800d2012172c9d486a30aae22a409c932704460dba0c5c1c91be106264c38e88830f064c0e441859c4e38ec14d8d0082f319f45a241698d520e5a0a6c6f102f1050637a894e82671bd4235413190723732077c4bf01dd037e24f80de809b19ec02640bb8d8a02ea028c81700a104b6344824a82470e2415a411f869606fa08dc61704a9044637b82cc821f1b242a5806b02624e22078c047092d03be0718ba081bf037c46e40db8c3a0a1a069c5f70469033e4568920818b0c542e88b46818715342a78044815304cc17c86e681270d2433e868505221b82042d07b05e501ee33e85e680e7158437a831d1089010631b86f50d5a3dfc30a885b040500be020802f0e4201b60e48bd4805f00bc0d989cb1bdd00be01781a11be100be0178e87005e06f4020920b00da09f406d807280eb1b242f940739f922d4a00ac213002a1d04436805880db01040368c370e4101b6020920b005e44a46e6806d00ea01cc37a8077930e311203ac0411b9a01b484a920b005e44a432189871cc501ce9359095086e482c00080db039e3f240aa828680db18ec020807318ea482c9358625000201b406d8049243600041768fc91e4901ce0d08dcc80db2b74156859c805f0104905807b01b601cc000819f036e06c46c6806d07560104039819f1b9a0104039819f24d606dc0d8807501820adc62482b10572482c12e88b71b6e355400082f51b7a37646f38daf082603640178143028237141868d2280eb0104039819f17a901ce781872080db50645054041808201b46c24041808237c202dc491117a0b94243404180b6010406e8155143d01b6020815516e9016e02d8e8880bf27cc0b289b480b701046f880c300b60bd4189830d1c1a397c0398d6f064a397c11080f5030e45a202dc15501ba1f32027c6c90fd5013634184cb0fcd010623c8041034227c2020c1c908f100b611b81c48027374400980cd187e00b467e80d3019e03447358caf1c6e1934438844f086900b661f802d0e42068473b402d802630fc65780d71cd639dc0d0848f1ee60312009c02d1ca6046c0878e71009a14e473b8dd1009e33f40098d67018634dc0788fcb009601040c181970346016c6cb8e650eca01dc14e93a2808307246e8402d8186043c026938f023639c429c80411cd639dc20c8dd10026359c69b80f1005a0cc4157853d025901366e880131ace030c69b80f1028201340878e710026359c02f85071cd2140c0208e6b1cee10640618d37028200b401e8c3f0eb61cec0368e5305ee086c11282291c0a388471b8e7903aa16c4106811f04f63c6415285fa80db004c6b3803d018634dc0168141021e39c40208e6b08321d6c39d805f0a0e39a42818dd11f96012c1138219059d017e0878e711cee37440278cfd0026359c0618d3701e2017c3aa875f029a016a02fc0131ace030c69b814101e23744026c11102260bd414140419cee374408d8075010a017c7348421021e39c40098d67018634dc0788141007a30fc07584c10c2e110c02085030a7640541ff92f91e3a399c1df863500da2de41eb85fb008a1efc0ad875d1ca6044c112822905ea386471b8e7904da07ca020c0850026359c0618d3700824a6c5be404180be39a407580850842043c73880131ace030c69b8141007a013402080a9032e3be47298225045203bc71b405f80ea043c73880131ace030c69b8141007a103c2838e77010a02a46e880eb00be399c0498123088614a4254412381d6) (ReplayFast.packedGroup 6 0x1bcc02089a1060a244a030c041133e0c142ec400380c225ac04880e1000601843878057006a03dc063c1b11d62132c35686c907c62454063811481ef151c36484cb0d5a1bcc330891505e2031c27f40e18082267a030c041133e0c141a080038006015e02b86210d461c2403084d7008200d437980e106de267c17a86c9001a202c36f8311067e04040b488010932402413d83e701ee0636798881b215903de0c18df31bae06d46ad80f71a4d038602b8621237a25ac35187090082267c364800d0dbe25dc2de90090fe62692030c057039200d4030818d0e1e03820c6c0570c4246f44b580bb1355018602b86210d461c240e48957280e135c02080350de60dbc4cf81730d9200344058311067a018431086f31bda1fbc6018451117d015e26b805682571ed438a40998a02474c0e0404180820dec3898a0d135501064d18503006a1bcc020895d013226ac35d8715106618543988e8b0ad218e4095853900a619847d993ad1f1606320fdc6550dcd063631c8659090a49cc19486948257026428180411d1615a431c86151d0a063432e804b0cb24b7436e812a831b010474291d31bad02660208712812300d417a89e480b7016c29340418a06010435d871510561e94417878d006a25743878091013205fe0e4825881330e844c08fe712ed024601a85cb134e25744b385ab12ed01064d5930513561c6c38e817f05921bcc351809912ce185433085cb118e269c02083a513020a844bb404192ae0244020898082ff00d44ae809907a2259a04cc3a3074e0632020d113011900d60bf80410132437c8e681730482000401a896682ff108c330836d06d637cc0e4800102fe0902020c041039207ec86f800083f701040e481fb21be09020fdd1cd02fd00d64d58035130105fe04c89ab13020e0c4d58981173a25da020c04102fe07ec101837b1be6086c8e6899f0d761c5441587a50486108c4b3421b83f602644d54203982607ec04c827b1bad07ee04c804102fe0bd4000825882ff026402081fb21be00042b6866106d6080c0bf8dd48407000404c90bc83f7437c4b5409980821b1486f809900021c8c8e6821b26090266389837b260a108c4b385cb0c6e437c4b591cd130225dc4d38333045d01f61408b68808307ec02091cd21be01f449780990ee6172c20040998c46202a020c04100fa1a143488531001a1982020d0df013201020fdc04121be158c0fd8099128107ee86f8139100201068e68041031b255c0488980808301f433e8041220605ca096c3ad043a372a020c07d0cfa43c403e90df0cfa1a143488115025a0dac02081651c3904b61b581c9025a09f447f812d189607241d693dd09e104b60e483ad043a2a2208ac6f3053e080c41d407da1be01f408a91cd0bb21b3437986a31076188c60680750002072426984d10a120f242ab81731ff609f426f411580fa437c3118c0d1f72202c00683f3047a04b42b2890d0b0e0454374412da39a25ac4ab8221130101f603e84d300eb1bcc03a407d8de6244c86f86f300fa000412080571356014c35186c90d4217cc26191cd03f606344c083c70d724ed203ec05700fa0a9437983ad043a0a6c3fd84370de617e409680758d4601d2152c24d0a2501f631186f302e605c4045836b211601f42578874853707242b78dd4853336340b684f6802b009c00f801484cf0bfc1a4424f933226c41f789a084731a1436a8f24845b451c338421d843a270c1c0826682ff05fc4e0838114d904464b78b7281770bd405d825d13c902ee17a8713074a023204cc6610c2a1a8c364800d1016026436f409f8d461b24265891d0405025613484cb1fd21bcc35186c902ae48dc215854720120bc411685631b220252046c6370c2a1bcc35186c50e26096c8e6880927524c1404686610b96027c3ec80bb00e604441a6834f27720a541fd820c837f18ec4ed418d8b96269a0bfc383071e26f20b2d3050d8a4ea430a86f302ca155a048c18306860e0483693a90c2a1bcc1d68f0d07521b14982825b072608e404882e713da265454d8fb302cb06fc4058311049d02460c18343070241b41d686c5260a096c78693a90de60ea41c9823902ca427c90187ab02161db43b7817f049e06fc048818d13da265454d424f875a1b141d48f0d0cc218543518073001a202c12786de812306fc0484239868619841b785cb030605cc35183810de21bcc4bb89a7134a257418282e71fce15ec36085f30f4e3e9426186730d3a014c101832d133d088698282f506861b140c186611c3a0dbc10dc423075107ce489856c83bf0bfc4894185870235f2076c0ed0309075e18590a903bd057e20c92f681f71aa407d41018d520bfc2f940f3830e37ca067c55b0362156204fd1b51ea6196204ac56304050146323805080df2b940b289d880bb033c02e806f237e197430b8a1080df033c02e82e90ed60d8c0798de480bb033c037809500ba170c6f2809f01e721cc0d78df2813f033c02e86570c2e46fc508405d80de025437b805d022e194432585d1013e37942fe8df2813f0ba437b80b707be24ac18b4095819e0ba437b8363013e17e42e1892b12520f7c18b406f80ba0ba406786f700de0d8c2fc85c312520f7c25b831680df017403782e904721aa45ed915d1d9a018c46481dd020101be17486a90dee1b2448985f300de0d2c3ef405d85d2)) (q (ReplayFast.packedGroup 6 0x51401e8eab1d2234346d1804b083a00c406880f5044e1caa120cdf11ade0674754423d8d9250642b2890d054508be08791c3013908a61d6888d0761088e0b28dce819f12e41e54023803e008c2a140038006033a0e2c00303890886001827e8087000c021421b800615fa10bc0031f75081e00183008407000c51441e3800618b20efc00317dd070600187a88373000c2c641b580060aca0d9c003188d06c60018bf6831b000c582417980060d7a0bac00320090596001837482a7000c5604147800629420a0c003161d04ee00189a88273000c4b0412b800625ea094c003135d04560018996821f000c2ac41018006277207bc003136503860018b4e81a7000c2aa40c7800626da060c00306e500162838004813b000c2ad407f8006027413e807f17ed02ee0aa8dcc80131dac03f9440800b001400486088173000c1bc40b7805e3a32054c0030365027e00183730025025636385b726ee1fc2030c0030ab200666c6801926a200e600186f705d2244c2ad806107c2023404a8039103220947598731013e280c55494431485027e87187d5145502560018a41163a2a9c5878a010d861bba046c0030ab61bdc17489130ff602dc3f886c700eb185c31c80c080c30f84030807500722064759863280eb000c59a406180061e7402b9025105620cc39687310072285476e8a5080af000c5a78a1700a33da45294039939e1c0201ac6170c7e0caa00cc6f705d2244c0bf40038de6000c01a8039003218dc04284d500ae1b140b48661275204ec35486150e26231c7fd401980ae198401c8045003201442b480611fc637ca030c0570cc200e4022801900a215a41b4861500ea018404640758cba18ec0f1406180ae0cfc37385d12752198403a803904ce011400c80510ad21bcc32484dd065204d40aa8df2808b1b2400681688033015c01c80190cc24ea430a80350de601842b48045011a0cfc99c80750c761a0404a8655089a1b9c1548fe302a6070204ac057067e01a40358003007219841b493a90d52185401a8657125202541338df302aa04d40fa918f0e05025600186f306363f8c36887850a6902360e78df2808b015c01c801900c219841b493a90c2a1bcc1d582a70c760b5c0468263008a195c226842d015229e42ab830d0ef5023602b8039003201842e5866106d20eac30a86f3054e3ab41588569275201ac069865500ea154c2288df31fc648240aa822280eb00d405c4061806a02ec04693388073015c33083690b96019c0318061012a024401c843d1e6201061d58dd68073172c02b866106d2018c0308095275200e4048861500ea154c0208db30ad2027c1d5863b0cba02bc6f9409f80ce10142b48003006a37cc88f80eb01ba32cc77682288123018c033837b012101d637981df101500e604a806300c2019402b866106d24ea435486150aae04a422d826700723cc40c68db30862197ca1483e70c7601d44c388e08073018c03385cb1be600e40d78dd70123261c31d843d277d00e603280632752155c330812900ce18546f98039243e519c02786e70ad202446d9403988b637cc9d48003006a3fec0ea949f0ad250a401c8074812b018c33080570d52185400186f30c6e13543628713118e02540a387d70862218c7fd40958e26015c35486f30d8a198430a8637118e13549d485530282019c001809504da50aa04ac0030de60c6c7fd406180ae19841b4861500321c4c98281650752027c04a856a8033015c33083690031010602b870f0cc20da4020801980c2006403180670cc20da40e486151b6610f41d784f08033172c33093a90d52185401a86f3018e35fc05d8483009e006405c40c78cc20da4030c3ad0cc20da410e829a80a319849d480350176396405c404180ae0184330836927521c3c3548615006a1bcc02885690d92202c0068101067e1b7c0b490090996134c28f85d507ce155c24c8041031a024421880370c76482c8fa4091887a299c8fa40518cc20da42e5870f0c2a00d431c856300a202341d58091018339640ba8206812319849d48615006a155c04880bb1b662ddc6eb40bb8c2a35fc31c93a90de6120c02282630dce19640bc831b171d023633093a90c2a00d437980c1012a018c340808c817302442ab40959afe18e421e80b91bed024619f809080a318546bf866106d2172c9d480350de60dec1e3805101820afc04e843d011b0cfc04685570123153c08c82670dce16240a4408da752154c12a85c71f05018602b866106d24ea42e5808d0122155c04a80c70cc20da41bd8061078d023602b80bb0cc20da49d485cb0e1e1aa430a80030de6031c364880b001a043c0468101061a1b7c0b4900900a6155c26983e7097e01040c689730a6a0eac22a81be818f1c3c30a8087153e04ac74589d305920eac418863b0e5e426432e40bb8cc20da44b740918c7200d49cb8217040d023637986c91016026c125826880c3172c9d486151afe03049cb82bf0aae025421e89ef067e153c0fd405780ae000c0008f6c80af000c00080350cc20dbc046856d0ade027c09c40398aa6185400180350de637cc01c851f1ff6482c22a81b9037e0eaa020d3410bd9000e001803512b9000e02b80530006018405d896a800701840018057008200d44d080911306031c0018041134202444c1805701ed0246030803506862792030c0610006) (ReplayFast.packedGroup 6 0x10cc05380ad1dee4f4c9ec93d5014a067c11981b7187612b46f0824f08fe17aa056c67f0071029e13d81c90ada0eb46ea408d8d8a021a023c981048a02344c080471af23e9441288330f4643841cd899d135a0f8487f8988808f26044be81ed014e011c306881912e243841f08974810f02a40568619010e030498287130c6e259c4c081d9075204ac08a8565013e267c35487f702521724008906325a1030612d8967130226949888976815b021c4b380999302026400980c10b6a029c4d6931112f9029e12281ed0c62181c3d68abc81330914046c0f7025618c43d640878dd618ec054861905aa30ec401824900723e74338825f01820c2c35486e325ba111416993d327b220146f940798d8e0bf437040598732049c0c7832e808f09141ca86310cdd00e631d8619049230ec3388150802b1bdc1b38014806b33dc054403185da11a2005c9ab1686002c2818035007a000435482f501c205d43648031013a043c1f084d7008e132c5a487f10d2e1e8c5758821103e20647d08ee5158604447cb90b105ce388c2f0824702ce0cc419b8fa90b7a17242c78b4d00f2079a018c03d000200e46e6800b17aa076c018400b806a00f400082f500722cdc043800b1b9a37ac29c80a700a5002e01e8087166e000417a8039021e027426b804707c2285c5a4800b10c20d9c6e74035806a00e40068dd0806b00e401a8a1700b200f400082f5166e374402b810f06ce3b2c26b809880b300f400082f50072016459b80871b9a023426b80a7808e285c2da83670133002c5a4408d966e0384843805280b300e40068dcc807b00e40708b43007a2cdc2b6908717b237bc029809d008e0f8430b8a17169250fc2568059011a142c31c878712a902360708def00b212b430b8bd913be023407980cb0a2e14d446584f303c24fe4315408d963612b45ec8cdf014e11dc5298de10c76165c40182d50f2501665ec89df0e42115479a8cdf10062c6c0538a52807b03845a1809900721b240468b03013a43fc6e68bd510461cbc3b68edf163618e40568575095a00f4047872117f621c40c083d500ce042c61283e31206014a01ec639013a2f544ef8c9d0f9e1864250803d02e64c1c1aa81710c0a01642f980ff092616ea056c09d1bdd00f6017803d08f102363648039011a37bc08786a7021e132c6e78bd9123a09441178534811b185c5a180390ade0b1421b84b5011a043c6e68bd508de1fec43183d52291023636489df0072011c35384cb142e19e45758173011a4dbc14981b8813300e404c810f013a2d0c29b80e107c22d2465b8572813337340068a30811b277c5758173140e0612036cd6d21423a8201ccb43039200e40368031007201b428181c90002014457586a905ea03840ba84d70b6a151c5a486970f46208440f8819104a3e847728731158604441738f972162388c1dd85e102ce0cc47d485bd0b92163c5a681d300f31b0485c85a70eea0f0c26440398392285c01c8b37008e00c201cca170072011c02940398a0600e45a480e1142e1f8c40f87af0d320beca19406d80722d240e485b5000100e60e4800105ea038459b8ac300720144575858b001501465178d2c8073285c02380e10f46208c3978b372212014a005caeb01c21e8c412873110461db440c8ee510422fd440f86070d2e15e449c893d158604447cb90b1029a0eec1dc8079048e059c26382250672002c39487550ee2044c0e981810b1e164406a9270806b00e412e8dd1015237c405c8035021d00e6070825d0dd62d0c91181c90fc60004054882305d21cbc3b6806d122601441138b3706ca058c7ca8ab30326072c581801104763cd401c840501321dfa036cb430392488c029810f00622b3c7d58b36806b00d402bc09d1be100d637b82e91226038412e861716861f8c6f8882110461cbc3b68039006a0fe42b4404789ae03843f1825d127a01b404e83e11692011c5418001017202b40f281c915d636b498981f8808f01b404e80e10fc6208c3b688191dca09740238cc524460724073816b003201440b1819302fa042c01c863b111a094c79e8f23058e3f2c426820e808f03843f188191dca039c036809d01c21f8c411876d0e5e2064772882104ba00d42b48437008e2234092404794a6015c0469188806b2cdc04e86170d4e373c2b98bd902ca00d429b80191636058c1a8835702fa042c01c863b111a205c2198451076612040f4804704122d32036c25d047a07240368dcd0172076c518423d81c21f8c411876d0e5e2064772825d0002039c59b816b0dee0144174822706ca058c0e58b0304761fec14a8dee8477488c7ca8ab3256a10fc214422784a61e7402b416b81c21f8c40c8ee5024b2bac7f38ac28063043c009800d00623a8a073cac31fce2bac37b826a80a303841bd83a100a1034606884ed01ce31ec48f801281cf486c07480eb17450346774921a80ab1bd4362891e80974b841459435272229ac21780e6807b060c3348e8c806300c46f88241024a08f43648183007a03a411d816b0342065c0d186551d12012c2128e971a1a001474e404b81d2015426c867d02f2000413d403d848205142818183009600f42628e9d01b23aa40d08197034634346d18e89053a4f7c52e403d848204947f68e5f0346314a018c241024a1b2428181830dce1b7c2dd85b91d7237c40d081971f96))) (q (q (ReplayFast.packedGroup 6 0x128c0668cbd1ada3a6c7508d0b1c1600ac130815f000a1d1474a809708923a3a012c1551e6200bc00086a903460674086871306260c1c0198025023a009c2b480d100de016c7da89eb26f5009e364800d05790096000830d033a1aa401280fd00de158c364800d0c8215742e4802680df000418683070626068c38981551e621aa42b480d10c72016c91189eb094a100c92c85c90dc9016e301877906ca0592029c7cb016101064c38040807f331491181c702aa00d201ec195162a031c7f1402798b6100421286e48047009c0114035a73e06ca00acad302822a844848b10800f07cc0874003827600f4387800302fe001c001899e800f001c01e895d0fc6206475987d512ed001e01a824d007a1bdc003898f0ff64cac4b386311e8e20ac4258984800f00f4812882b0e5a43fc3d190e1130a014c4d2400392ee00f435e8389007e000c01a86f712ba0054364896b0d36048c03782e3059207f43c489a728b62d5c48381ff01be26144d289670986046c003403f800600f44bb83890d7a1f8c40c8eb321d6516c7b78967134e02f44c74003807a002c0e48035000600fc047896a807f0d9c6e84003807a002c1c780ad0e620eec1dc81c9006a1bdc00193491b9a0d344898086807b01cc02d89ab0392002c01a8113007a000c01f838721f6374c1d1896680e7016c005896b00e6023401e407380b6002c4b5808d12f9016e01a91bb1355015e1ac86f7021e244c060856a80ab2e3c480865e80731864124803905aa30ec4b2805b088a4f5a01ec15300ae4c142b586c50dea004c01e8055099603ec039403d84b62af434b86c5157601d430b803c80eb1bfc41188250e5e1cc40524057a60a01d42b3805680eb4c142b385610dea00447c18e59086e029c03a86b301fd029684c80a480f718dc36288c480873a1c04e8f6d0386110c743812709ae03d421b861b093a123463f8d6b1b363a0c7408145008639ec27984631a760dfc65940439d0e3a0c0218d6b1b36070c06e8fc9028a135c22183d3243601ec69d837f196624d423388151e4a027a07ac12709ae070c0c1844302023a1c0218d6b1b363a0c07a81291cfe490c283876102221cf469d835309e639ea094c0dd202a488c0e783ff02aa1a9c1e684fc824f043c743410183c63a1a01fc03f027103660b28f24818f03740748065013a031c0b981970322463c0c181650e721732063c03501c60d1a054c8491ba9023e1ce8976808728240de800a802f373423c8265051208b2005c043002e002a01ec0d30315005e0808713002e0dec01e89c4802f005c4df406f9fc208143cc4043938a04041c48017137e00f688690b4802f062c00b803d05d21bdc06c403d802e1aa4009803d00860bfc027403d875a0874836401792ae02740e4810f00de005c2b68dcf00320d446ea9439007901be4e489c5020204a4037837d21b61ecc76d89be80df02a40948127018e01bc30f906703e23b2c1e989c502021bfc04789cc80df04a409589c505ce0df44ab812d068604040379064825b1b1408086f50d52049c06393111372191409685f305d60bb40248056825b040426184cb1906275202bc1c900ad04ae094812b02021e8c40c8ee5068604b44e38a07216104b636589c48257040455e939913c104a6080869713b204a409385b5018d04a6080869b137d023e40c8ee51f2e1774412873110323b9441087c706fa3e5c11f85e50896023c7c5828e824f004c12e834302c902c68dd8a53028e02c41cf8a2d13c6262c3f141258d8e172410c407d80fa373208fc1790fe212c40434115a246047ca1540738aca01ca089c6c5071503de36c80f681e71bd4079407fa81601fa018c4cf006104460c18236809b1a24026410b86f6289207fc61706ed03de369815681e7185c26f40e78c2e1b5a070d4190e49037e376882d1056203439685db0df90366489810e81ab215c9dc90a916020842064c0c9009d030604e80c102e5032e06f8516818f00fc06340c186b61fea053c4b5014d015636686f506461a9c3ec8072807f257402a803e8153072402cc10f1be100fe02c89b50392043c6e68165017200fc9aa838f001501664da84d70152002c1c78889110a0164056c82510663b1a02cc38f21f21cbc2b9857508321dbc3cf873107720eec0a580d9044a074488382d10f421aec89086670d36016419d40a980aa26d450d80a9015a27a2054c0550152072426586c901321fc409640ad873a27b204cc09902c902a602a8a1b136a283c994882b0e5a1e8c50983e121fe27ea053c6f5260a1c4c30b90ab037d029631b8e1d0cba0dec7c5408d811a42d204cc7f101710236771903280ab01544f3869b011a209439889ed06664da44da800112b9017e05c801280ab27b402a91bb015101564ae89b5070e01540b2805f02e607246bd405580aa1ecc39687a321fe438450989f900a70f84029405587720cc436287f105d21aa412d88c900262cc450980550f01023612d84b2802b0a643648014810f043c0c1818a807f060c0e486a9005e02dc66e8a771ba637bc01f83190ada42bc46440478c32088a01ac08d1302011c07b8383014a02a45b380870d8e04a404c8967006a092416a80ad0b7a111440993d5022902964cf86c9010d01ae03580630a9613ba023c08d0152021c33f86b70d921b1c13d804712ce092431d82d51006) (ReplayFast.packedGroup 6 0x2400c8021003e11442fd86350422167408784e708c60044012819d0fd1008e00f800f002e07240008051001200440148213004e008c0f5803f03be3f2c4654029803e005c0e4800f0c3210ec94790ad034206647f18042804f0084087801f002e07240008cc52446004401480f1227222948e98fe3103603ba012c213021100860108025003e003c00b81c90002014400e800901e60eac0c440259cea003c008827d1861007e04e801f0043005c0e4804b001e005c0e4800100a2007400883ab130e1a7a00fc00f002e07240008051198a488c00e80190c3200440719179038e0a1c9358fc9029e18dc1d581c3021a0d2401a401d8032003c4018017002207249118cc500020144010843b0872084c00e81c7007e056c792401d802e07240008019001e008431d800905aa007430c8011051e007c0f581cf0092053c018810f13e1008600b81c90002002431d800f05aa488c00c88030c32004414393b1051e0c2c0f8925d003e3f8c0e78221027e053c0698ca900222e7c00782d5052e097401781f71a7a119405f803b044a117200fc00f0c320b54004828f002e006440180dd01d64f5c4478a7e8033006463f85f5002e003c00482d5039200760d081a30585006637a868b0dee005c008898707562e245d8817b185600d45b240178dd600440108017013a11e200bc00f0042186400480170bf60074338881a802f007c00780171eda00046c6863b013a0062010c01f001e005c7b680011b1a00243fd80210c7613ec0354021803a0024008802101ce11e2010c0170012004435f8534803f005c982401d802e003c7b680011b1a0b54982801c8033261c1d58dd2802f005c375800f0c32002400c80210002027c00580cb004a15b400f83b6804b004431b807d001e0ed4389801104fa0d3423c809d021e244c8554021801e0b6c16e80111b1a007436281690186043c6e6821708f100760078d0500d6261c03f8dca8033005c00e86eb0032005c0048001013e002c1db856d07620034364802712b2009200fc3b1039a009c06440178dd6003c008863b083e005c61d401d8dd600640078d8d008100660078009002218dc286801709ba0272007c011003a007c010800102ca46ec0078019021e008400e80090362068c00f801113e100660108001003a059400481b1034646ec00f8011003227c2010cf6d0016007c00e8009002202e40b281b10dee0ba40e4808708f2244c030809c803f013400e8009036221cc0b286f71242021407283d500ca019c05c82e91eda002c0088087122601840508021003e0f940fa82210cca04d2030d0ab038a08a2026d20b003a0024008818300020184026806f01c64e7c0b281b1198a4824174932503461ac42e6404d8002007400880e5042e0ba4992804c80df37c4030c01d000205948dd8060803b00746e8405b930e372a00ec06f0022331400e80e322f23f24511401d803a012c004806f217e016c31d8cc500de1aa40048011018a2c547e58fc911f603745c382c0809718dc36285de803b0044025800900e6447c30b92890102083400e90972416002c03790bf045208741fe4073a4163db4005806f0d5200446e68b6b020604f4117406f8012000404f836100de374437b80e310e60212037c0010022012e0e48b68801f018423c4009809617e4300800f12420022007c00f00223fea025c00f0c0617e430080111376200c04f804b04ee09bc23c806b0a1a02740879473097e115c24c81490bae030a035c0110756261c544404b8c0617e44dd809f001e18040088b6904e209d406d833f0095016e00883ab0fa1003e00886030bf2016c4dd809f00d6003c7e580931e49003e3b5800f25ba25fa035c6030bf226ec04f8601050a09bc3b5800f25ba099c09a405b8506016c0b285f904ae094c1748cc516ee49cc0078b9280b7016c7e5800e80b73314062404d971e0b7a01bc56f0ff60272013c6750cfa1aa408f809e804b300c00540118022009c7b6818d006e15bc0088027004a1bac3908206806f1bac362810f04061a9ca1585f306061f62012c027001619a401287ee804f00946f98011004a0004354809d021e080c30b8119006e2324101810f0dce3fa41318569004e03946d940378022043c04e818d0d520c341818bc70be6244c07b86c51f0615a2013c2070ad10096012921702aa3cc400889eb021e13cc01b4025813a00460129217004a004401391eb005e01340dd856903aa009c008802f23d601340dd80250ad218e4000810d17f6016c30c827717aa19c4990405b861a0c1c31c8165119a4bec05080a30dee045c0928021003e019c20184bc804f013400086c90dd6009c03587d6809b002c33480b6804f1bac2884011804a1bd40088801001619a41484011a3d6009c8f586370dea009400091bb01c21c4c1d380110fda186430b803382ca0432008c6c50c6e1bd400881330141004630b80111022035401984bf043d00ce3548687010a05a42ce83cf10a100966f880250c2e27ac8c08370804f02dc0054025804a19a400581c9016d00966f8815500023cc40128027009a1b240198313013203ec30093b2806700040aa804d0d921aa461b812f0d92055400086a9186e2fac3f38e6303362502013c02f004a0554798800103064c14013828d13d6128a013c0d123d605547988313061a2db44f581cf1c8e)) (q (ReplayFast.packedGroup 6 0xb6405a40118022002c6f940118016001400486f700ba0d5c14a87fb013a002c6f8400f8016001c00286c50016002402e83511c39002e0048947000a002400580110026003c074818703923314000805103ba0b7c17481350c760b1c77b87f51e4d003e00880130016001400481870392331458c800e802700440058009000a00b40ad8b1503921aa4174919d032e015447d8f310d6a02c442b80ec802303ac7e492dd03f6002c0028009030e0724662847d001f00043588052801700247ca800901f2055408e800528060ba437b89130392064c9118cc51e6227ac3bf84a3016203b410885c9012900160028009177e002400280f9001e04740098017013e1aa40bb808b0112020c00586eb0c9e09a400880150c7212ec25c80cf104e01e401988f0802b002c004800501f205dc04580890dd6193c00a800f023a09a493689eb0026005c2b48bed0756086c14640118012003c00280f902ee022c00580890dd6193c08e826924da194c4f58013024212fc9fb856900210056002809f0012499c04e84990dcd002e004800501f205dc041808b0026005c0058019002a129c0d7810d02ca086c03b84a0802b006c004800501f205dc045800b0032003c08e8013002e027c35480150cfe1a2400e854720c23ea45c6852a803b004c7eb40158036002400280f902ee002c0418071001e047400980170306027c3548fe924da15a465e8e5d1d3635b4685802b01ae050c00e86c7080e3a7c74a8015015601b43a786d114323a9a00ec09f0d52002400280f9001e047400d8fe90016004c37183f10519006e004800501f205dc045800b0032020c007811d0026005c92b8345021a129c61b89130519006630b846e801700248c7800501f2003c08e809f013a185c00d40058dd6004c005809f0d52002400280210032007415d801e803b18ec30b801c803f0274009800b000a007c04f86a90012008400c81070c76003c6e689471e62073c82f817680430014009800b013e0024067849913ea02bc510801f813e05941858150800b004c005809f130e0eac00280cf093202bc04e8dd2800b001400cc0190026002c00786d31be63cc432f4005803e185c002401f80260eac4c38019013a3a1a002c01300160074004809f0d52041c0bb80830032022c25382bb067a463c10587890756261c00b8183001e102410a8201036a043c346809b05fe49b45668d6b1a0239fc0028e6e8033027c009800b067a005c0078009032e06bc00c810d0c2e116c375801d0c76016a00ec09f0d5200243c286d30cad00660098017001206bc0d681651f6e261c0cb8dd68027002498291e30e25002e00580130692027c00c80d88027002c0108789002e004c00e8009001e49b404f801f004606b40128263002219dc9a68047026a3c9432d816504e64f64243894a804b00240d680911ba9008e00b800b0026007c010810b1bad007e0108009035606bc00f4021813e00842eb822b269a04d2010c09f041e172411a401f875618ec9e98222803b027c35486c90dc5004e0058017001e002451c89471f2a061c6628f31039e060c04f80131e4a4d342e4823101222e6a009c16503be3edc39c89871735002e00b800900260594006800b25ba474c9119179007a2b3c40d8bb48017005c00980090016005c009800d003a007c004800f24da059409b810f038249bc2a6884d0166008463381ab0c761e440a84021801e027ca258dd5042602440f78134803f07042b4401d802e004c0b280091bde06bc0d68dd31f6e261a00bc1c9000d004e04f80090306004c6e68a39128e061c96e91d3198a2c644c386b10b41004e04f8f25021e02742a384eb0d16027c11c86a90012185c08282bb038211cc2b492dd1b9d003e04f8069067e003c0b28013062a3c942e8934d02ba153c0878dcc8027027c08c810f001e059405d400f8c32003c04f86a90012005c32586eb00261b443c240138c32003c00b86eb0012192c40b809f00260b544c3833f0692006407c81550232043c177816e802f027c19f80170dcd006609a82791e49005e007815d0a9e186400982d5130e34140878dd2801f1864009809f067e1aa4004800f0b9218d436386e502ba153c0878bd50f09004e04f86a900f60022007c0130a9e043c0078def001e001c0098069013e0cfc0ac820f0a9e00240d781ad021e042c6e94013801e001c0c1809f067e01a40048013035e06b40d48fb70afa261c108810f0b41004e007800700d2002400981a5034e1ad44c38dd48027186404f833f00c600242be816101f200440878bd5115d0046003863b0c720faa007c09f067e01a40048a39128e05547ca81870392083c04f833f03061c4c0858b9a801745b40d94007800e05cc00440078012001c1a88012800f37c4004887700160d540038df2801737c4005800f001221dc02f824d0072422c1909037002200dc05440118d0a19f40048f8f1dfd003e6f8800900ba0d5c43b80371be5002600786190022005c0e480010d52007c010810f001210e41ed84cd215a106a004c00f002e07240008051003a002402583aa8013003c00b81c90002014400e80090096261a004c021021e002400c801f0ff6005c0e48001244600940148023042610048e283fe804b0084087801f002e072400784eb004a4a3c0d081990085009600b81c90002003c00e8cc50c32) (ReplayFast.packedGroup 2 0x6002c02c800d001e02e4002800b001a000400386c50dee002438993050d4e0dec1ad858300ae041c155813120760452007c0050016003400080070d8a18dc37b80090c32205c38986a7119d00360028009001e05b417486a9001601741ab8351002213dc022804f001a019447d81d70c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29781 : (runProg 6 (evenMask 217) (s29781,get4 s29781 0) p29781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h45 h46 h47 h64 h78 h91 h96 h109 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29781 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5146,Z938,Z938⟩,⟨Z1814,Z6426,Z1814,Z1814⟩,⟨(R u117 Z2750 117),Z7515,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4152,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,(R (R Z5395 u45 45) u109 109),Z1118,Z1118⟩,⟨(R Z2003 u47 47),(R (R Z6710 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7784 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5685 u45 45) u109 109),Z1316,Z1316⟩,⟨Z2188,(R Z7006 u47 47),Z2188,Z2188⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4818 u45 45) u78 78) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1556 32),Z6106,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7300 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z5194,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6498,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4210,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R Z5455 u91 91),Z1151,Z1151⟩,⟨Z2024,(R (R (R Z6792 u16 16) u64 64) u128 128),Z2024,Z2024⟩,⟨(R u57 Z2956 57),(R (R Z7843 u46 46) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4590 u45 45) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1343,(R (R (R Z5761 u45 45) u109 109) u112 112),Z1343,Z1343⟩,⟨Z2230,(R Z7074 u16 16),Z2230,Z2230⟩,(R Z3259 u128 128)⟩,⟨⟨Z740,(R Z4875 u78 78),Z740,Z740⟩,⟨Z1593,(R Z6218 u46 46),Z1593,Z1593⟩,⟨Z2611,(R (R Z7392 u46 46) u47 47),Z2611,Z2611⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),Z5266,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u109 109),Z6574,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2845 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z327,(R (R Z4282 u45 45) u109 109),Z327,Z327⟩,⟨Z1178,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1178,Z1178⟩,⟨(R Z2078 u112 112),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z548 4),Z4674,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5821 u45 45) u109 109) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2264,(R (R Z7167 u46 46) u47 47),Z2264,Z2264⟩,Z3372⟩,⟨⟨Z756,Z4951,Z756,Z756⟩,⟨(R u1 Z1663 1),(R Z6302 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R Z7432 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4084,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,(R Z5316 u91 91),Z1088,Z1088⟩,⟨Z1967,(R Z6662 u47 47),Z1967,Z1967⟩,⟨(R (R u120 Z2911 120) u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4366 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,(R Z5552 u112 112),Z1235,Z1235⟩,⟨Z2163,(R Z6944 u16 16),Z2163,Z2163⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z595,(R Z4766 u78 78),Z595,Z595⟩,⟨Z1497,Z5986,Z1497,Z1497⟩,⟨Z2444,(R Z7238 u30 30),Z2444,Z2444⟩,Z3424⟩,⟨⟨Z864,Z5046,Z864,Z864⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨(R u53 Z2729 53),(R (R Z7471 u16 16) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z5155,Z956,Z956⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z7542 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4159 u45 45) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,Z5407,Z1122,Z1122⟩,⟨Z2008,Z6740,Z2008,Z2008⟩,⟨(R u121 Z2940 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R (R Z4522 u45 45) u109 109),Z436,Z436⟩,⟨Z1322,(R (R Z5709 u45 45) u109 109),Z1322,Z1322⟩,⟨Z2199,(R (R Z7030 u64 64) u128 128),Z2199,Z2199⟩,(R Z3206 u128 128)⟩,⟨⟨Z719,(R Z4848 u78 78),Z719,Z719⟩,⟨(R u32 Z1560 32),Z6136,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2576,(R Z7305 u16 16),Z2576,Z2576⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),(R Z5208 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R Z6534 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,(R (R Z4222 u45 45) u109 109),Z302,Z302⟩,⟨Z1158,(R Z5463 u91 91),Z1158,Z1158⟩,⟨Z2028,(R Z6835 u46 46),Z2028,Z2028⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z514,(R (R (R Z4622 u45 45) u109 109) u112 112),Z514,Z514⟩,⟨Z1358,(R (R Z5767 u45 45) u109 109),Z1358,Z1358⟩,⟨Z2235,Z7084,Z2235,Z2235⟩,Z3317⟩,⟨⟨Z744,(R (R (R Z4881 u45 45) u78 78) u109 109),Z744,Z744⟩,⟨(R (R Z1600 u91 91) u96 96),Z6238,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,(R Z7399 u16 16),Z2635,Z2635⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4008 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),Z5276,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),(R (R Z6598 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2891 120),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z332,Z4306,Z332,Z332⟩,⟨Z1182,(R (R Z5492 u91 91) u112 112),Z1182,Z1182⟩,⟨(R Z2105 u45 45),(R Z6913 u46 46),(R Z2105 u45 45),(R Z2105 u45 45)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z561 4),Z4692,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1471 u30 30),(R (R Z5827 u45 45) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u124 Z2276 124),(R Z7188 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3380⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4971 u45 45) u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),(R Z6314 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4102,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1101 u30 30),(R (R Z5332 u45 45) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1971,(R Z6674 u46 46),Z1971,Z1971⟩,⟨(R u57 Z2920 57),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4390 u45 45) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R Z5564 u45 45) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2169,(R Z6967 u46 46),Z2169,Z2169⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z620,(R Z4787 u78 78),Z620,Z620⟩,⟨Z1533,Z6006,Z1533,Z1533⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7261 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3441⟩,⟨⟨Z890,(R Z5081 u112 112),Z890,Z890⟩,⟨Z1763,Z6370,Z1763,Z1763⟩,⟨(R u117 Z2737 117),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5165 u45 45) u109 109) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),Z6458,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),(R Z7574 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,Z4172,Z248,Z248⟩,⟨Z1126,(R Z5422 u91 91),Z1126,Z1126⟩,⟨Z2013,(R Z6781 u16 16),Z2013,Z2013⟩,⟨(R u121 Z2944 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z462,Z4536,Z462,Z462⟩,⟨Z1330,Z5724,Z1330,Z1330⟩,⟨Z2219,(R (R Z7036 u64 64) u128 128),Z2219,Z2219⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z732,(R (R Z4852 u78 78) u112 112),Z732,Z732⟩,⟨Z1564,(R (R Z6166 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2585,(R Z7349 u46 46),Z2585,Z2585⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5221 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z6546 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z307,Z4236,Z307,Z307⟩,⟨Z1163,(R Z5471 u91 91),Z1163,Z1163⟩,⟨(R Z2053 u56 56),(R Z6852 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨Z526,(R (R Z4630 u45 45) u109 109),Z526,Z526⟩,⟨Z1394,Z5788,Z1394,Z1394⟩,⟨Z2239,(R Z7124 u46 46),Z2239,Z2239⟩,Z3339⟩,⟨⟨Z748,(R Z4897 u78 78),Z748,Z748⟩,⟨(R (R Z1604 u91 91) u96 96),Z6260,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2649,(R (R (R Z7410 u16 16) u64 64) u128 128),Z2649,Z2649⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4026 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),(R (R Z5290 u45 45) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1955,Z6634,Z1955,Z1955⟩,⟨(R u120 Z2898 120),(R (R Z7693 u30 30) u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4334 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u56 56),(R (R Z5524 u45 45) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2123 121),(R Z6933 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z580 68),Z4708,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,Z5856,Z1476,Z1476⟩,⟨(R Z2290 u112 112),(R Z7193 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3386⟩,⟨⟨(R u1 Z814 1),(R (R Z5013 u45 45) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z6330 u16 16),Z1706,Z1706⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3686⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,⟨Z1105,(R Z5356 u112 112),Z1105,Z1105⟩,⟨Z1975,(R (R Z6688 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u57 Z2928 57),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5655 u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,(R Z6978 u46 46),Z2178,Z2178⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4801 u78 78) u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1548 u96 96),(R (R Z6028 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3488⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨Z1787,Z6394,Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z5176 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z6482 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7579,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z264,(R Z4194 u91 91),Z264,Z264⟩,⟨Z1134,(R Z5430 u91 91),Z1134,Z1134⟩,⟨Z2020,(R Z6785 u16 16),Z2020,Z2020⟩,⟨(R u57 Z2952 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z482,Z4566,Z482,Z482⟩,⟨Z1337,(R (R Z5730 u45 45) u109 109),Z1337,Z1337⟩,⟨Z2223,(R Z7070 u16 16),Z2223,Z2223⟩,(R Z3237 u47 47)⟩,⟨⟨Z736,(R Z4858 u78 78),Z736,Z736⟩,⟨Z1570,(R Z6194 u30 30),Z1570,Z1570⟩,⟨Z2605,(R Z7366 u46 46),Z2605,Z2605⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z5247,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R (R Z6558 u30 30) u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7656 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z317,(R Z4254 u91 91),Z317,Z317⟩,⟨Z1172,(R Z5476 u91 91),Z1172,Z1172⟩,⟨(R u120 Z2062 120),(R (R Z6862 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z543 u91 91),(R (R Z4645 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1400 32),(R Z5797 u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2243,(R Z7141 u46 46),Z2243,Z2243⟩,Z3353⟩,⟨⟨Z752,(R (R Z4929 u45 45) u109 109),Z752,Z752⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z6282 u47 47),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2661,(R (R (R Z7422 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4052,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5296 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,(R (R Z6650 u64 64) u128 128),Z1962,Z1962⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7717 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1218 120),(R (R Z5543 u45 45) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2145,(R Z6939 u16 16),Z2145,Z2145⟩,(R u124 Z3093 124)⟩,⟨⟨(R u68 Z587 68),(R Z4756 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7200 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3415⟩,⟨⟨(R u65 Z845 65),(R (R Z5030 u45 45) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,(R (R Z6340 u16 16) u47 47),Z1736,Z1736⟩,⟨(R u53 Z2721 53),(R (R Z7464 u16 16) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4134,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1113,Z5381,Z1113,Z1113⟩,⟨Z1990,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1990,Z1990⟩,⟨(R u121 Z2932 121),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u30 30),(R (R Z5672 u45 45) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2184,(R Z6992 u30 30),Z2184,Z2184⟩,Z3158⟩,⟨⟨(R Z651 u109 109),(R (R Z4807 u78 78) u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6078,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7296 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨Z915,(R (R Z5130 u45 45) u109 109),Z915,Z915⟩,⟨Z1796,Z6406,Z1796,Z1796⟩,⟨(R u117 Z2745 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,Z5147,Z942,Z942⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z7518 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4154,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,(R (R Z5396 u45 45) u109 109),Z1119,Z1119⟩,⟨Z2004,(R (R Z6712 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z7788 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R (R Z5686 u45 45) u109 109),Z1317,Z1317⟩,⟨Z2189,(R (R Z7008 u64 64) u128 128),Z2189,Z2189⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z705,(R Z4825 u78 78),Z705,Z705⟩,⟨(R u32 Z1557 32),(R Z6110 u16 16),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7302 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z5200 u45 45) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z6522 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),Z7597,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4214,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1153,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1153,Z1153⟩,⟨Z2025,(R Z6796 u30 30),Z2025,Z2025⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z492 u78 78),Z4598,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1346,(R (R Z5762 u45 45) u109 109),Z1346,Z1346⟩,⟨Z2232,(R (R Z7078 u16 16) u46 46),Z2232,Z2232⟩,(R Z3260 u128 128)⟩,⟨⟨Z741,(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),Z741,Z741⟩,⟨Z1594,(R Z6222 u47 47),Z1594,Z1594⟩,⟨Z2613,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2613,Z2613⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3992 u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z5267,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,⟨(R u117 Z2846 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z328,Z4290,Z328,Z328⟩,⟨Z1179,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1179,Z1179⟩,⟨Z2083,(R Z6886 u16 16),Z2083,Z2083⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z554 4),Z4686,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R (R (R Z5822 u45 45) u109 109) u112 112),Z1447,Z1447⟩,⟨(R Z2266 u60 60),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3373⟩,⟨⟨Z757,(R Z4952 u91 91),Z757,Z757⟩,⟨(R u1 Z1674 1),(R Z6306 u16 16),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R (R Z7433 u16 16) u64 64) u128 128),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4090 u45 45) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1097 u30 30),(R (R (R Z5319 u45 45) u91 91) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,⟨(R u57 Z2914 57),(R (R Z7737 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4368 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5559 u45 45) u109 109) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,(R (R (R Z6945 u16 16) u64 64) u128 128),Z2164,Z2164⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z599,(R Z4767 u78 78),Z599,Z599⟩,⟨Z1498,(R Z5990 u30 30),Z1498,Z1498⟩,⟨Z2445,(R Z7248 u30 30),Z2445,Z2445⟩,Z3425⟩,⟨⟨Z877,(R (R Z5065 u45 45) u109 109),Z877,Z877⟩,⟨Z1760,Z6358,Z1760,Z1760⟩,⟨(R u53 Z2732 53),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),Z5156,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R (R Z7561 u46 46) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4160 u45 45) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,Z5411,Z1123,Z1123⟩,⟨Z2009,(R Z6749 u16 16),Z2009,Z2009⟩,⟨(R u121 Z2941 121),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R (R Z4524 u45 45) u109 109),Z440,Z440⟩,⟨Z1325,Z5719,Z1325,Z1325⟩,⟨(R Z2212 u47 47),(R (R Z7031 u46 46) u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3207 u128 128)⟩,⟨⟨Z722,(R Z4849 u78 78),Z722,Z722⟩,⟨(R u32 Z1561 32),Z6142,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2579,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2579,Z2579⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z5211 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z6536 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),(R (R Z7611 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z303,(R (R Z4224 u45 45) u109 109),Z303,Z303⟩,⟨Z1160,(R Z5464 u91 91),Z1160,Z1160⟩,⟨Z2029,(R Z6839 u30 30),Z2029,Z2029⟩,⟨(R u121 Z2977 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z515,(R (R (R Z4624 u45 45) u109 109) u112 112),Z515,Z515⟩,⟨Z1363,(R Z5768 u112 112),Z1363,Z1363⟩,⟨Z2236,(R (R Z7094 u64 64) u128 128),Z2236,Z2236⟩,Z3319⟩,⟨⟨Z745,(R (R (R Z4882 u45 45) u78 78) u109 109),Z745,Z745⟩,⟨(R (R Z1601 u91 91) u96 96),Z6242,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,(R Z7400 u16 16),Z2639,Z2639⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4016 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R Z5277 u45 45) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),(R (R Z6626 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2892 120),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z333,Z4310,Z333,Z333⟩,⟨Z1183,(R Z5498 u91 91),Z1183,Z1183⟩,⟨(R u121 Z2112 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z566 4),Z4702,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),(R (R Z5830 u45 45) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7189 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3382⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4978,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R Z6318 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),(R (R Z7444 u16 16) u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4104,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1102 u30 30),(R Z5333 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1972,(R Z6678 u47 47),Z1972,Z1972⟩,⟨(R u57 Z2921 57),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4392 u45 45) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R (R Z5565 u45 45) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,(R Z6968 u47 47),Z2173,Z2173⟩,Z3105⟩,⟨⟨Z637,(R (R (R Z4791 u45 45) u78 78) u109 109),Z637,Z637⟩,⟨Z1535,Z6010,Z1535,Z1535⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7262 u47 47),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3452⟩,⟨⟨Z895,Z5087,Z895,Z895⟩,⟨Z1764,Z6374,Z1764,Z1764⟩,⟨(R u117 Z2738 117),(R (R Z7479 u16 16) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z5166 u45 45) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z6466,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7575 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z249,Z4182,Z249,Z249⟩,⟨Z1127,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1127,Z1127⟩,⟨Z2014,(R Z6782 u16 16),Z2014,Z2014⟩,⟨(R u121 Z2945 121),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,Z4546,Z464,Z464⟩,⟨Z1331,(R (R (R Z5725 u45 45) u109 109) u112 112),Z1331,Z1331⟩,⟨Z2220,(R Z7038 u16 16),Z2220,Z2220⟩,(R Z3233 u64 64)⟩,⟨⟨Z733,(R Z4853 u78 78),Z733,Z733⟩,⟨Z1566,Z6170,Z1566,Z1566⟩,⟨Z2598,(R Z7353 u30 30),Z2598,Z2598⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5227 u45 45) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R (R Z6553 u30 30) u46 46),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z7643 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,Z4246,Z310,Z310⟩,⟨Z1164,(R Z5472 u91 91),Z1164,Z1164⟩,⟨(R Z2055 u56 56),(R Z6853 u47 47),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2981 121)⟩,⟨⟨Z532,(R (R Z4632 u45 45) u109 109),Z532,Z532⟩,⟨(R u32 Z1395 32),(R (R (R Z5789 u45 45) u109 109) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2240,(R Z7128 u30 30),Z2240,Z2240⟩,Z3341⟩,⟨⟨Z749,(R Z4903 u78 78),Z749,Z749⟩,⟨(R u32 Z1611 32),Z6266,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2658,(R Z7411 u16 16),Z2658,Z2658⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4032 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R Z5291 u45 45) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6638 u46 46),Z1957,Z1957⟩,⟨(R u120 Z2901 120),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4336 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1211,Z5533,Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R Z6935 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u68 Z581 68),Z4730,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,Z5868,Z1478,Z1478⟩,⟨Z2391,(R Z7195 u16 16),Z2391,Z2391⟩,Z3390⟩,⟨⟨(R u1 Z817 1),(R Z5014 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z6334 u16 16) u46 46),Z1712,Z1712⟩,⟨(R u124 Z2706 124),(R (R Z7457 u16 16) u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4122,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1107,(R (R Z5365 u45 45) u109 109),Z1107,Z1107⟩,⟨Z1976,(R (R Z6690 u46 46) u47 47),Z1976,Z1976⟩,⟨(R u57 Z2929 57),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u91 91),Z5658,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2180,(R Z6979 u47 47),Z2180,Z2180⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4802 u78 78) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6042 u16 16),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z7293 u16 16),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3489⟩,⟨⟨Z911,(R (R Z5107 u45 45) u109 109),Z911,Z911⟩,⟨Z1788,(R (R Z6398 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R (R (R (R Z7487 u16 16) u47 47) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z5177 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R (R Z6490 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2784 117),Z7580,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z270,(R Z4196 u91 91),Z270,Z270⟩,⟨Z1135,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1135,Z1135⟩,⟨Z2021,(R Z6787 u16 16),Z2021,Z2021⟩,⟨(R u57 Z2953 57),(R (R Z7837 u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4567,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1338,(R (R Z5731 u45 45) u109 109),Z1338,Z1338⟩,⟨Z2224,(R Z7071 u16 16),Z2224,Z2224⟩,Z3256⟩,⟨⟨Z737,(R (R (R Z4860 u45 45) u78 78) u109 109),Z737,Z737⟩,⟨Z1571,Z6198,Z1571,Z1571⟩,⟨Z2607,(R Z7367 u47 47),Z2607,Z2607⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5250 u45 45) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z6562 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7657 u47 47),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z321,Z4258,Z321,Z321⟩,⟨Z1175,(R (R (R (R Z5481 u45 45) u91 91) u109 109) u112 112),Z1175,Z1175⟩,⟨(R u120 Z2066 120),(R Z6874 u46 46),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z544 u91 91),(R (R Z4646 u45 45) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1418 u60 60),(R Z5800 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2247,(R Z7142 u47 47),Z2247,Z2247⟩,Z3355⟩,⟨⟨Z753,Z4936,Z753,Z753⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z6286,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2665,(R Z7423 u16 16),Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4054,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1070,(R Z5297 u112 112),Z1070,Z1070⟩,⟨Z1963,(R (R Z6652 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u120 Z2908 120),(R Z7723 u46 46),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4350 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),Z5549,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2151,(R Z6940 u16 16),Z2151,Z2151⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z589 68),(R Z4757 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5981,Z1487,Z1487⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z7201 u16 16) u64 64) u128 128),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3417⟩,⟨⟨(R u65 Z849 65),(R (R Z5031 u45 45) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z6342 u16 16),Z1743,Z1743⟩,⟨(R u53 Z2722 53),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4142,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,(R (R Z5382 u45 45) u109 109),Z1115,Z1115⟩,⟨Z1996,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1996,Z1996⟩,⟨(R u121 Z2933 121),(R Z7773 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4482 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1311 u30 30),(R (R (R Z5680 u45 45) u109 109) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2185,(R (R Z6997 u30 30) u46 46),Z2185,Z2185⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z657,(R (R Z4811 u78 78) u91 91),Z657,Z657⟩,⟨Z1553,(R Z6090 u47 47),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7297 u16 16) u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨Z916,(R Z5131 u112 112),Z916,Z916⟩,⟨Z1802,(R Z6410 u30 30),Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R Z7508 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z944,(R (R Z5149 u45 45) u109 109),Z944,Z944⟩,⟨Z1816,(R Z6434 u46 46),Z1816,Z1816⟩,⟨(R u117 Z2752 117),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4157 u45 45) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1120,(R Z5398 u112 112),Z1120,Z1120⟩,⟨Z2005,(R Z6716 u16 16),Z2005,Z2005⟩,⟨(R u121 Z2938 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4512,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,Z5701,Z1319,Z1319⟩,⟨Z2193,(R (R Z7015 u64 64) u128 128),Z2193,Z2193⟩,Z3204⟩,⟨⟨Z716,(R (R (R Z4841 u45 45) u78 78) u109 109),Z716,Z716⟩,⟨(R u32 Z1558 32),Z6118,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2560,(R (R Z7303 u16 16) u46 46),Z2560,Z2560⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z5201 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R (R Z6530 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R Z7601 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨Z1156,(R Z5459 u91 91),Z1156,Z1156⟩,⟨Z2026,(R Z6825 u46 46),Z2026,Z2026⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨Z1347,(R (R Z5763 u45 45) u109 109),Z1347,Z1347⟩,⟨Z2233,(R (R Z7079 u16 16) u47 47),Z2233,Z2233⟩,(R Z3261 u128 128)⟩,⟨⟨Z742,(R (R (R Z4877 u45 45) u78 78) u109 109),Z742,Z742⟩,⟨Z1595,(R (R Z6232 u64 64) u128 128),Z1595,Z1595⟩,⟨Z2623,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2623,Z2623⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5269 u45 45) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,(R Z6588 u46 46),Z1931,Z1931⟩,⟨(R u117 Z2847 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z329,Z4291,Z329,Z329⟩,⟨Z1180,(R (R Z5488 u91 91) u112 112),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u4 Z555 4),Z4690,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1469 u30 30),(R (R Z5823 u45 45) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2267 u60 60),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3375⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4958 u45 45) u91 91) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z6310 u16 16) u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),(R (R Z7440 u16 16) u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4092 u45 45) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1098 u30 30),(R (R Z5320 u91 91) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,(R (R Z6670 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4374,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R Z5560 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R (R Z6958 u64 64) u128 128),Z2166,Z2166⟩,(R u124 Z3102 124)⟩,⟨⟨Z602,(R Z4773 u78 78),Z602,Z602⟩,⟨Z1499,Z5996,Z1499,Z1499⟩,⟨Z2446,(R (R Z7253 u30 30) u46 46),Z2446,Z2446⟩,Z3427⟩,⟨⟨Z882,(R Z5066 u112 112),Z882,Z882⟩,⟨Z1761,(R Z6362 u30 30),Z1761,Z1761⟩,⟨(R u53 Z2735 53),(R Z7474 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z5157 u45 45) u109 109),Z966,Z966⟩,⟨(R u4 Z1825 4),(R (R Z6448 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4166,Z225,Z225⟩,⟨Z1124,Z5417,Z1124,Z1124⟩,⟨Z2010,(R Z6764 u16 16),Z2010,Z2010⟩,⟨(R u121 Z2942 121),(R (R Z7796 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,Z4530,Z459,Z459⟩,⟨Z1326,Z5720,Z1326,Z1326⟩,⟨Z2216,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2216,Z2216⟩,Z3209⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4850 u78 78),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 Z1562 32),Z6146,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2581,(R Z7339 u46 46),Z2581,Z2581⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R Z6538 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),(R (R Z7627 u46 46) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4230,Z304,Z304⟩,⟨Z1161,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1161,Z1161⟩,⟨Z2030,(R (R Z6844 u30 30) u46 46),Z2030,Z2030⟩,(R u121 Z2978 121)⟩,⟨⟨Z517,(R (R Z4626 u45 45) u109 109),Z517,Z517⟩,⟨Z1364,(R Z5769 u112 112),Z1364,Z1364⟩,⟨Z2237,(R Z7114 u46 46),Z2237,Z2237⟩,Z3331⟩,⟨⟨Z746,(R Z4893 u78 78),Z746,Z746⟩,⟨(R (R Z1602 u91 91) u96 96),Z6250,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,(R (R Z7401 u16 16) u30 30),Z2645,Z2645⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z5278 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,(R (R Z6628 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u120 Z2895 120),(R (R Z7687 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z334,(R Z4314 u91 91),Z334,Z334⟩,⟨(R u32 Z1184 32),(R Z5502 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2117 121),(R Z6917 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z574 68),Z4704,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,(R (R Z5831 u45 45) u109 109),Z1474,Z1474⟩,⟨(R u124 Z2282 124),(R Z7191 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3384⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4994 u45 45) u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1700 65),(R Z6322 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2700 124),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4116,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,Z5339,Z1103,Z1103⟩,⟨Z1973,Z6682,Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R (R Z7759 u30 30) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z5570 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,(R (R Z6970 u64 64) u128 128),Z2175,Z2175⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z639,(R Z4798 u78 78),Z639,Z639⟩,⟨Z1544,(R Z6018 u47 47),Z1544,Z1544⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R Z7287 u46 46) u47 47),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3456⟩,⟨⟨Z899,(R (R (R Z5094 u45 45) u91 91) u109 109),Z899,Z899⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5170 u45 45) u109 109),Z970,Z970⟩,⟨(R u4 Z1833 4),Z6470,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7577 u64 64) u128 128),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z250,Z4186,Z250,Z250⟩,⟨Z1128,(R (R Z5424 u91 91) u112 112),Z1128,Z1128⟩,⟨Z2016,(R (R Z6783 u16 16) u30 30),Z2016,Z2016⟩,⟨Z2946,(R (R Z7827 u46 46) u47 47),Z2946,Z2946⟩⟩,⟨⟨Z466,(R (R Z4558 u45 45) u109 109),Z466,Z466⟩,⟨Z1335,(R (R Z5726 u45 45) u109 109),Z1335,Z1335⟩,⟨Z2221,(R Z7053 u16 16),Z2221,Z2221⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z734,(R Z4854 u78 78),Z734,Z734⟩,⟨Z1568,(R Z6174 u16 16),Z1568,Z1568⟩,⟨Z2599,(R (R Z7358 u30 30) u46 46),Z2599,Z2599⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3974 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5228 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R (R Z6554 u30 30) u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7648 u30 30) u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z315,Z4250,Z315,Z315⟩,⟨Z1165,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1165,Z1165⟩,⟨(R u120 Z2059 120),(R (R Z6855 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z540 u91 91),(R (R Z4642 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1396,(R (R Z5794 u45 45) u109 109),Z1396,Z1396⟩,⟨Z2241,(R (R Z7133 u30 30) u46 46),Z2241,Z2241⟩,Z3351⟩,⟨⟨Z750,(R (R Z4913 u45 45) u109 109),Z750,Z750⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z6270,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2659,(R Z7412 u16 16),Z2659,Z2659⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4042 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R Z5292 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,(R Z6642 u47 47),Z1959,Z1959⟩,⟨(R u120 Z2904 120),(R Z7701 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1212 120),(R (R Z5534 u45 45) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2131 u109 109),(R (R Z6936 u16 16) u30 30),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z583 68),Z4732,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,Z5966,Z1479,Z1479⟩,⟨(R (R Z2395 u109 109) u112 112),(R (R Z7198 u16 16) u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3412⟩,⟨⟨(R u65 Z840 65),(R (R Z5021 u45 45) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z6336 u16 16) u46 46),Z1729,Z1729⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z7458 u16 16) u47 47),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4126,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R (R Z5374 u45 45) u109 109),Z1108,Z1108⟩,⟨Z1977,(R (R Z6692 u46 46) u47 47),Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5662,Z1288,Z1288⟩,⟨Z2181,(R (R Z6981 u64 64) u128 128),Z2181,Z2181⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4803 u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6058,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z7294 u16 16),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3496⟩,⟨⟨Z913,(R Z5108 u112 112),Z913,Z913⟩,⟨Z1789,(R (R Z6400 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u117 Z2743 117),Z7490,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z5182,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R (R Z6492 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2785 117),Z7586,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4198,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z5447 u91 91) u112 112),Z1137,Z1137⟩,⟨Z2022,(R (R Z6789 u16 16) u46 46),Z2022,Z2022⟩,⟨(R u57 Z2954 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4582,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1339,Z5752,Z1339,Z1339⟩,⟨Z2226,(R (R Z7072 u16 16) u30 30),Z2226,Z2226⟩,Z3257⟩,⟨⟨Z738,(R Z4867 u78 78),Z738,Z738⟩,⟨Z1572,Z6206,Z1572,Z1572⟩,⟨Z2608,(R Z7373 u46 46),Z2608,Z2608⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5260 u45 45) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z322,Z4266,Z322,Z322⟩,⟨Z1176,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1176,Z1176⟩,⟨(R u120 Z2068 120),(R (R Z6878 u46 46) u47 47),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z545 u91 91),(R (R Z4647 u45 45) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u124 Z1435 124),(R (R (R Z5817 u45 45) u109 109) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2249,(R Z7148 u46 46),Z2249,Z2249⟩,Z3357⟩,⟨⟨Z754,Z4938,Z754,Z754⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z6294 u16 16),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2666,(R (R Z7430 u16 16) u46 46),Z2666,Z2666⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4060,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,Z5312,Z1076,Z1076⟩,⟨Z1965,Z6654,Z1965,Z1965⟩,⟨(R (R u120 Z2909 120) u128 128),(R (R Z7727 u46 46) u47 47),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),Z5550,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2157 u46 46),(R (R Z6942 u16 16) u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4760 u45 45) u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,Z5982,Z1495,Z1495⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z7217 u30 30),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3420⟩,⟨⟨(R u65 Z851 65),(R (R Z5034 u45 45) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R (R (R Z6346 u16 16) u64 64) u128 128),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z7468 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4146,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,(R (R (R Z5390 u45 45) u109 109) u112 112),Z1116,Z1116⟩,⟨(R Z1998 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2934 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u30 30),(R (R Z5681 u45 45) u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2186,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2186,Z2186⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4812 u78 78) u91 91),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1554 32),(R (R Z6098 u64 64) u128 128),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7298 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨Z917,Z5137,Z917,Z917⟩,⟨Z1808,Z6414,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R Z5150 u112 112),Z950,Z950⟩,⟨Z1817,(R Z6438 u47 47),Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4158 u45 45) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R Z5401 u112 112),Z1121,Z1121⟩,⟨Z2007,(R Z6727 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2939 121),(R (R Z7791 u46 46) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4520,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,Z5708,Z1320,Z1320⟩,⟨Z2198,(R (R Z7021 u64 64) u128 128),Z2198,Z2198⟩,(R Z3205 u128 128)⟩,⟨⟨Z717,(R Z4843 u78 78),Z717,Z717⟩,⟨(R u32 Z1559 32),Z6134,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2575,(R (R Z7304 u16 16) u47 47),Z2575,Z2575⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z5207,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R (R Z6532 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,(R Z7602 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z301,Z4220,Z301,Z301⟩,⟨Z1157,(R Z5462 u91 91),Z1157,Z1157⟩,⟨Z2027,(R (R Z6828 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7849 u46 46) u47 47),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨Z1349,(R (R Z5766 u45 45) u109 109),Z1349,Z1349⟩,⟨Z2234,(R (R (R Z7081 u16 16) u64 64) u128 128),Z2234,Z2234⟩,Z3263⟩,⟨⟨Z743,(R (R (R Z4878 u45 45) u78 78) u109 109),Z743,Z743⟩,⟨Z1599,(R Z6234 u16 16),Z1599,Z1599⟩,⟨Z2634,(R Z7398 u16 16),Z2634,Z2634⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z5275,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z6594,Z1937,Z1937⟩,⟨(R u117 Z2848 117),(R (R Z7682 u46 46) u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨Z1181,(R (R Z5489 u91 91) u112 112),Z1181,Z1181⟩,⟨(R u57 Z2097 57),(R Z6902 u16 16),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z560 4),Z4691,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1470 u30 30),(R (R Z5826 u45 45) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 Z2271 124),(R Z7173 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3376⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4965 u91 91),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1692 65),(R (R Z6312 u16 16) u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2694 124),(R Z7442 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4100,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1100 u30 30),(R Z5326 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1970,(R (R Z6672 u64 64) u128 128),Z1970,Z1970⟩,⟨(R u57 Z2918 57),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4382,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R (R Z5561 u45 45) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,(R Z6961 u30 30),Z2167,Z2167⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z605,(R (R (R Z4776 u45 45) u78 78) u109 109),Z605,Z605⟩,⟨Z1531,Z6002,Z1531,Z1531⟩,⟨Z2447,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2447,Z2447⟩,Z3428⟩,⟨⟨Z885,(R (R Z5080 u45 45) u109 109),Z885,Z885⟩,⟨Z1762,Z6366,Z1762,Z1762⟩,⟨(R u53 Z2736 53),(R (R Z7475 u16 16) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z5158 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z6450,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),(R Z7568 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4170,Z228,Z228⟩,⟨Z1125,(R Z5421 u91 91),Z1125,Z1125⟩,⟨Z2012,(R Z6780 u16 16),Z2012,Z2012⟩,⟨(R u121 Z2943 121),(R (R Z7812 u46 46) u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,Z4532,Z461,Z461⟩,⟨Z1328,Z5723,Z1328,Z1328⟩,⟨Z2217,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2217,Z2217⟩,Z3211⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R (R Z4851 u45 45) u78 78) u109 109),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u32 Z1563 32),(R Z6158 u47 47),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2582,(R (R Z7342 u64 64) u128 128),Z2582,Z2582⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R Z6542 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),(R Z7639 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z306,Z4234,Z306,Z306⟩,⟨Z1162,(R (R Z5466 u91 91) u112 112),Z1162,Z1162⟩,⟨Z2032,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2979 121)⟩,⟨⟨Z523,(R (R Z4628 u45 45) u109 109),Z523,Z523⟩,⟨Z1367,(R Z5773 u112 112),Z1367,Z1367⟩,⟨Z2238,(R (R Z7117 u64 64) u128 128),Z2238,Z2238⟩,Z3337⟩,⟨⟨Z747,(R Z4896 u78 78),Z747,Z747⟩,⟨(R Z1603 u96 96),Z6258,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2646,(R (R Z7407 u16 16) u46 46),Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5285 u45 45) u109 109) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z6630,Z1954,Z1954⟩,⟨(R u120 Z2897 120),(R Z7688 u30 30),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4330 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),(R Z5508 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2119 121),(R Z6932 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z577 68),Z4706,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1475,(R (R Z5837 u45 45) u109 109),Z1475,Z1475⟩,⟨(R u124 Z2284 124),(R (R Z7192 u16 16) u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3385⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5004 u45 45) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),(R Z6326 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2701 124),(R (R (R Z7450 u16 16) u30 30) u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4118,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1104,(R (R Z5355 u45 45) u109 109),Z1104,Z1104⟩,⟨Z1974,(R (R Z6686 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u57 Z2927 57),(R (R Z7760 u30 30) u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z387,Z4402,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5571 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z6972 u30 30),Z2177,Z2177⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z646 u78 78),(R (R Z4799 u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6026 u64 64) u128 128),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3465⟩,⟨⟨Z901,(R (R Z5095 u91 91) u112 112),Z901,Z901⟩,⟨Z1782,(R Z6390 u47 47),Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R (R (R Z7483 u16 16) u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5171 u45 45) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6474,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7578 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z251,Z4190,Z251,Z251⟩,⟨Z1129,(R Z5429 u91 91),Z1129,Z1129⟩,⟨Z2018,(R Z6784 u16 16),Z2018,Z2018⟩,⟨(R u57 Z2951 57),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z476,(R (R Z4560 u45 45) u109 109),Z476,Z476⟩,⟨Z1336,(R (R Z5727 u45 45) u109 109),Z1336,Z1336⟩,⟨Z2222,(R Z7069 u16 16),Z2222,Z2222⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z735,(R Z4857 u78 78),Z735,Z735⟩,⟨Z1569,Z6186,Z1569,Z1569⟩,⟨Z2602,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2602,Z2602⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z5234,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R (R Z6556 u30 30) u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z316,Z4252,Z316,Z316⟩,⟨Z1169,(R (R Z5474 u91 91) u112 112),Z1169,Z1169⟩,⟨Z2060,(R Z6859 u46 46),Z2060,Z2060⟩,Z2999⟩,⟨⟨Z541,(R (R Z4644 u45 45) u109 109),Z541,Z541⟩,⟨(R u32 Z1399 32),(R (R Z5795 u45 45) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2242,(R (R (R Z7136 u30 30) u64 64) u128 128),Z2242,Z2242⟩,Z3352⟩,⟨⟨Z751,Z4919,Z751,Z751⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6274,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2660,(R (R Z7419 u16 16) u46 46),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4050,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z5293 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6646,Z1961,Z1961⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7702 u47 47),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4340 u45 45) u91 91) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1215 120),Z5541,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2136,(R Z6937 u16 16),Z2136,Z2136⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,(R Z5970 u16 16),Z1481,Z1481⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z7199 u16 16) u47 47),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3413⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5029 u45 45) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z6338 u16 16) u47 47),Z1734,Z1734⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4130 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1110,(R Z5375 u112 112),Z1110,Z1110⟩,⟨Z1984,(R Z6694 u46 46),Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5664 u45 45) u109 109),Z1302,Z1302⟩,⟨Z2183,(R (R Z6991 u64 64) u128 128),Z2183,Z2183⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1551 u78 78),Z6066,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7295 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3501⟩,⟨⟨Z914,Z5127,Z914,Z914⟩,⟨Z1790,Z6402,Z1790,Z1790⟩,⟨(R u117 Z2744 117),Z7492,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z5186,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z6494 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2786 117),(R Z7588 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4206,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R Z5453 u91 91),Z1146,Z1146⟩,⟨Z2023,(R (R Z6790 u16 16) u47 47),Z2023,Z2023⟩,⟨(R u57 Z2955 57),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z490,Z4588,Z490,Z490⟩,⟨Z1340,(R (R Z5753 u45 45) u109 109),Z1340,Z1340⟩,⟨Z2228,(R Z7073 u16 16),Z2228,Z2228⟩,(R Z3258 u128 128)⟩,⟨⟨Z739,(R (R (R Z4868 u45 45) u78 78) u109 109),Z739,Z739⟩,⟨Z1573,Z6210,Z1573,Z1573⟩,⟨Z2609,(R Z7388 u46 46),Z2609,Z2609⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z323,Z4274,Z323,Z323⟩,⟨Z1177,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1177,Z1177⟩,⟨(R u120 Z2072 120),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3013 57)⟩,⟨⟨Z546,(R (R Z4648 u45 45) u109 109),Z546,Z546⟩,⟨(R u124 Z1436 124),(R (R (R Z5818 u45 45) u109 109) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2255,(R Z7163 u46 46),Z2255,Z2255⟩,Z3359⟩,⟨⟨Z755,(R (R Z4944 u45 45) u109 109),Z755,Z755⟩,⟨Z1659,(R Z6298 u16 16),Z1659,Z1659⟩,⟨Z2670,(R (R Z7431 u16 16) u47 47),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4064 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1077,(R Z5315 u91 91),Z1077,Z1077⟩,⟨Z1966,(R Z6658 u46 46),Z1966,Z1966⟩,⟨(R (R u120 Z2910 120) u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4362 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z5551 u45 45) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),(R (R Z6943 u16 16) u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4763 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z5983,Z1496,Z1496⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z7237 u64 64) u128 128),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3422⟩,⟨⟨Z859,(R (R Z5035 u45 45) u109 109),Z859,Z859⟩,⟨Z1749,(R (R (R Z6348 u16 16) u64 64) u128 128),Z1749,Z1749⟩,⟨(R u53 Z2726 53),(R Z7469 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4150,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1117,(R (R Z5391 u45 45) u109 109),Z1117,Z1117⟩,⟨(R Z2001 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2935 121),(R Z7779 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,(R (R Z5682 u45 45) u109 109),Z1315,Z1315⟩,⟨Z2187,(R Z7005 u46 46),Z2187,Z2187⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4815 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1555 32),(R (R Z6100 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7299 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3528⟩,⟨⟨Z935,(R (R Z5140 u45 45) u109 109),Z935,Z935⟩,⟨Z1813,Z6422,Z1813,Z1813⟩,⟨(R u117 Z2749 117),Z7514,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29781 ok29781)
