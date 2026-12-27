import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14227767324) (lf 90117) (lf 90117)) (node (lf 127554691580068) (lf 1022424876948422668) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002018649834291348) (lf 1044919785877618708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277079)) (node (node (lf 11476787339) (lf 119858310889516) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530148) (lf 124805575999524) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1859683) (lf 127558114000918) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 9371981916323250487348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926090784102505085681668) (lf 7231763265011608305676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523751535) (lf 1044942876695887908) (lf 8523751535) (lf 8523751535)) (lf 1135001673023848492)) (node (node (lf 2214846487) (lf 16107044942) (lf 2214846487) (lf 2214846487)) (node (lf 8707854109071898132620) (lf 1044953870201716748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147495) (lf 14228168788))) (node (node (node (lf 1597579) (lf 95668115193886) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 124804502126612) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1108004270019068102) (lf 7674593213570546450452) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359023)) (node (node (lf 1171471) (lf 8855355985369596788782) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 124809335062566) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076870068535266394278) (lf 990900780007997466) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441009)) (node (node (lf 7895918115861830975622) (lf 17046683702) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1035945575395639430) (lf 675616912067182604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171696) (lf 15569715248) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1144009971790233646)) (node (node (lf 10671571086) (lf 1135023662652227668) (lf 10671571086) (lf 10671571086)) (node (lf 132505178579145) (lf 7305586271203111387150) (lf 132505178579145) (lf 132505178579145)) (lf 1007707) (lf 16107217008))) (node (node (node (lf 581639) (lf 9371909846634584522782) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1022408384944848918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311374549144) (lf 7674737328758622568468) (lf 119311374549144) (lf 119311374549144)) (lf 3178809)) (node (node (lf 5435957263) (lf 131953073193006) (lf 5435957263) (lf 5435957263)) (node (lf 1532077) (lf 124807723647038) (lf 1532077) (lf 1532077)) (node (lf 614443) (lf 14764343328) (lf 614443) (lf 614443)) (lf 3219847)) (node (node (lf 14563877015) (lf 9298140900131284402234) (lf 14563877015) (lf 14563877015)) (node (lf 15638143177) (lf 76969572302860) (lf 15638143177) (lf 15638143177)) (node (lf 2023669) (lf 120960775290936) (lf 2023669) (lf 2023669)) (lf 102263507337270)) (node (node (lf 55528357404707) (lf 138553095848026) (lf 55528357404707) (lf 55528357404707)) (node (lf 14430150867) (lf 7305658328797149446158) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902529086) (lf 1144040758250029158))) (node (node (node (lf 1646725) (lf 95669054717996) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 124805575901216) (lf 1466419) (lf 1466419)) (node (lf 139103053717709) (lf 120956345647126) (lf 139103053717709) (lf 139103053717709)) (lf 3342661)) (node (node (lf 1812127763) (lf 9371783757939645825076) (lf 1812127763) (lf 1812127763)) (node (lf 69823216672799) (lf 120960238510160) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224444023323630321834) (lf 120959567183904) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 98964972404764)) (node (node (lf 837756402512576650) (lf 13691027532) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12249124496039062568972) (lf 936825693676175372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 1044953874765119568) (lf 2007157) (lf 2007157)) (lf 12483338298)) (node (node (lf 127005338443943) (lf 17046683768) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311307530437) (lf 1044943974731137038) (lf 119311307530437) (lf 119311307530437)) (lf 3227913) (lf 1144001175226662940)))) (node (node (node (node (lf 286739) (lf 15435874332) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 124809334849548) (lf 3959808043) (lf 3959808043)) (node (lf 5973401671) (lf 81368021467156) (lf 5973401671) (lf 5973401671)) (lf 3211553)) (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 936838889090973732) (lf 12148170901) (lf 12148170901)) (node (lf 1859779) (lf 84666556350490) (lf 1859779) (lf 1859779)) (lf 3457381)) (node (node (lf 954846693886673028) (lf 1080966172666970166) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 918844288368394372) (lf 990869992742436876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927759) (lf 936839987327270950) (lf 7449927759) (lf 7449927759)) (lf 918829990421299246)) (node (node (lf 34636696870935) (lf 126451891093582) (lf 34636696870935) (lf 34636696870935)) (node (lf 5436465223) (lf 6051198666989325418510) (lf 5436465223) (lf 5436465223)) (lf 8523800631) (lf 116557159006292))) (node (node (node (lf 7158066364012550996100) (lf 918821190502891550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 137998641790996) (lf 11611185293) (lf 11611185293)) (node (lf 1108004270018969750) (lf 120956211560468) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178801)) (node (node (lf 81605370723245044590043142) (lf 1135002771931119662) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1531963) (lf 114355853721648) (lf 1531963) (lf 1531963)) (node (lf 131957033582760) (lf 127558114033690) (lf 131957033582760) (lf 131957033582760)) (lf 3359091)) (node (node (lf 1253401) (lf 1144040757645852726) (lf 1253401) (lf 1253401)) (node (lf 5973286983) (lf 1044917586317459468) (lf 5973286983) (lf 5973286983)) (node (lf 16175177961) (lf 120959432949808) (lf 16175177961) (lf 16175177961)) (lf 918833288956182580)) (node (node (lf 10625473221738958618640) (lf 119861129461846) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1080978823225868432) (lf 1044919785474965518) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056411) (lf 1106040))) (node (node (node (lf 1630343) (lf 126454441230366) (lf 1630343) (lf 1630343)) (node (lf 130853629149350) (lf 1022425977131155478) (lf 130853629149350) (lf 130853629149350)) (node (lf 12765696388194831515674) (lf 990910675210141716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3359035)) (node (node (lf 3288604689) (lf 1080959575597547566) (lf 3288604689) (lf 3288604689)) (node (lf 2072757) (lf 15570067518) (lf 2072757) (lf 2072757)) (node (lf 2056429) (lf 118753161838624) (lf 2056429) (lf 2056429)) (lf 3441021)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (node (lf 5302214723) (lf 120955674558476) (lf 5302214723) (lf 5302214723)) (node (lf 2007219) (lf 127557308121150) (lf 2007219) (lf 2007219)) (lf 1105974)) (node (node (lf 88255274414891845003001860) (lf 16107044964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698602707) (lf 936826793187737614) (lf 14698602707) (lf 14698602707)) (lf 2089201) (lf 139647037456504))) (node (node (node (lf 1384601) (lf 7822230229749414133804) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 15234170912) (lf 3959840803) (lf 3959840803)) (node (lf 138553297895628) (lf 82467533226006) (lf 138553297895628) (lf 138553297895628)) (lf 3457357)) (node (node (lf 14161191059) (lf 1080962874132250676) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070564040734) (lf 127557308276816) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7584194605) (lf 127557308121120) (lf 7584194605) (lf 7584194605)) (lf 10604306462)) (node (node (lf 981886983751221386) (lf 138552156323916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 112713566560397) (lf 120955674804236) (lf 112713566560397) (lf 112713566560397)) (lf 8121131061) (lf 1080966174076698682)) (node (node (lf 1035923583082487942) (lf 124805710831654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510599237781) (lf 675621310113693716) (lf 121510599237781) (lf 121510599237781)) (lf 3195149) (lf 95661135872028)))) (node (node (node (node (lf 1204357) (lf 17046683676) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 1022408384407977998) (lf 11611234443) (lf 11611234443)) (node (lf 5839052823) (lf 127553281196052) (lf 5839052823) (lf 5839052823)) (lf 3195173)) (node (node (lf 81000833945388945089052676) (lf 98967723868206) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638441930791) (lf 127558583877668) (lf 34638441930791) (lf 34638441930791)) (node (lf 107598678076771388835266596) (lf 972862187813208090) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539303)) (node (node (lf 47832447049751) (lf 116554944118838) (lf 47832447049751) (lf 47832447049751)) (node (lf 56630151028807) (lf 666609713886167052) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449731119) (lf 936839987327336486) (lf 7449731119) (lf 7449731119)) (lf 11677319173)) (node (node (lf 34636696838159) (lf 14227898452) (lf 34636696838159) (lf 34636696838159)) (node (lf 1712209) (lf 7969660050658608447502) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 14362001415))) (node (node (node (lf 565253) (lf 112160789856286) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 1022425976996937748) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 972858889278521364) (lf 66526426865737) (lf 66526426865737)) (lf 3309873)) (node (node (lf 711647915559436422) (lf 8855392014166615818286) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11585104751532957909018) (lf 16846127152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131957033337000) (lf 120957285204000) (lf 131957033337000) (lf 131957033337000)) (lf 3252619)) (node (node (lf 5972893719) (lf 12482887738) (lf 5972893719) (lf 5972893719)) (node (lf 13490512069) (lf 693631312187310092) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 127557308121136) (lf 974965) (lf 974965)) (lf 12080685108)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 1728595) (lf 78069083930638) (lf 1728595) (lf 1728595)) (lf 1711436586065756268) (lf 17046741118))) (node (node (node (lf 79791760605869320014184452) (lf 139648580960286) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071952929991475342) (lf 127558583762966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126020867820241098) (lf 693636810148102166) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522875)) (node (node (lf 14026940559) (lf 9298194936729743179822) (lf 14026940559) (lf 14026940559)) (node (lf 34638576148527) (lf 1022435875822960708) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056431) (lf 118753161887776) (lf 2056431) (lf 2056431)) (lf 3359103)) (node (node (lf 50031738740763) (lf 1080966172667314234) (lf 50031738740763) (lf 50031738740763)) (node (lf 14698520779) (lf 7674584201973245181964) (lf 14698520779) (lf 14698520779)) (node (lf 2023603) (lf 990900782826569796) (lf 2023603) (lf 2023603)) (lf 138547391594550)) (node (node (lf 810742502000967812) (lf 131956831289446) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14698569875) (lf 936826793187852302) (lf 14698569875) (lf 14698569875)) (lf 3195139) (lf 86866653331484))) (node (node (node (lf 1138699) (lf 9371756731943835041836) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 124807857881120) (lf 12148170899) (lf 12148170899)) (node (lf 8523571279) (lf 936831191234314262) (lf 8523571279) (lf 8523571279)) (lf 3227993)) (node (node (lf 12013756563) (lf 9371909858729212428340) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 124809335472216) (lf 13624713411) (lf 13624713411)) (node (lf 8389501005) (lf 936838887815643172) (lf 8389501005) (lf 8389501005)) (lf 837764097616855084)) (node (node (lf 18143888187405) (lf 14362001486) (lf 18143888187405) (lf 18143888187405)) (node (lf 121510062301325) (lf 7674737324360576057356) (lf 121510062301325) (lf 121510062301325)) (lf 7852564565) (lf 112159112331340)) (node (node (lf 3288670247) (lf 1130485979237498892) (lf 3288670247) (lf 3288670247)) (node (lf 134705007206597) (lf 693635708623208468) (lf 134705007206597) (lf 134705007206597)) (lf 3244303) (lf 5234933788)))) (node (node (node (node (lf 1204359) (lf 9371720695450234617886) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 1022424877082640398) (lf 12550758563) (lf 12550758563)) (node (lf 119311441649815) (lf 7674584206371291693076) (lf 119311441649815) (lf 119311441649815)) (lf 3260711)) (node (node (lf 774698310208405636) (lf 1080959575597170734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855654) (lf 1022424878693253158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135805324288199) (lf 84666556481562) (lf 135805324288199) (lf 135805324288199)) (lf 3539307)) (node (node (lf 118207768879251) (lf 15435874358) (lf 118207768879251) (lf 118207768879251)) (node (lf 963880284776317062) (lf 7674512144379207122956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 1044942876830105638) (lf 16040911023) (lf 16040911023)) (lf 1035923580733145134)) (node (node (lf 87421577519247) (lf 138552693194836) (lf 87421577519247) (lf 87421577519247)) (node (lf 62127843434513) (lf 675618011578810382) (lf 62127843434513) (lf 62127843434513)) (lf 1693419988264583224) (lf 819205))) (node (node (node (lf 1613957) (lf 1134993975838097438) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 138003474448404) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441764553) (lf 120956211675156) (lf 119311441764553) (lf 119311441764553)) (lf 3522869)) (node (node (lf 1187857) (lf 119858445107246) (lf 1187857) (lf 1187857)) (node (lf 12550824091) (lf 124808529051704) (lf 12550824091) (lf 12550824091)) (node (lf 909411) (lf 127554489204768) (lf 909411) (lf 909411)) (lf 3449251)) (node (node (lf 3825475609) (lf 8855392020763685584954) (lf 3825475609) (lf 3825475609)) (node (lf 14027399365) (lf 990876589812301836) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 120959432949816) (lf 811091) (lf 811091)) (lf 98964972961844)) (node (node (lf 11476983971) (lf 14630551642) (lf 11476983971) (lf 11476983971)) (node (lf 5704933395) (lf 972855590743441422) (lf 5704933395) (lf 5704933395)) (lf 2072821) (lf 138547391594596))) (node (node (node (lf 1646727) (lf 1144001175227236382) (lf 1646727) (lf 1646727)) (node (lf 91882494582086001678942224) (lf 137999044558874) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1126020317460381850) (lf 82466593570838) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309887)) (node (node (lf 1543675923) (lf 1144009971320422446) (lf 1543675923) (lf 1543675923)) (node (lf 69823216705583) (lf 1022435875957178438) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859755) (lf 972885277557686304) (lf 1859755) (lf 1859755)) (lf 3473791)) (node (node (lf 120407194820747) (lf 1144016568390189114) (lf 120407194820747) (lf 120407194820747)) (node (lf 1679437) (lf 990883186882166796) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 127558114377796) (lf 1859795) (lf 1859795)) (lf 102263507501114)) (node (node (lf 56628540137507) (lf 16107110512) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734814781461) (lf 7674728318260832927758) (lf 46734814781461) (lf 46734814781461)) (lf 3547567) (lf 86868129726492))) (node (node (node (lf 10403029131) (lf 112161729380396) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 15235514400) (lf 1482805) (lf 1482805)) (node (lf 5839118367) (lf 127553415659542) (lf 5839118367) (lf 5839118367)) (lf 3473755)) (node (node (lf 29139004497941) (lf 131953475846196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 639588115048153100) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 127554355134500) (lf 16175177901) (lf 16175177901)) (lf 981879285692973100)) (node (node (lf 18144022454287) (lf 14630469710) (lf 18144022454287) (lf 18144022454287)) (node (lf 130306960629901) (lf 7969930265536739541004) (lf 130306960629901) (lf 130306960629901)) (lf 16443416757) (lf 131950321729614)) (node (node (lf 3825606697) (lf 124803965386764) (lf 3825606697) (lf 3825606697)) (node (lf 8117540287063797563540) (lf 693635710636474388) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293461) (lf 139646432886812))))) (node (node (node (node (node (lf 155655) (lf 14362001436) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1022425976460066828) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 747678904554356756) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 13624270987) (lf 126455380754476) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530132) (lf 124805576065060) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 827491) (lf 747682203089240090) (lf 827491) (lf 827491)) (lf 3375461)) (node (node (lf 83418980840616371656237060) (lf 9372026952319524274228) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 117111747289283) (lf 7305550241306580729868) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211023) (lf 990906278237306916) (lf 7584211023) (lf 7584211023)) (lf 810743599364210734)) (node (node (lf 34636831121423) (lf 983118) (lf 34636831121423) (lf 34636831121423)) (node (lf 8707854107422429315212) (lf 127558113918988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147479) (lf 14227767303))) (node (node (node (lf 1335443) (lf 9371729702649489375262) (lf 1335443) (lf 1335443)) (node (lf 11068532857727317475340) (lf 1022407285298987028) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 972895731106496662) (lf 990883187419037716) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440943)) (node (node (lf 43433863667727) (lf 11677581358) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136281) (lf 127558583894054) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870067985174806694) (lf 990906277566218266) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393)) (node (node (lf 963853893275631750) (lf 126450683117622) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1646665) (lf 6051207673089068548108) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510795824) (lf 118753161887792) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1144009971924451374)) (node (node (lf 10671538318) (lf 1144030862041186388) (lf 10671538318) (lf 10671538318)) (node (lf 132505178579089) (lf 7674521152677973508110) (lf 132505178579089) (lf 132505178579089)) (lf 1007675) (lf 983045))) (node (node (node (lf 1171591) (lf 119857371365406) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 124804636540950) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311240331416) (lf 1044943975133790228) (lf 119311240331416) (lf 119311240331416)) (lf 3211577)) (node (node (lf 2214731789) (lf 11677925422) (lf 2214731789) (lf 2214731789)) (node (lf 2072763) (lf 118753900298302) (lf 2072763) (lf 2072763)) (node (lf 109412288176133264657432618) (lf 15569649696) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375485)) (node (node (lf 14563877013) (lf 9371927876426256826426) (lf 14563877013) (lf 14563877013)) (node (lf 1663051) (lf 76969974956044) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 15571058744) (lf 2056437) (lf 2056437)) (lf 8926117942)) (node (node (lf 55528357437477) (lf 139652607492186) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 7969741115451901263886) (lf 14698586323) (lf 14698586323)) (lf 17114783983) (lf 1135039056419192944))) (node (node (node (lf 1253521) (lf 783720901215895596) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 124805710135328) (lf 3691421747) (lf 3691421747)) (node (lf 121510666338508) (lf 127553415413782) (lf 121510666338508) (lf 121510666338508)) (lf 3260743)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 69823216607263) (lf 124809335406672) (lf 69823216607263) (lf 69823216607263)) (node (lf 7584194661) (lf 127556636950560) (lf 7584194661) (lf 7584194661)) (lf 98965106622492)) (node (node (lf 981871590588432522) (lf 126457528238156) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 121510062301387) (lf 120955674755084) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389599349) (lf 127558114476112) (lf 8389599349) (lf 8389599349)) (lf 12482723847)) (node (node (lf 127005338427555) (lf 139654889193596) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311307530389) (lf 990906276760911886) (lf 119311307530389) (lf 119311307530389)) (lf 3260681) (lf 810742494416699420)))) (node (node (node (node (lf 548883) (lf 16107044892) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 138003474382860) (lf 11745468587) (lf 11745468587)) (node (lf 5973401623) (lf 936830091722489876) (lf 5973401623) (lf 5973401623)) (lf 3244321)) (node (node (lf 24740957921293) (lf 139649520484396) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148056213) (lf 1022431475628900388) (lf 12148056213) (lf 12148056213)) (node (lf 1859747) (lf 882790193923620890) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 954862087049461892) (lf 13690830902) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 954873085387358340) (lf 666609712812425228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927727) (lf 120957419520038) (lf 7449927727) (lf 7449927727)) (lf 95666437734446)) (node (node (lf 2080595991) (lf 139646433427534) (lf 2080595991) (lf 2080595991)) (node (lf 5436465167) (lf 6124985643284297842702) (lf 5436465167) (lf 5436465167)) (lf 7986798679) (lf 1144030862511161428))) (node (node (node (lf 106501) (lf 10603642910) (lf 106501) (lf 106501)) (node (lf 15906218149) (lf 124804502323220) (lf 15906218149) (lf 15906218149)) (node (lf 1108003719927611542) (lf 127553281327124) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211569)) (node (node (lf 96217938927759) (lf 116559910174766) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638576115755) (lf 124808529051696) (lf 34638576115755) (lf 34638576115755)) (node (lf 1080992019110232232) (lf 90163174998048) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391859)) (node (node (lf 1677910037) (lf 131949449314358) (lf 1677910037) (lf 1677910037)) (node (lf 5436416069) (lf 693631310576697356) (lf 5436416069) (lf 5436416069)) (node (lf 16175177937) (lf 120959567183920) (lf 16175177937) (lf 16175177937)) (lf 98964972617780)) (node (node (lf 1297054836638023696) (lf 9371927891819419615318) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 131955422757008) (lf 738668406630514702) (lf 131955422757008) (lf 131955422757008)) (lf 2056379) (lf 16912523388))) (node (node (node (lf 598033) (lf 131951999451166) (lf 598033) (lf 598033)) (node (lf 1071952929991475342) (lf 1022431474689376278) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439179) (lf 127558113984532) (lf 121510733439179) (lf 121510733439179)) (lf 3391803)) (node (node (lf 5436088337) (lf 1135002771931299886) (lf 5436088337) (lf 5436088337)) (node (lf 2072749) (lf 15571116094) (lf 2072749) (lf 2072749)) (node (lf 1941707) (lf 14764408864) (lf 1941707) (lf 1941707)) (lf 3473789)) (node (node (lf 50029859676187) (lf 12483231802) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107553867) (lf 127552744325132) (lf 6107553867) (lf 6107553867)) (node (lf 2056439) (lf 120960775290942) (lf 2056439) (lf 2056439)) (lf 8926298166)) (node (node (lf 6641602578041397330052) (lf 983140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430134467) (lf 120955808907278) (lf 14430134467) (lf 14430134467)) (lf 2072817) (lf 1144052852743716988))) (node (node (node (lf 1646745) (lf 8043591158634331406380) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 15234220064) (lf 3959840787) (lf 3959840787)) (node (lf 6107619407) (lf 936831191234248726) (lf 6107619407) (lf 6107619407)) (lf 3244369)) (node (node (lf 10403111059) (lf 1144013269854961716) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 127558584238160) (lf 1597507) (lf 1597507)) (node (lf 8389501029) (lf 120960775290912) (lf 8389501029) (lf 8389501029)) (lf 783720902088310828)) (node (node (lf 18143888236565) (lf 139651667968076) (lf 18143888236565) (lf 18143888236565)) (node (lf 121509793849485) (lf 127552744570892) (lf 121509793849485) (lf 121509793849485)) (lf 8389566565) (lf 1135009369605242938)) (node (node (lf 1035923583015338118) (lf 124807724097604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134704738771141) (lf 675621311724306452) (lf 134704738771141) (lf 134704738771141)) (lf 3260685) (lf 11677319196)))) (node (node (node (node (lf 1335429) (lf 139646433427484) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 124804099604494) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748167) (lf 738671705970737172) (lf 119311441748167) (lf 119311441748167)) (lf 3309861)) (node (node (lf 81000834017446539126980612) (lf 9371756733043346669614) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 124805710217254) (lf 34638441930775) (lf 34638441930775)) (node (lf 13208400242012121219142) (lf 120956614082586) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 14362001462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687948871) (lf 666609714423037964) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 127554489352230) (lf 16175194343) (lf 16175194343)) (lf 11678031918)) (node (node (lf 2080563215) (lf 126458065109076) (lf 2080563215) (lf 2080563215)) (node (lf 44535523156041) (lf 990873291411587086) (lf 44535523156041) (lf 44535523156041)) (lf 17114783959) (lf 14362402902))) (node (node (node (lf 1155205) (lf 10603839518) (lf 1155205) (lf 1155205)) (node (lf 34637904994347) (lf 1022431474555158548) (lf 34637904994347) (lf 34637904994347)) (node (lf 12691760790363645214744) (lf 120956211626004) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326257)) (node (node (lf 783705509597364358) (lf 9298113871936450363438) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11585104751532957843482) (lf 15571116080) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 909421) (lf 127554354970656) (lf 909421) (lf 909421)) (lf 3375481)) (node (node (lf 2214797333) (lf 1135009369000886330) (lf 2214797333) (lf 2214797333)) (node (lf 14027399367) (lf 693631312589963276) (lf 14027399367) (lf 14027399367)) (node (lf 958515) (lf 114354578505784) (lf 958515) (lf 958515)) (lf 12080021511)) (node (node (lf 11208532131) (lf 14362280022) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 78069486583822) (lf 5839167571) (lf 5839167571)) (lf 208915598884980) (lf 17046683655))) (node (node (node (lf 1187975) (lf 1035914782559731742) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 124804904779802) (lf 62125695688749) (lf 62125695688749)) (node (lf 1126020867820241050) (lf 990876590483390486) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162431)) (node (node (lf 14026940557) (lf 1080959576134516782) (lf 14026940557) (lf 14026940557)) (node (lf 34638576148511) (lf 124809335308356) (lf 34638576148511) (lf 34638576148511)) (node (lf 1958091) (lf 14764458016) (lf 1958091) (lf 1958091)) (lf 3383707)) (node (node (lf 102815008776339) (lf 1144016568390025274) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758980235) (lf 7969732107153134878732) (lf 13758980235) (lf 13758980235)) (node (lf 2056419) (lf 1044943978355015748) (lf 2056419) (lf 2056419)) (lf 139646903238710)) (node (node (lf 810742502202318980) (lf 15436021862) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1744981) (lf 120955809021966) (lf 1744981) (lf 1744981)) (lf 3416479) (lf 963857187447488540))) (node (node (node (lf 1006739467) (lf 11543167020) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 124808529051680) (lf 12550824099) (lf 12550824099)) (node (lf 6107553823) (lf 972859988790149142) (lf 6107553823) (lf 6107553823)) (lf 3277145)) (node (node (lf 14161240211) (lf 119858847760436) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 127558584303704) (lf 13624729795) (lf 13624729795)) (node (lf 8389500973) (lf 120957285302308) (lf 8389500973) (lf 8389500973)) (lf 918828890909671468)) (node (node (lf 1279039888305635340) (lf 117654455763022) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 130306155323533) (lf 7969885229540465754124) (lf 130306155323533) (lf 130306155323533)) (lf 7852564533) (lf 112159112495180)) (node (node (lf 3825541159) (lf 1022401787203895308) (lf 3825541159) (lf 3825541159)) (node (lf 121510330671253) (lf 6125012668180596998164) (lf 121510330671253) (lf 121510330671253)) (lf 3293455) (lf 117653515976732)))) (node (node (node (node (lf 1597575) (lf 783713200205316126) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 124809334865934) (lf 12550758539) (lf 12550758539)) (node (lf 135804250415255) (lf 990882087907393556) (lf 135804250415255) (lf 135804250415255)) (lf 3440941)) (node (node (lf 918813498284261508) (lf 102266258800686) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855638) (lf 1022425978204897318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135805324288167) (lf 120956614213658) (lf 135805324288167) (lf 135805324288167)) (lf 3285391)) (node (node (lf 118208171548823) (lf 16107044918) (lf 118208171548823) (lf 118208171548823)) (node (lf 1035937878814244998) (lf 7969660049559096819724) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 990906278371524646) (lf 17114718383) (lf 17114718383)) (lf 1080959577006932014)) (node (node (lf 87421510402190) (lf 139652204838996) (lf 87421510402190) (lf 87421510402190)) (node (lf 62127843418129) (lf 675618012652552206) (lf 62127843418129) (lf 62127843418129)) (lf 13872496543863466033208) (lf 1089636))) (node (node (node (lf 122887) (lf 1144001175227056158) (lf 122887) (lf 122887)) (node (lf 61027123601455) (lf 127558583746580) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311441764505) (lf 127553281441812) (lf 119311441764505) (lf 119311441764505)) (lf 3408183)) (node (node (lf 1140973581) (lf 9371927869829187059758) (lf 1140973581) (lf 1140973581)) (node (lf 12550758555) (lf 124809065988152) (lf 12550758555) (lf 12550758555)) (node (lf 909355) (lf 3758489632) (lf 909355) (lf 909355)) (lf 3473785)) (node (node (lf 5972959257) (lf 117660227125306) (lf 5972959257) (lf 5972959257)) (node (lf 14564270277) (lf 1044919785340747788) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 972886377069330488) (lf 811059) (lf 811059)) (lf 1135006071070359604)) (node (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 120955808776206) (lf 6107619411) (lf 6107619411)) (lf 2072813) (lf 1135033558861054054))) (node (node (node (lf 1187973) (lf 1134993975838441502) (lf 1187973) (lf 1187973)) (node (lf 11216124826914795126800) (lf 1022424877887946778) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510733455565) (lf 82467130441750) (lf 121510733455565) (lf 121510733455565)) (lf 3350935)) (node (node (lf 1812111379) (lf 9372080992216517935150) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705567) (lf 124809335324742) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 127556502716448) (lf 2056395) (lf 2056395)) (lf 3539327)) (node (node (lf 120409073901723) (lf 9372080998813587701818) (lf 120409073901723) (lf 120409073901723)) (node (lf 42336231399437) (lf 936825693676109836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 990906280519008326) (lf 1859763) (lf 1859763)) (lf 954865384510095418)) (node (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972254741) (lf 990899679691046926) (lf 48933972254741) (lf 48933972254741)) (lf 3383707) (lf 1035914782559158300))) (node (node (node (lf 11476770955) (lf 116559775957036) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 16846127136) (lf 31339638579221) (lf 31339638579221)) (node (lf 8523538463) (lf 7674737329858134196246) (lf 8523538463) (lf 8523538463)) (lf 3490139)) (node (node (lf 46732801187861) (lf 12080578612) (lf 46732801187861) (lf 46732801187861)) (node (lf 55530505150531) (lf 6124958620587021942796) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 936838887815757860) (lf 15906480301) (lf 15906480301)) (lf 11543814188)) (node (node (lf 2214846491) (lf 1144034160575987790) (lf 2214846491) (lf 2214846491)) (node (lf 8707854109071898132676) (lf 990906276626694156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138554908508340) (lf 8926462030)) (node (node (lf 11342766245) (lf 137998104920076) (lf 11342766245) (lf 11342766245)) (node (lf 9003002018649834406036) (lf 7674539170375017906196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162391) (lf 12482723868))))) (node (node (node (node (node (lf 155659) (lf 14630469660) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 1022431474018287628) (lf 3154485291) (lf 3154485291)) (node (lf 48934106587207) (lf 81367081943060) (lf 48934106587207) (lf 48934106587207)) (lf 3490077)) (node (node (lf 11476885643) (lf 131952938975276) (lf 11476885643) (lf 11476885643)) (node (lf 11363716796102272647188) (lf 124805576114212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 843875) (lf 84665616826394) (lf 843875) (lf 843875)) (lf 3391845)) (node (node (lf 117110136283283) (lf 1144013269855305780) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747322053) (lf 7674485122781442850828) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584210991) (lf 1044949473765752868) (lf 7584210991) (lf 7584210991)) (lf 95666437537838)) (node (node (lf 2214846479) (lf 16912449614) (lf 2214846479) (lf 2214846479)) (node (lf 8707854109071898083468) (lf 5534689832924518449166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147447) (lf 14228185172))) (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 1022408384810631188) (lf 11611234469) (lf 11611234469)) (node (lf 1108004270019068054) (lf 1044926382947483668) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457327)) (node (node (lf 81604190059559036492267526) (lf 1035923578652573742) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11511025036863824265240) (lf 15234170928) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 132506789404841) (lf 1044949473094664218) (lf 132506789404841) (lf 132506789404841)) (lf 3482023)) (node (node (lf 963857191877664902) (lf 8053882934) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4899528773) (lf 675616914080448524) (lf 4899528773) (lf 4899528773)) (node (lf 16175194345) (lf 14764458032) (lf 16175194345) (lf 16175194345)) (lf 98964972421172)) (node (node (lf 87421510402190) (lf 9298239993616737894484) (lf 87421510402190) (lf 87421510402190)) (node (lf 131955422757064) (lf 693632410088325134) (lf 131955422757064) (lf 131955422757064)) (lf 2072827) (lf 1089656))) (node (node (node (lf 1237127) (lf 9371927861033094037534) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 124804636590102) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 990906277163565076) (lf 1794139) (lf 1794139)) (lf 3227961)) (node (node (lf 3288473613) (lf 138550143057966) (lf 3288473613) (lf 3288473613)) (node (lf 16980074677) (lf 14764761150) (lf 16980074677) (lf 16980074677)) (node (lf 1958125) (lf 4161208352) (lf 1958125) (lf 1958125)) (lf 3391869)) (node (node (lf 118757524684948) (lf 12483067962) (lf 118757524684948) (lf 118757524684948)) (node (lf 5302231115) (lf 936825693675978764) (lf 5302231115) (lf 5302231115)) (node (lf 2007267) (lf 120959432949822) (lf 2007267) (lf 2007267)) (lf 116557158711350)) (node (node (lf 55528894341157) (lf 1144034160576233562) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 990883187016384526) (lf 14295916739) (lf 14295916739)) (lf 140204511772910) (lf 138547391594616))) (node (node (node (lf 1384593) (lf 9297942734051098345516) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 15234105376) (lf 3959857203) (lf 3959857203)) (node (lf 138553297944788) (lf 738672806421889046) (lf 138553297944788) (lf 138553297944788)) (lf 3342663)) (node (node (lf 10403094675) (lf 954862082686828596) (lf 10403094675) (lf 10403094675)) (node (lf 11732412989545260630046) (lf 120960238706768) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8389533805) (lf 972891874627551264) (lf 8389533805) (lf 8389533805)) (lf 229383)) (node (node (lf 981886983952621714) (lf 131955086458956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 114912724082829) (lf 127552744521740) (lf 114912724082829) (lf 114912724082829)) (lf 8121131109) (lf 12483354682)) (node (node (lf 783718705347707014) (lf 1135033558256894052) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510599237829) (lf 1044949472289357838) (lf 121510599237829) (lf 121510599237829)) (lf 3293449) (lf 94561624227868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 983068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 127558583681036) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 972858889278324756) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 42334217805837) (lf 1144008871808794668) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098977826827436180) (lf 936838890701586468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13134604257418382426180) (lf 891797393312579610) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424615)) (node (node (lf 954862087250813060) (lf 639030) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 954875284410613892) (lf 6051198665889813790732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523735119) (lf 127554489286694) (lf 8523735119) (lf 8523735119)) (lf 954858787440328750)) (node (node (lf 2080595983) (lf 117661971955796) (lf 2080595983) (lf 2080595983)) (node (lf 5302214727) (lf 666610814337318926) (lf 5302214727) (lf 5302214727)) (lf 7986798647) (lf 14362001413))) (node (node (node (lf 172037) (lf 102265185058846) (lf 172037) (lf 172037)) (node (lf 15906218125) (lf 124804502372372) (lf 15906218125) (lf 15906218125)) (node (lf 1777753) (lf 81368021663764) (lf 1777753) (lf 1777753)) (lf 3244337)) (node (node (lf 96217938911371) (lf 954858785225736238) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638576050203) (lf 114357464334384) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108541313192) (lf 90164114522144) (lf 128108541313192) (lf 128108541313192)) (lf 3424627)) (node (node (lf 2214797335) (lf 1135039055815114806) (lf 2214797335) (lf 2214797335)) (node (lf 5973286981) (lf 6125012663782550487052) (lf 5973286981) (lf 5973286981)) (node (lf 16175145169) (lf 127556636950576) (lf 16175145169) (lf 16175145169)) (lf 954862085975212084)) (node (node (lf 1297054836503805968) (lf 14362116182) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 131955422724240) (lf 747675606019473422) (lf 131955422724240) (lf 131955422724240)) (lf 2072701) (lf 16912449543))) (node (node (node (lf 598041) (lf 10604183582) (lf 598041) (lf 598041)) (node (lf 130853629149326) (lf 1022435872735952918) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733439131) (lf 693636808134836246) (lf 121510733439131) (lf 121510733439131)) (lf 3440955)) (node (node (lf 5436219409) (lf 1144009971320258606) (lf 5436219409) (lf 5436219409)) (node (lf 16980025517) (lf 1022425980218163268) (lf 16980025517) (lf 16980025517)) (node (lf 1941675) (lf 15569715232) (lf 1941675) (lf 1941675)) (lf 3506557)) (node (node (lf 32437539397643) (lf 138550948364346) (lf 32437539397643) (lf 32437539397643)) (node (lf 5302214667) (lf 738667308863750156) (lf 5302214667) (lf 5302214667)) (node (lf 2023651) (lf 15571058750) (lf 2023651) (lf 2023651)) (lf 131950321729590)) (node (node (lf 774711505958748292) (lf 16912449636) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14430134419) (lf 127552878673934) (lf 14430134419) (lf 14430134419)) (lf 17047716080) (lf 86865042718748))) (node (node (node (lf 1646761) (lf 98967589650476) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 16844832800) (lf 12550840499) (lf 12550840499)) (node (lf 8523571287) (lf 82467533291542) (lf 8523571287) (lf 8523571287)) (lf 3342673)) (node (node (lf 12013723795) (lf 116560312827956) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 127557308473424) (lf 4765294659) (lf 4765294659)) (node (lf 7315693645) (lf 127557845057568) (lf 7315693645) (lf 7315693645)) (lf 810742499852582956)) (node (node (lf 18143888236557) (lf 1135019264605716556) (lf 18143888236557) (lf 18143888236557)) (node (lf 121510062301381) (lf 7305793435686459179020) (lf 121510062301381) (lf 121510062301381)) (lf 8389566549) (lf 1144016568860000314)) (node (node (lf 1384489) (lf 1022398488668962828) (lf 1384489) (lf 1384489)) (node (lf 119311307415701) (lf 990874391325884436) (lf 119311307415701) (lf 119311307415701)) (lf 3293453) (lf 1144009971319816220)))) (node (node (node (node (lf 1597573) (lf 774706000950558750) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 124804099670030) (lf 12550791339) (lf 12550791339)) (node (lf 119311441748119) (lf 738671706910261268) (lf 119311441748119) (lf 119311441748119)) (lf 3162407)) (node (node (lf 112711552835723) (lf 11677384750) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 124805710282790) (lf 31339772698647) (lf 31339772698647)) (node (lf 13208400242012121219110) (lf 127553683849242) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 14630469686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98530627489893313900199942) (lf 666609714825691148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194287) (lf 936839987327385638) (lf 16175194287) (lf 16175194287)) (lf 11677319175)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (node (lf 62127843434573) (lf 1044916486940033038) (lf 62127843434573) (lf 62127843434573)) (lf 16577781975) (lf 14630821978))) (node (node (node (lf 1220741) (lf 1035914782559551518) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 1022435872601735188) (lf 34637904994343) (lf 34637904994343)) (node (lf 12691900403601495359512) (lf 127553281392660) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3424565)) (node (node (lf 783713206245908614) (lf 117659421818926) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11585104749883086422042) (lf 15234220088) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 893027) (lf 91263626166304) (lf 893027) (lf 893027)) (lf 3408249)) (node (node (lf 3825410069) (lf 116560715481146) (lf 3825410069) (lf 3825410069)) (node (lf 14564270279) (lf 7674539165976971395084) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 14764458040) (lf 974947) (lf 974947)) (lf 98964972798004)) (node (node (lf 11476967587) (lf 138552827412566) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 891790796242812942) (lf 6107603027) (lf 6107603027)) (lf 208915598884972) (lf 17046757502))) (node (node (node (lf 1253511) (lf 86869472477214) (lf 1253511) (lf 1253511)) (node (lf 11215841098488869093392) (lf 137999044313114) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1126020867820175514) (lf 1044919786011836438) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3244351)) (node (node (lf 114358941237388) (lf 9298239972726016966702) (lf 114358941237388) (lf 114358941237388)) (node (lf 69823216705591) (lf 127558584139844) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958059) (lf 15569764384) (lf 1958059) (lf 1958059)) (lf 3408255)) (node (node (lf 120407194820755) (lf 1080966173204283450) (lf 120407194820755) (lf 120407194820755)) (node (lf 14698504387) (lf 990882087370522636) (lf 14698504387) (lf 14698504387)) (node (lf 2056403) (lf 1044949475913236548) (lf 2056403) (lf 2056403)) (lf 139647037456438)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (node (lf 48933972369477) (lf 127552878788622) (lf 48933972369477) (lf 48933972369477)) (lf 3449251) (lf 981871586225405980))) (node (node (node (lf 1812045835) (lf 102266124582956) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 118753900298272) (lf 12550824083) (lf 12550824083)) (node (lf 8523571231) (lf 127553415610390) (lf 8523571231) (lf 8523571231)) (lf 3359067)) (node (node (lf 1220629) (lf 12080414772) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 15571116252) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 127554355068964) (lf 7315497005) (lf 7315497005)) (lf 94566926106668)) (node (node (lf 1279038238836817932) (lf 1135024762163740750) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 121509793800333) (lf 990900779068473356) (lf 121509793800333) (lf 121509793800333)) (lf 16980549845) (lf 1089614)) (node (node (lf 3288670245) (lf 124803965255692) (lf 3288670245) (lf 3288670245)) (node (lf 134705007206549) (lf 693635709696950292) (lf 134705007206549) (lf 134705007206549)) (lf 3195157) (lf 119852807667740)))) (node (node (node (node (lf 1204363) (lf 6862972508620426952734) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 138003474399246) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 1044925283435839508) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 918828891447050372) (lf 9371783754641110941742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 1022431475763118118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 128108608413863) (lf 120956614279194) (lf 128108608413863) (lf 128108608413863)) (lf 3375473)) (node (node (lf 118208171532435) (lf 983094) (lf 118208171532435) (lf 118208171532435)) (node (lf 8486466154191170060422) (lf 990873291277369356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 114354578456624) (lf 1974385) (lf 1974385)) (lf 95666438078510)) (node (node (lf 87421510402190) (lf 1035944469373681748) (lf 87421510402190) (lf 87421510402190)) (node (lf 101553901283135817486237712) (lf 675618013189423118) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1024123) (lf 819207))) (node (node (node (lf 188423) (lf 116558836432926) (lf 188423) (lf 188423)) (node (lf 34637770743823) (lf 124804636344342) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311374647496) (lf 7674728321559367811092) (lf 119311374647496) (lf 119311374647496)) (lf 3424567)) (node (node (lf 2214731791) (lf 11677761582) (lf 2214731791) (lf 2214731791)) (node (lf 1126002723126591642) (lf 15235514424) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811083) (lf 4161142816) (lf 811083) (lf 811083)) (lf 3539321)) (node (node (lf 5973155865) (lf 9298122885732774887482) (lf 5973155865) (lf 5973155865)) (node (lf 15638012101) (lf 747674506507845644) (lf 15638012101) (lf 15638012101)) (node (lf 679987) (lf 120960238354488) (lf 679987) (lf 679987)) (lf 1144013270325116980)) (node (node (lf 8338730055520019054755) (lf 131956025983066) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151171) (lf 127552878542862) (lf 5839151171) (lf 5839151171)) (lf 2072797) (lf 1135033558256893959))) (node (node (node (lf 1253509) (lf 1144001175227400222) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 138003474497562) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 139103053766869) (lf 82467533094934) (lf 139103053766869) (lf 139103053766869)) (lf 3547567)) (node (node (lf 3422724115) (lf 12080037940) (lf 3422724115) (lf 3422724115)) (node (lf 34638307647519) (lf 127558584156230) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056363) (lf 936857579513495584) (lf 2056363) (lf 2056363)) (lf 95666437472284)) (node (node (lf 120409073868947) (lf 116561923440716) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535388872717) (lf 120955674689548) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 1044949476047454278) (lf 1728691) (lf 1728691)) (lf 981886982274367546)) (node (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308436063486623764) (lf 1044942875219492878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178761) (lf 86869471903772))) (node (node (node (lf 13624254603) (lf 954857685714108460) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 15571116064) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523472927) (lf 990906277297782806) (lf 8523472927) (lf 8523472927)) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 138550545711156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 55531042054213) (lf 639588116121894924) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 120957285416996) (lf 1957999) (lf 1957999)) (lf 94566926286892)) (node (node (lf 18144022421519) (lf 819278) (lf 18144022421519) (lf 18144022421519)) (node (lf 8117504253868195217548) (lf 1044949472155140108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543) (lf 138547391594574)) (node (node (lf 15637749927) (lf 124803965452300) (lf 15637749927) (lf 15637749927)) (node (lf 9002984002601856041108) (lf 7969687075554907602964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211543) (lf 13690830876))))) (node (node (node (node (node (lf 286731) (lf 819228) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 1022435872064864268) (lf 3959791659) (lf 3959791659)) (node (lf 48934106587159) (lf 81367618813972) (lf 48934106587159) (lf 48934106587159)) (lf 3178785)) (node (node (lf 13624369291) (lf 11543707692) (lf 13624369291) (lf 13624369291)) (node (lf 12148170917) (lf 1022424878559035428) (lf 12148170917) (lf 12148170917)) (node (lf 1892579) (lf 84666153697306) (lf 1892579) (lf 1892579)) (lf 3424613)) (node (node (lf 810731505810817156) (lf 12482723894) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7822338331541218279556) (lf 7969633027961332547596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 127558114115620) (lf 8523735143) (lf 8523735143)) (lf 837765197128482862)) (node (node (lf 4228128799) (lf 17046683726) (lf 4228128799) (lf 4228128799)) (node (lf 5436465227) (lf 666610812324053006) (lf 5436465227) (lf 5436465227)) (lf 8523800679) (lf 116557158842452))) (node (node (node (lf 1597603) (lf 9371756724247253647390) (lf 1597603) (lf 1597603)) (node (lf 11611234445) (lf 124804502257684) (lf 11611234445) (lf 11611234445)) (node (lf 9076770979996205891734) (lf 936830091722620948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522863)) (node (node (lf 81605370651179753903570950) (lf 95665565319214) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11511308765289616048152) (lf 124807723647024) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131957033582792) (lf 990910675612794906) (lf 131957033582792) (lf 131957033582792)) (lf 3539313)) (node (node (lf 963857191810515078) (lf 138546787418166) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5436416071) (lf 990874390789013516) (lf 5436416071) (lf 5436416071)) (node (lf 16175194321) (lf 15569764400) (lf 16175194321) (lf 16175194321)) (lf 837768495663366196)) (node (node (lf 10625473221738958618640) (lf 1144030862041350228) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912656949392) (lf 693632412101591054) (lf 114912656949392) (lf 114912656949392)) (lf 2089211) (lf 983047))) (node (node (node (lf 1368199) (lf 10604019742) (lf 1368199) (lf 1368199)) (node (lf 96218677297294) (lf 1022424877619511318) (lf 96218677297294) (lf 96218677297294)) (node (lf 6107521051) (lf 1044949472692011028) (lf 6107521051) (lf 6107521051)) (lf 3309881)) (node (node (lf 5435957261) (lf 139649654702126) (lf 5435957261) (lf 5435957261)) (node (lf 1482925) (lf 16846127166) (lf 1482925) (lf 1482925)) (node (lf 1941731) (lf 114354578456608) (lf 1941731) (lf 1941731)) (lf 3416479)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (node (lf 6107537483) (lf 972854491231813644) (lf 6107537483) (lf 6107537483)) (node (lf 2007251) (lf 120959567183934) (lf 2007251) (lf 2007251)) (lf 1089590)) (node (node (lf 88253503491431971867082756) (lf 15435874404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295916691) (lf 78069486714894) (lf 14295916691) (lf 14295916691)) (lf 2089213) (lf 139646903238776))) (node (node (node (lf 1646737) (lf 9371729710346070769708) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 16844718112) (lf 3959873587) (lf 3959873587)) (node (lf 138553297944780) (lf 7674593214670058078230) (lf 138553297944780) (lf 138553297944780)) (lf 3440973)) (node (node (lf 12013707411) (lf 12080234548) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832476190) (lf 138003474939984) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7584194637) (lf 120960238354464) (lf 7584194637) (lf 7584194637)) (lf 138547391594524)) (node (node (lf 981886983952621706) (lf 13691191372) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 121509793849541) (lf 936825693676224524) (lf 121509793849541) (lf 121509793849541)) (lf 8121131093) (lf 102263507681338)) (node (node (lf 1035920284480454790) (lf 138546787582052) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134705007239381) (lf 127558113935374) (lf 134705007239381) (lf 134705007239381)) (lf 3326217) (lf 11543085084)))) (node (node (node (node (lf 1138821) (lf 16912449564) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 124804099473422) (lf 12550774955) (lf 12550774955)) (node (lf 5839151175) (lf 120956211429396) (lf 5839151175) (lf 5839151175)) (lf 3178789)) (node (node (lf 80999653353768227677749252) (lf 6862999539014284247086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772796967) (lf 124809335046180) (lf 31339772796967) (lf 31339772796967)) (node (lf 13134604257418382426148) (lf 936833390257373210) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457383)) (node (node (lf 1237015) (lf 14227767350) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 6124985642184786214924) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 91263626313766) (lf 8523735087) (lf 8523735087)) (lf 981880385204600878)) (node (node (lf 4228112411) (lf 119860995244116) (lf 4228112411) (lf 4228112411)) (node (lf 5302181903) (lf 7674512145478718750734) (lf 5302181903) (lf 5302181903)) (lf 7986667575) (lf 14362386518))) (node (node (node (lf 303109) (lf 9371783745845017919518) (lf 303109) (lf 303109)) (node (lf 1062944631225090188) (lf 1022424877485293588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 936830091722686484) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 6420178585566483398790) (lf 8486457132691753697326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11585104751532957909034) (lf 15235514416) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1080992019110232232) (lf 936838887815544864) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539315)) (node (node (lf 3825410071) (lf 112162668904506) (lf 3825410071) (lf 3825410071)) (node (lf 5973352521) (lf 693631311650439180) (lf 5973352521) (lf 5973352521)) (node (lf 1085498367919587536) (lf 120960238354480) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 981883683739484212)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (node (lf 1080978823225868432) (lf 78068547059726) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1711436586065756268) (lf 17046683653))) (node (node (node (lf 598057) (lf 138549069316126) (lf 598057) (lf 598057)) (node (lf 130853629116558) (lf 124809334931478) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510733373595) (lf 693636809208578070) (lf 121510733373595) (lf 121510733373595)) (lf 3473723)) (node (node (lf 9731956877) (lf 8855473078959908634670) (lf 9731956877) (lf 9731956877)) (node (lf 138550948823212) (lf 1022431477776384068) (lf 138550948823212) (lf 138550948823212)) (node (lf 1958115) (lf 114354578505760) (lf 1958115) (lf 1958115)) (lf 3539325)) (node (node (lf 50031738724379) (lf 139650460008506) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758980291) (lf 7305649320498383061004) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 7674737355146901635140) (lf 2023635) (lf 2023635)) (lf 8926462006)) (node (node (lf 810740302977712260) (lf 17046683748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698569923) (lf 936826793187803150) (lf 14698569923) (lf 14698569923)) (lf 3162371) (lf 837756396002066460))) (node (node (node (lf 7379454317793767374980) (lf 8855247897879028072492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 124807723647008) (lf 12148170915) (lf 12148170915)) (node (lf 6107619359) (lf 891795194289520662) (lf 6107619359) (lf 6107619359)) (lf 3424597)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 120960775381080) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 15571058720) (lf 7315693613) (lf 7315693613)) (lf 94566925910060)) (node (node (lf 15944730714125) (lf 14227767374) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724033677) (lf 1044942875085275148) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517) (lf 13691297868)) (node (node (lf 2751782949) (lf 1022399588180606988) (lf 2751782949) (lf 2751782949)) (node (lf 134704738771093) (lf 1044917586854330388) (lf 134704738771093) (lf 134704738771093)) (lf 3162383) (lf 12080021532)))) (node (node (node (node (lf 1138823) (lf 94568603549726) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 124804099719182) (lf 11745452171) (lf 11745452171)) (node (lf 135804250415303) (lf 7231862348601457147924) (lf 135804250415303) (lf 135804250415303)) (lf 3227943)) (node (node (lf 112711552868493) (lf 1035923578652377134) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 124805710331942) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563297027211302) (lf 990882088310046746) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387)) (node (node (lf 84023517546408279848181766) (lf 819254) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 127008023044291) (lf 7231790286609372577804) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 120957419634726) (lf 17114718439) (lf 17114718439)) (lf 95666437914670)) (node (node (lf 4228112399) (lf 14228062292) (lf 4228112399) (lf 4228112399)) (node (lf 44535523155985) (lf 5682272792713718054926) (lf 44535523155985) (lf 44535523155985)) (lf 1693419988264583256) (lf 119855693889626))) (node (node (node (lf 1351813) (lf 86869472296990) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 124809334915092) (lf 26941189316623) (lf 26941189316623)) (node (lf 12691900403601361141784) (lf 936830091722735636) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3473717)) (node (node (lf 783713206178758790) (lf 9298122879135705120814) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 94905178124557991190806554) (lf 124807723647032) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 892971) (lf 120957419438112) (lf 892971) (lf 892971)) (lf 3424633)) (node (node (lf 5972893717) (lf 954865382295502906) (lf 5972893717) (lf 5972893717)) (node (lf 15638012103) (lf 7969687071156861091852) (lf 15638012103) (lf 15638012103)) (node (lf 974899) (lf 15569764408) (lf 974899) (lf 974899)) (lf 1080962875541815348)) (node (node (lf 12013838499) (lf 139652339056726) (lf 12013838499) (lf 12013838499)) (node (lf 5704933443) (lf 936826793187606542) (lf 5704933443) (lf 5704933443)) (lf 1711436586065756268) (lf 131950321729636))) (node (node (node (lf 1384583) (lf 1134993975838277662) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795126824) (lf 1022408385213284378) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224362949183415074970) (lf 738672804677025814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277119)) (node (node (lf 1204243) (lf 1135002771931463726) (lf 1204243) (lf 1204243)) (node (lf 34638576082975) (lf 1022431477910601798) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859787) (lf 936856480001851424) (lf 1859787) (lf 1859787)) (lf 3441023)) (node (node (lf 102815008776331) (lf 9298239979323086733370) (lf 102815008776331) (lf 102815008776331)) (node (lf 14698504331) (lf 747674508118507532) (lf 14698504331) (lf 14698504331)) (node (lf 2056371) (lf 1044953873959813188) (lf 2056371) (lf 2056371)) (lf 918836587491065914)) (node (node (lf 56628540153895) (lf 139653412798566) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972369429) (lf 7305793436785970806798) (lf 48933972369429) (lf 48933972369429)) (lf 3514795) (lf 10603446300))) (node (node (node (lf 9597722763) (lf 9371783753541599313964) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 124809065988128) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8523538511) (lf 936831191234363414) (lf 8523538511) (lf 8523538511)) (lf 3440987)) (node (node (lf 29139004465171) (lf 126455917625396) (lf 29139004465171) (lf 29139004465171)) (node (lf 8338874188302428700867) (lf 5460875833932270125068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 120957285367844) (lf 16175177933) (lf 16175177933)) (lf 954857687928700972)) (node (node (lf 1302559) (lf 1144031961552699470) (lf 1302559) (lf 1302559)) (node (lf 130305886822541) (lf 1044943974596919308) (lf 130305886822541) (lf 130305886822541)) (lf 16980549813) (lf 1105998)) (node (node (lf 3825541157) (lf 1022407284762116108) (lf 3825541157) (lf 3825541157)) (node (lf 9003002018649834406084) (lf 693635710233821204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277077) (lf 442396)))) (node (node (node (node (lf 1335435) (lf 8043564129339985739806) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1022401787740766228) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804116066455) (lf 747678906165018644) (lf 135804116066455) (lf 135804116066455)) (lf 3522861)) (node (node (lf 918828891648401540) (lf 112161863598126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730988573316399126) (lf 1022435873809694758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076870068535266394310) (lf 120956614328346) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408241)) (node (node (lf 711652314142883974) (lf 16912449590) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1035945575462789254) (lf 1044916486805815308) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1657386792662171728) (lf 14764408880) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1135002772535476270)) (node (node (lf 10671571094) (lf 1080980466318475348) (lf 10671571094) (lf 10671571094)) (node (lf 12396716465226405969936) (lf 675618013592076302) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1040507) (lf 1106020))) (node (node (node (lf 319495) (lf 117658348077086) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 1022407285433204758) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311374647448) (lf 1044942875622146068) (lf 119311374647448) (lf 119311374647448)) (lf 3522871)) (node (node (lf 3288473615) (lf 126455514972206) (lf 3288473615) (lf 3288473615)) (node (lf 1532085) (lf 15571116088) (lf 1532085) (lf 1532085)) (node (lf 811051) (lf 114354578391072) (lf 811051) (lf 811051)) (lf 3187075)) (node (node (lf 10268893333) (lf 119859250413626) (lf 10268893333) (lf 10268893333)) (node (lf 14564335817) (lf 76969035431948) (lf 14564335817) (lf 14564335817)) (node (lf 111830139851395718072385586) (lf 127557308121144) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144013270459334708)) (node (node (lf 1351717) (lf 14630715482) (lf 1351717) (lf 1351717)) (node (lf 5839151123) (lf 7674584203072756809742) (lf 5839151123) (lf 5839151123)) (lf 2089087) (lf 1144040758115811430))) (node (node (node (lf 1384581) (lf 7527055302971760164908) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 127558583795738) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 139103053766861) (lf 936831191234117654) (lf 139103053766861) (lf 139103053766861)) (lf 3260741)) (node (node (lf 5570207763) (lf 102266661453876) (lf 5570207763) (lf 5570207763)) (node (lf 69823216672815) (lf 1022435876628267088) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663147) (lf 972886377069330464) (lf 1663147) (lf 1663147)) (lf 95666571690012)) (node (node (lf 120409073868939) (lf 117661435084876) (lf 120409073868939) (lf 120409073868939)) (node (lf 12249124497688531386380) (lf 127552744456204) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9224480056518695862450) (lf 127558114394182) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12482723845)) (node (node (lf 96218610196643) (lf 16912449656) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510599237843) (lf 990900779202691086) (lf 121510599237843) (lf 121510599237843)) (lf 3211529) (lf 1134993975837704220))) (node (node (node (lf 10403045515) (lf 117659287601196) (lf 10403045515) (lf 10403045515)) (node (lf 64324987297813) (lf 1022408385884373028) (lf 64324987297813) (lf 64324987297813)) (node (lf 1576329144852725790) (lf 1044949472826228758) (lf 1576329144852725790) (lf 1576329144852725790)) (lf 3342687)) (node (node (lf 83418980732527781374738436) (lf 139650057355316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 55531042086981) (lf 639588117061419020) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 127554355183652) (lf 7584211047) (lf 7584211047)) (lf 1080958477495304236)) (node (node (lf 34636831121431) (lf 15435874382) (lf 34636831121431) (lf 34636831121431)) (node (lf 8707800064226900869260) (lf 990910674673270796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523817079) (lf 14227767301)) (node (node (lf 15637749925) (lf 124803965501452) (lf 15637749925) (lf 15637749925)) (node (lf 9003002017000365523092) (lf 990876590349172756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927) (lf 639004))))))
set_option maxRecDepth 524288 in
private def p22243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabe2d182ae856f168c15b42b18b460ac215ac5a3056916d62ce85b49ad316746b444498b421122247c483091d0d8627a83608107010c0414e19891238626fcc0451bf138b610584009b73011c6dc4da583f636926d1c0491b4537460228dd09ad716a46b54d9d8b5236726c2c1fd1b09363e01a8d8e9c5701e46be41e5808e07920f3c04703cd07ae02381ea863b012418e432180920c8218dc04906350c660248318863f012418f45c58b4e17120f4c04703d1073601b81cc88ab16a422a44538b52114a22cc5a908b111462d4845088af16a422b409d8066027204dc033013506f624581bc85ef122417b410b806a042a084c0350211041e01a81068167010c05940b7808602da251c487094504860228120824701140914127808a049a092c045024902d602180b4815f010c05740b1808602c204fc033013d047e022811e821b00d408644a1890e128224fc487093d072e01b81ca83a700dc0e941cf806e073a0e8c03703a10c2601c8308860f00e4183430d80720c32185c039061535d62ce8d749c47010c71149418b3a25026f0c5a91bc1379e2d48de68b9f173c00642f5863a122417a855e9c532c845f4816f1899389e1e583cd0051389628384949c4703440414e218cce08ba041c0830161092e0218047049525062d085a31281387e4e08475109d2796241848513c938764c284771369386e5b48c3902e2334a70cc33506760bda70bc16b02e22ce270ac0170032058a30dc59d0c351d4e16c82d10ea5384e37786eb05a21bc26b7c4850a1616346b74da78ad60824311c2d90c4535be0ed84948c47143c2d8c59d0b61090631182408bab16742ea4d0f8ad613ac6d4420f841e08ba30ec6a50c39294e0b78a5299073214602816f167d300e0ed8d0e8b6716742d94b4d841235ba59ecc83167a05bc60145c1806a00cc01b8b4c8b6316c46d385c08c9330ec5b5817119a9186e30d86489c23104c2af4e0f83aa09224ffca2d13fe05c45354e0d8b46082416882ae969b3054656817116991a2614086378d121a9431b4e0b976209f45c34e0989aa08ba703c6a50d11381628384928bc31ac42f080509bdf37bc0284df180a237c40e34e038d0e1ae43644e018832068a2fdc6bf0bf51aae36386ab0a7d37d66fa85fe8beb1b042fa4dff8c1606b22f9c6310cfa17ca6fecdfd130e11ac4db4dfd88da11c44b84dfb92f211dc4d44df98282047a31ec6b90c7937de2b986ad8d721ab429f46718d6219c22f7c6bf0bdd37d6358860a9be71a3c32745e98d8217a23cfc79b0f3e01ba6f8c6110bbd18ee325863a886f10dc2f1c0510bc619ca6f7c5e10d6219aa128c04304a1059e068806e82cb059c00e81649bdb081c15944018a2a09321fcc3f90a8e10026f5c27504e6371a6f2c58f1bc912d62d1814f0969194632e86508d1f1a943474daf8b460b546d746d18b46099c16982ae8b831b44324859f0b8214dc1574de99af21b0a6d8c4851b61379e26b855908ad3796088829e9bc70c4c2494de186a20f0c22d84569bbf18346eec5e300a1191635886448c8f19f43234ddb893a12b234bc6970985372628a82488d8b16ac2ae827304ea372422c45d38ba61b126ecc3950a45375e10a84e09bab156c13982751b8e138215ec5ab042a146c2e285510579374e21683fa8ceb1b4c33a4dd181d6049a21fc5bf0b9910f62ba83fa878f10f4035843e878b0f141e380289b6b16ac15e46219b4e1882214c5ab1b69108e214854f0845373e287859f0b120b7c2e045af8b3e16bc6e6c6270d27167c2c385070b81125e24284968bb7176c34984c28b6f16dc33dc4c30d861b4c34945d78bae19ea6e5c3571b930d540144dc786a60d3c0144dc5804a058a6e1c68d0dad3706244848b005119a635286689b7f14846dec6c50d8e1a7a6d9c4e91b66148431086d30d3936ee2cf85c09b7306ec0f54db7842a09326dac15b1ad5189e6d386d08bb3176431346238c461a3635c868c9b67081412982408d2b1a542614db18626125a6d7c267055d36b61048267056d36ae2728da98b3a16ba6d3c6d30d85189635286249b4b011c0f285190ccd178e34d85e29b470bbc18d4da1806e07ec0d981ce9b3f17d436086089b3b0f2422940e98186069a073c0e901ce157a6ccc5510aba108266fcd9919be0c9c6724d9b998607e46664d9986520cbc66e4d85893a0cdc6c242f380920bca6cbccdb065633a26caca71064e29ca6c9cce3064a336a179c2f3063136460f88cb89b0b011c6c24d8f81ca041a6c6c1f90549362e10584fb1b130d442704d8780ce01940298d8583ce009c18e4d8386660eb26c0c049066e01ba6bfc4870b4e16442af4d7d8452026601980988c231b04308466783f6011c0d981e68c37176c2eac6c30b6d12d615a853d08910d860e28360892312442db86c30bb6192435482af097e14fa248c4b5096e14fc15786ad0d7219321b0c2ff0ae2023424184910d0e175430d86671ae213041b04d7b82aa05640144d798da619221d5c59f04ce162415b8d730b810e961d28067075535de1a2835e895312a422c4d7189ea35c26b6c4830ae613bc6b64d758ade13cc2d84d738daa192e363864a9ae302341114d6f84ca0aba6b6c1c5092135ae1e484588d2b1b1c34a4d698ac613c42d84d6784ce0ad26b2c6d30da112a61e783d10051129e253806d0951) (q (ReplayFast.packedGroup 6 0x121c244831b084d3d5e26084489eab122c7a9c1ff039d1b8e24483e50615096611b82588dc31b84371806e8dbf1b7436f806e9ea30db419c83089e7700d479d4f4f952228ec13e8abe9d7b0cfc75e4f4d8daa192c158400d801a18aa7a5ca0902e228da7a4c1e704913b760698edc9e8f17847984f459c6e09527a1c15902aa37027a0c54d0ab20114024842b0f2611dc3bb4f3f8dae1a4a6fdc5bf1bfa37ea79eca6914c209f45104f3b81ca3ce603c8dc08957121c035806909553cde1f48ea09e6b14042bf8dba9e6711b449d465f866e197a2f1c5e30865197632e86729d8f05047634ddb81c6041a32fc1fd1bb5107e32f8672883b107420f855e9e63182c0d54f2f81c604fc0914f2d8366072a251c4a31c8a127a795c1431b1d3ca62b2848c9e4f011402181a49e4b056c3628f2382b63c846da46c58aba1b12790c4df0432086c2544f1f8b1236ea78ec023039d3c6e24385951d213c661fe837507f53a461e08e908d4b12143524f179b523c5671f85969e27124c2cb830f085a1082771c5911dc53c4633186c29e1f1b2c33f851e8d8b11641ab86c49e1b0f242104dff8bc237fa785c42902b6137c6da46db8ca21b6c6dd4f0986a235aa783c6a7091d023e0628255011e17a43154f058d4e165a781c5971c82124a780cdbb09760aba1ebc6350cfa1ab414183d70b3509ee13d85e49dff098c2f24efd840e0aba77dc35106aa0c2277cc4e50b693bce77986d88d031a0434f4ef7891e1a9c2cc4ef587821102353c6810d69187e30f86a69de719fc290463f9ade076c348863f053d3bc6011801d0232389a777c12301df03bc076855e9ddb084c775c1e30a3209221c2c4c509a60dfa1bec38509960df21bcc37906d61382774c4cd09be0e02773c17101fd3b9606d816b01fd013619b804c9dc7145c2e242598bbe18c412c4ee1895e3b7e03484409dbb0dc41d74edb81a60eb276cc113001207726d9c3511b653b5e2a0854f07f53b5626284d307013b4e036806507593b462728dbe86e70d941b984e087c30f841f5855e9d9f03c403c82b902d13b360c98c5c9d9703c42af4ec981b203fa309c1b7039d17b60fd81e4809f0fb4084404d893a0c6a025c04d0096013c0e386130bf217b407e8005011d17ae026804b000e00242f54ec78832048a762c0e5021117ae04785eb01fd3b0e03c809a9d830bbc1854ebf87d2042275ec3ad1d77018c220453b80ee033c05845358a6a14ec75ccdbb1d6f35cc1574dbf9b7e36a275ac579078a0ff2759c4b31b753ac62f286b29d5f099c2484ead817e02f465f4eab819603045d74ea9805a00c40178c169d4f16042b185990d761ad434785d3092612cc6d44e279c4e1092752c1b1038d3a8e01c803306fd3a860a1810c8bfb03f42fa85fc9d3f18d41414e9d81f60a0a74dc5630b653a662b68e048bd717ac2fb4e97842a36d274ac4f10b693a4e07581208537098c14d4243840a090a748c5790abd3a3e1a084b09d1b0714745c573091d3a2613186ac9d0f16043564e8584160932741c1c505013a0615c855e9cff16542af4e7d89e2259273dc077005139e628d85c49cef15bc6d44e75827e047a6e1cdc31add39ce242858d0d591ac628886b09ce315bc2d94243814614441214e6f8bca1b0a6efcddf034d39b61338de49cd701b403484429cd3099c1584e6782820492732c0670611398e1e083fa9cc30c0c1fb4e5f82920ac272ec5930b89396e11584e09cb317d42ee4e5780c6110a6f7c26d0abd0e766f7839c816f020405b4e55803e09da729c5d31b5139461e183f68c4f189c6d44e4f85de0c62726cda91c9737a41584e498a2e164419a8341093d391e08f801d016d39160fe81e49c870c0433080509c83198c3594e3f8ba61ad271ec3450b6d38ee2b285989c730934127821303cd38de31885de9c6b09941584e3380fe02da718c0e7020d38962ef863104b91ade27686b69c0b13cc6d44ded80fe02c26f1c0eb02c136ce22d8dad878611426b3c4f11b512d361048da90da737a415945b78b3a08242db46c788c20c2a360c0eb023d1afe2ef863104bd1ae61e484508d6f0bfc24646b1840a1a1a357c42f0b2d12462ce8490896b0d1c25a46a984a636ca254c5a909511a962c58de287570b541d546a3890a389234dc5a316991a662428e04841f13e410746978b4637b2345c2d11b590ace2d182b2891b120c24640fd805a03f2249c4850925072601781c8838f00bc0e3430180620c02049c02b0125023e015808e812300ac0484115807a045208bc03d022d044e01e8112820300b408040a580760292053c03b014d02a601d80a883bb00fc0ee4103805a040a07fc02d01fd1a162d18d66862b010418a46818d8e1a122f2c6d30bc9198e369868a8cbf1a6c32f46198d3618622f5c69b0bd518be34d862e8cbb1a6c33146178d62185a2ffc6b10bfd18fe32e863e8c73197431c461f8cba187a302c6810c091a1e35286968cff1a94351467d8d721ada31ac6b90c6919be35c866e8cdb1ae4343465b8cb619fa330c65b0cc1199632d866c8cb3196c33246538cfa1962318c67d0c61184e33e8612801b1b0400645cf8d7e173a30ac6bf0ca5179e35f86148a7f1abc29f45e58d5214fa261c699098501462f380508bbf179402845dd8bbe01422e8c5dd00a100362e8800c9c5f13fc24ac4850929) (ReplayFast.packedGroup 6 0x412e1a883809d0f121474350499b96411e26b855e8923099c2b684909b9709bc6e550459cde157a821c021004e0d54254449187661242820c16f169140661a286869c7b13c42888e3c9f7f144434342ad8cea13942ce901906960ab47df44918b1e124281fc14f20310f562cb83d51d5940f66bc8675076a053c81643dd82d60f7281dc4df045d18660ee86190c0140e627f85209d5f161475750378d9216ca1ebc58504c60f5a24ac4ff0b02125281ac5931e1917f62fe8112a06716042cc501f81f6407a80ec4852039039e073810a8ae315c470386b6815702ac06a50318792157a817c5090bb51abe2b386aea05b112426082b2a00b159c80250258a064092815c07902d11abe2c186ae8c3f187c291502981e605a2813c06909611a2627481c51dee123c29b8688a04b0e5428f42ff8a06138c17f83951d5a1a06340851ea04705ac64e5021897a1ab280fcc9d1ebe30ca80ec58b0d59128628b85910941406e21783dc87af159c1eb430786760c1a80cc3b50696112280bcbbd0326318a80acee3094d404e010802502c12f1e0c28bc692db139c271896c9b1313dc6c44e898b0a3a22808cf890341088604684f504413216642818b18b1403e27a868697632eec0c98c60973b2e7462d819317612e760c0818517392e1e5f48193170d37662818dd8a01b076c72043779b6a135426f85c50a9e11621b4c36906ee13821a3c3b5068d402e64e8ccb02da2d8a77bc4e31ded0d1e1a3844880f701ec04d42f185e20c32804c5050a4137160108dc4a00f0bc418350058b0610bc2cd5003998230a40b58c9aa003012418b80289fff134c22c4d4181a63eea69dc6630d3934b65e6838f1a5934e60f1802898e731cc2088d3a87b7350461983db1a713ff61da84489ff7011402181a29ff3157415c84569fef09cc7f18db49c83160427f84951c8216627fac4e904413fce1be83810072371a790c5a1076a1aaa33ccf210d8a36d2261c34709861a1c328867909693fc603c809c9fdf038c0904fed89d615ac2474dcb8aba09c46e584589fd7114c22a83d11fd30d5c01443cf879e0d5422846d19b5237a4368424183b609046b74ef38a02138c7798f349fcf082c27c84e09fcb15cc7ed4fe3803e008c0b14fe18c4e36ea7efce771bd21a6a7eec2651cbd3bf61328efc9fb70a842c285989f1b04cc7c64fd389ca3f6a20fc32d083d3e0e0fb8f82835304cc0d442ed864a0bb217ac04905e91b6e2c486da9e673ccc49f4ef180ba3bc273ac0e31ce93b861a08ee08c7f163431f4535897214d2354c5050d513c7e2808f1e9f8f04d47e340a78182029a7dec3551f793ce60198f389dcf04cc7734e3b8b0238ea7aec1411fa500460828010809f050c0274f29867a0c22752c1ef1d493ab62718f288d4b14243524eab81823ab2351c0cd1d55161e2c386a28d33161c34c468b8b461a2a314c0bf04ba3d743144f8980ee3e22760c3311d813d960678f648dc70cec3714da5836636926d1c3311b451b6e16a86db1b5d39be1388e6e9fb7189c78f4fd98ca21b3c2d94fd78d1e12527eac5c91335255e25984b71d7124b6496899909d62642496c5cb132a138c4c848d5925a255c16888d49fa7106c0914fd1865e03342e84fcf81a6027a7e6c1991bd919762048fcd0cba10ca7e6c40907120c527e5c0230245126e0fe849b09593f2609e85e08bd713e4297404b8bd6012a7e3c27d02053f1606983711d853f0e317860c9f8303440594ebb810e02142704e6f84de00a22f6c1b30bd937be06883a69b7b12a40ae80288c77099c14f863b055d107e20f8300935716ac6f7497b9b7a148a4bbce7704c639ba422c489090e15642a6842110830ccc18d483b92ee210441d846b108925de4bd897708e626aa4bdc47908de25ea127c0671d75091e12784d5048d3efe24284ff0bb50c2e244830a9f7b008401283cf02c2115a7ddc07901313ee62728e769f6f08241d54fb59c3a278a765c513093d3b260958ec88033009400c40f381e63b2a0d8c1b103b93ece19a806e9f6301046ff4f6d8a3a0e9275ac0d31ed9126606880b08633126418d401988320c62008c01d003200440118eb49f5f0d042214fad8a763a1220fc41f08653eae19b831c9f530d042204fa786ea026a7d2c6470c053e8e30481ac9f4303ac0914f9f80ee033c04d4d8183fe36027cec0e302453e6e1e184529f330cfc2204f9781ca3afa7cac011003201ba7c9c1b704ed3e46007801700dd390e073810885db01041768e429dcb04cc7724f8f81e60f0c0b4407b80f601f42704f8d805a06b4304860b0bea178400180fe814f0e2c0c280a69f170cf41854f2d83f63cb27b9c02d1ee5013e072804e9d27050474947d58fa21f5423887e09f13033c04c4f87878210aa7c2c33f075d3e0e32382a49f0300840594ebf82863afa7a3c0c91e8d3dfe1d683a71b3f13dc1c141a98352367c07f4e4f8662393a7bec40d14a13dee03f8dc09e733d9c79c4f7987d23dba7bbc12b01b2044a7bac13b026628d27b9cddd0bee03fa7b8c14307d2110a363c6c706113dbe09f80e302113db61b8809a9be306c46f84f6b8186032c5024f6987e60dd41864f67802e014c04d4f6580ee02ca7b1caeb065e2bca7b0ca6f02d6296a7afc0e50215376e09f8dda9ebb17bc0524f5b86f6007404d4115825a04527acc54d0ab2))) (q (ReplayFast.packedGroup 6 0x173e8288e5d0b92226c28b8949128e12e62728da9093f3c446b742a3929e0a8c1c6d05b12750a8e4a79073120e075c16f889b05c220b44a687610ace0f4c15189490b661b2c364868f0cfa38740aa8159071a251c1dcd033052212521c6c51907563bb480042a3929a075c48382e1105a0b7c44d87610eca159c1e983b7128e0e344978d670d96381c151438d8a0e121448382df11361454170882d0b5216743b087650ace0d446b58f4320f236242d9887504061b2c36184f30bb61a3c1dc838d12610ee628389070b0a124a1dbc5150792121c1d58317076e11a42288d9d09be0d5c0aa8d3904910ede28a85a906a236246b58085042642921d5c595079210ac210849f02363eba151c6b7128907667cf822e83af3f5c4408567075612e42e486931eae075c48f89130b6610bc2c18f1483af168c133895703ae3ac44da41d784ce16142b385b309223abc36586c90d861e443c689b1135e0ee41db868f0cfe19f46bc84e509fe1254290851f2116165c15881d703b20a8c0a685cf1fa1255e75888028d270f248288e5d09a611640a38693123e246c44a84e516991a4e34989d5118a1b663458df31add1a4e1338e4b0b6512e61d585a30ace0f4c36c858504ce1a4c1e384b913c626d46a589d4897312e413385850ace12444ab85af135d352e8578f3e8db3247c49089191b9a16ca349c3ab212a278c4ea86930db2381c6a589690d6e27326a5c9d50d261b54325826706a2352c158509584ce159c1e985b30d8635e41588f05828e38766b58d9d06a211a225bd0970b650eae77185cd096e247c4f185851c3a247c13383d3075611a44c2850d1b761b5432590ad05610eae28984870b520d446c482031a960eac74cc50d1309352e0a38d6a896f17342b383d321720f1c25b87f7122624842d983b3085e160c36486c30cde35946bc9099212912de85c84b7097312444db44b78b0a0f4c85c83c70ace12e42348d4b096e10bc28689708973099c74c85852172121c2b38f05096e41e425c850f21520ecc45a50b98ace42e449085b30afe1b0c6b28dbb0a1a243285cc513090e16a42b383d304ce16cc3618d79055e0ac410181471b1211a46ce4e53896e12cc84b8da8896f36ec36d86d5096e394a7ebc94d0ace3f5c85f894721721abe2e486af129142fe7718fd7217b24ec4a7905b88ee24c27ebc9070b0a25342b3905b128e42e48288e5d0b66226c27e86cb03b63f5a85cc94d129e16bc2758944a0b73b8c4a7905b0d8635946dd850d12611abe272893b0ace1abc72986b4a14f16748534fd38a023f4a857c567215d3c161e983c70ace21fc78290b8a177082484d50b9911621fc1d990a8a16f199c12450b38d961b24347867d207a3b8c48c503d8ace13fc35784930b2e244c187842d20693d5e1e983c7090a2b0c21789ae910325042b383d308ca2b148598881076a40f42c286ad0c9a19dc36490b71eae16cc4a64f57829e3d5a85bc5b3101d42d62e488109eaf3d5c15b4881a1660f4c23289c1127e245474c8881058e23cc1508d34a167159c85a903d04ce41cc2e490b2a07b247c3fb903d120d42d649f826712293c162178ac29d33081c74c8de9055d3ab67828eaca167159c133894d129213946d486c90cfa42d481990b2a16b159c133894909ca36a4365868f051e1254859cee3128d42c62d18207201d117e1a8845f0d71403e1a2900ea15f0ecc2178ac30d5942b60a38d9c8d6f159c35b50ab83b61252785c15b0d8a3c2a854c59d0d561ab436a86c91d65429e6ba8eff0d853aee75d81689d63159c1d98eb09d1b03ec1328285838a3a3431b82849d730b6428782091d7142960aa8028a1473aec0b050a18b8e27721eac4830afe167c2b386d90dae381c33e83d50d59427e2428fbea13b397426986b89dfb1b543258efca13714441a285da9f7f0d2c7df509987ba334234cc4f9045d0aae28384850d1e0aac343838d0d313ace7598da89fd30f3c7f48450a12f1b0c6b28d791e0142566dd84bb056540be242902e8c47081c2798622a12711b441f5091829e2042369c6d30b65423e1328209056942361a886b8a117159c8029033135d422616b8fdea10f25a44c2839513b5421647188f9072a239a22bc09d1fe201f422b508382b63672824c5930abd3fbe143855e86c325ac4e7881106c223fa307d0491ad504fe09f8fee84d70f5c364426984d609a42e7860f038d40f62d9903d0d85420623d89a88a7f167c29f507f8a1e36ea83ec50109ca3f8283dc80f1a1e201a83cc5a90a2a362a29ac64d0a6914fe122853f0d5a194429ac6d71e01091625f8534814302841224f219e421b5283ad07520ef41dc23e847512f141de4e18473130d3f660d1819f00fe02ca34dcfd90d351ac61a586b0a0eb214442184711065375e28a8dd6a0e724fc4a7907188e224c2837c0730176024a7f3c5151fcd41b619d84428797109421183cb063541ae3d890698f2a419e238877482bb057c0ae8dc0a0cb169c28d8d8aa0c723f4744891e86ef056c1bb506185761382751c061007200cc02d8f7f1d45417e6d48d0f20bb13c44b0505b929a343c4a2505983aa12522fec0d9025617f282bcebb2051128e80084a2a0ab1a3c24a50279f5e0d048134eff8b0a3bfa829c517093d3ac62c18eb10d5d41462c98e78a09f1abc477504d8b26108280dc3b32035) (q (ReplayFast.packedGroup 6 0x21cc82884e51dc6225448c8205213d0d861a380e702ba237473886cb0d921a3c33e8ee31232160481e85c912350d1e073892107ba039c3a4874703ae159c15f88dd0fee03ec2d986c90cde0bfc4898f0b105611f448642ff8ace406a073c1d701ce171c17f834713aa0afc47e82a10ace098c40780fb050618e435e9032868f3b8c07342ff81ce3b8c0eb85c90b3a0afc2b385b30d961b24347867d068e0bfc828904e868f18d42b382a104c60f5c141848501f6202217fc8f711f242ac4484285898a0a12178c51b04990a1676a838306720eb213ac2a11c8109ae7f289b881cf075c16180e703ae0afc13a42458542098c74e40e781ce0574122844507a611941da85a10b0a159c178826b05be0a1456286d70daa3a242e982fe85e323f446289cd04c60a142418f20848b039c0eb821502ba173428a82f1049a09247cf8da1041e11141e9846503ae08542c28245028e36d4130834711fa203c150900a868f0ed42d0856708e2417c36486ad090625f2122c3b50ace09143618675068e11244b4887911c612f485342f181ce11140eb821502ba0ed42d585670a2a13dc835824d0496092417883611baa36d21b0c2150b4216ac0a3807f02a6370427083431b8e11240f186770bae1b342d989e520c50bc6073844520e90a663648e7084eb159c4f1881111fe0a841318e7101f63a7c36440e78b0a075c2b3849d0936039c13a89e3139e26dc2ce848309d60ecc4bb876484eb05742cf85850ace09ac16f8285085e1b5c36a85d30d6e26d41d9906282bb0afc0eb40e7893617340eb82bf02ba039c160836081cf0f4c0eb815d08d2085428a824903aa0afc2bd824b078e16ac14c8de71b6a154413a82731ff2039c1ab835505e200a41ed82a10e610a660a3815b048a1b2414c82630f2109161e984690ace091483d82a1203d057627b835102b90a662c2863d0cfa1e44150900505320b8441f479191de11ec412449d83ae27044dc84831a1e1b2424e82bf11e5126e0eb85670936278c4e7848309d636a4364849d0ecb0afc47f449d8b3a1d9224dc58503ae159c1e9859f0f2211a415f849b04d60b7c1428d350daa0a842e98244893717343c883d308d2075c84183c9042a1454124824d1102132c0418e2300ce0194031852f088612b424d849d084122061e984690d711e462cf85cd0b0a075c2b384f706a20afc0ae826b050a1b5c36a85d30b66273447e84830ecb0a841eb415d8b56085428a824b0492375c24584870ab6079c6da805f02b91ade73882ff9a1e23d2135c8bd11220bfc24182a104d50bfe4628d0f11790a1616f907e848b23f46b388e283af075c12282850b8e2482151c2a120190a1615182ff04ce09140eb85670b8e273c40884e305960b24445828511fd0a8e12282a32142075a1eec3dd12290f5640284710ffd091612283d5122d1abe77e8f348a0f141c489431784de372c18b8d7a8d330f2473f45cf872a24321eac2a3048a246c17f81d70ace138c3fb82cb059221cc74688dc850b03ec142424587aa0bfc15082d504ce15fc2d18535048a0f5a1eac2ff05aa099c15181d7059223e447a83d51e69146610386da897f076c326863d05310d861b0888a885f0f4c1e38483158610bc4d6445f82363f621dcc02302c10bfe0eb85c705fd0ede1ca8930871b1614346867d092a0a442cc42ff92620bfc49f8471129d0bfe4a7838d03ae117c498892f0b96252417f8944855b41c449f42ab88fa24c2151c5cb03af159c0eb82a305560ee41db891f122a172448d84e51b521b0c7718919055a24321dbc1d705460ee42d1826705a20edc4629051136a12fc77183b8876f075c151851907720aac77183b720a20f4c1e382670b0a168c2b385cf0d921a641d9842f0d5a119457743b78ace0eda28cc5c907730aac1dc891512420f76238890c87730aac2b3858505aa278c4e185b3076a099c2d186c90d861ab433a84bd21223ff2155c56705560ee41ee891f1226160c2e4891b216616ca1eec3b90556168c13383dd136a3b8c25fc9d5090a3ac21eecee30ace168c13385c90b0a0f4c1e385cf0d921b0c3378d790a321a641d9842f0d5a12fc53a83dd0d091a66364867d0d961a3c4d789b1092a0a4484545cf8ace16ca28cc957090a20221dcc2ab0772244c490850788ee24321dcc2ab05aa278c4db85670b660ecc16a82670b0a168c2b386c90d5a120c4e742ab8556247c16a82d113c6414446242ab8ace0aac8288e5d0b9213f428b83b71236225448c84e51b523b44365823520a90ede16888c1117e13946d483ab8d961b24347867d07710aae2b383d305560edc3a387491242246c2bf82d905b613942808895105636a4365868f0cfe0eac48c84930a3e0e2448643b78556159c1e982d305aa0b4442889dd118e13946d486cb0d921a3c33e83b70772275a1dbc7b50f620eae28c83ab062e3bb46bd8e1c8557159c1e985cf0e8e1d2449082d905b622544158515076e246424285071c3a051c7a185b30d961b0c6bc82ab121611a435c890d0996137c858824d049221cc7cf8e2085570b6444a85150b52168c6c48d8b040621cc15a84f3055624322e7c2d305aa0b4442888c707a61ec43da83b70a2a16a42b38e1d1e0a3d0c2d986c31af21a1410182071b120934124888b1f3e199c34c42a3929a0a8c48385670b9e1aba349c0ef024d) (ReplayFast.packedGroup 6 0x213425e82c1110e24746e88111164a31a410f8c6486971e9c4f081470582221c2e389df057e23ec6ba86cb0d8619d42e389df0582221c27985a10a720d2a601c5091b6112f625e82bf11f525de2358982897b12f4426897713c20b8448e4977930617244bb84bd109a247416e88c30a36092416081d5097a213416189df13b2247416e88c30a0615bc44384f31cf215f42c985911366274c4f38db092ef12f4426821511860b7448e44bd8586277c2b784bd04c224744bb89e1169a0b046ba8886969b1ea43d28f25137e0b0444389df09e6167436586c90a7239cc77189d292ef12f44c187a90f4a25dc23889be92ef056c36246b186aa0bda25ec7a90f4a12f479189be897b247416189df0582221c6ba86cb09e6167425e899d0a730eec4d9853920a2230c3588982897b098c16189df0582221c6ba86c90ade167473989d3097a162477189e0897b167416088871aea1b242b782631ce6274c361867509e625dc25e8ee3089227840a382df1d2e230a4e2c84d08ea26fa4d3c51b0491268e16e8c029343213423e8982869711241a58982933f01e4014499d93c21e9e23889828f47162448e45798b5240c21a4c3491b5115de133859d0bca175225cc19f00fe068a246c269006e00d414643499bd20ad2134c26901ce0d2217ec2fd09190e1e7ff85c486931e9c2bc83490b9226521a4c3491cb21e9a1a4c577097213ac2ce84830af21e8c4ce850306921b2c33f851f115608241c34349869215da4cec57912dd1e8e15f87a2931737a46874937890624dc34e90248aef15dc2bc89989313160c18985091e05255619b831a926f168c85d492b82920ad2488c5811e25229e6c4848c8b6f0d2c28885b68f4f1e9c2bc88a713351a1e28282531da1161e36586c90d1e19f42c382911c750e1e1c3868691a735946e747a78f4e229e0738268902724d407a890e8f4f09a415f87a301ea15e448747a38af224d2345c2d91de5126e17182df0f990d3616b82b284d309a44f0834d0ac224742c482bf0936252a2b8cdcf123914de1048fbe84d31724134452185aa2472134c2690b7e392a1a6c57713bd0d2668784b884d315dc4ef826906920d344ec84b909d6343c3658e070cfe12e42bb85790ac215042e284c509a613f4246851f05f20e446f3434d8af2265c25c89671a1e15c4365434984d227142bc89a70972343c15f89590d8619d44c5903f102509a672584b90a8e15047718e790b8a134c27e82bf08b2051c68786c31af209a44aa88d30d1624aa134c4b91a1e1b0c6bc86cb0cfe381c0a384eb090609e42b0894b0a6e230c3d187a7041216dc7f68521056a0d341a481f504a609a229bcd0f0d8635e4365867f0d1e13ac4538989169a082415a85210a6e08d471744b98972272a456c589093512e60738579122224dc07385790b92267c07385791222268c45689a10ac23b8c25c899c95df145457749a38af2039c4888e59126f24dc4d14e598a8239e249bc0f5057e24da72bc35108b1394e32f81bc9c9715dc2e64d6f89ee35ba710c5150a5d38362c084e51e2d380e272849513cf3c446d449a18aee279c2bc80e71341378e03f8de29be70cd418e4df180fe05826f5ce2503f216626f3c46506f537661f283849baf007c01181689bab07bc6f84dd38bfe185c76c4dcd80e60292226c55f01e611340b440fb86a203ea32ec3290cb9372e27b8e970ab637ac6b74d8b9fda36267018d0e9aef03647b94d6f8b56375a6a5c56d0b6534e610c8ff695df16a46c44ac580aa3bc21dac5a9076925b6272896c92ef15bc4bb44ed89da38ea561c1331ee529d64358df3215512fe13384bf10d50e9e19f83a693cb1644829482385a60b4441141b9837207aa4abc5130a5d0ade16982b691d3019c72b48e59fe202741ab8d6a9103099c1698e5e90fb0b4444946a18d42147a24fc49f1a1d21e62d385930abe10ac6cc814110df03bc08f486b84ce3832353c4e71bb113b635384ec85df0bbc184486981ce26623f1c6b50d66174c6b28eb28f2314742e64765829e0ac23a4c4f120311b5e18483fe8d7b134c1c146b78ad23f6a354c5650b2d14fe19d83fe8a6b0be41ff44ed8aca13b424740f581ea14d429f88fd058e22241038e990db51a661058dc88cef023427a8d768cdf16546d14639884610942a085950c37368c1fe453f8b0a14fa2ebce59020114fe2b1849a8a6b15a430d449d829e39a2141c45d1f3503d607a85690c7103d616482cb01ea186c16a82670b960a0c103849c850721ac3f1886f029e3d3479a40f58b0a0b54133853f076214d433e86350bae11742ba863905420a0c2cd80f51ba518e616482cb0b961274103886c893b1b6c280849c8baf0b2416580e70bae0b2c16a82670b0a14d433e863501ce0a8414085cb05aa18e47f2887c8c731abc0e2899e8c37161416a82670a6a19f47ed45d791ca21a4103850d0db5127628688e88937099c16a8e528037005400d90132085117e2878fb68487094c1214317879216a42ca83b5062e1082217c06308bd0a6e150829a87b7076c35442458ace09121ebc20902b90ed6243869886c30e543ff4347829e210a17fc47d0ffd075e076812682bb186c15740fb89ee3a8a073c0e703ae03ec161891e81f70d1c2ce80e703ae0d8448a815d11ba1fdc07d8e710d961b2433782ff122624342e482c11236)))) (q (q (ReplayFast.packedGroup 6 0xb7426c855b1b6a01d42678abf05261f244ac873f112629444ce824c8f9324843aa829310320b7426c855b1b6a122c03a82c103a20a843e387c911b222340e28a3f133a1fb242ec4cf09b2352c1244819891601d416081d11242209c42c84479032071454182a110b908ee26784d9049508ce26784d9090e42da047ca9313d21d9449087550a9a15642ad854505a20b74119823b0472256c4a9882f1422066452b884d088e250a03ac075090e1d54490848b03d62914245808f058e09ca047c48700ea122c0f58a97152a1c8c2ad848d0a8a0a343aa8921052e290c0718dc100e20afc60182d3058e3194433808f139607bc253851d154a277c3148f8914292a5e3aa8921011e272c01785450ab60a34243848b00ea07ac149829103ee290473a8177152e2a7c7bc8aa0952f121c25389210eaa0a4409e852d1526298c54e832f0f663d1a047c755090e122c03a81eb148a248203ac4cf09b2156c243848b0a8a08c41258249049a079c3338d4b03da0a3416388711f1224843aa8ab31396297c5068a7d00ea087c0b6808e95232afc7a7829316992a1643b89530916074464c88e0948b2afc1488aa293972a0c54882911a9629fa3b2c4870b96129c2de8af48eab1d9449042518eaa011c26784d904a21d562ad875492b3123439e48bb85422562438c0350916122403f80e500511fb626784d904991d963b284cf09b23604124476598d2272c163889304c61fb4160889d10e2236c46684eb0ad615342ac855b0a8a36a43618d790eca0ac445d81471099272e5228c691396224c4818a84939731a4433887111b62334275856b13952916634886710e2236c46684eb0ad6122c0e889cb857e22741338905840e0572438c2c910e1240e46681c510cd21c655a8c691396224c1658871058623841338207055e193c34784871202133c26c85cb0492240c82c89049397122c16581d11396376c5228295152e36065658d4b890e122c0fe81e6993307145414447888e19ea634c487091608c40f58c69090e275a634c1db152d31961688c03928e076c44e4b4d9bb62942540c4891ea11f06243848906351d560ab8e968e471d543e081db0e45055e0a981571b8121f643e88e0945b28b450fc17102da287a529cf190611292e4fa8a65043e2982516ca53144128261a087a293df019c03287a293c32abc547821f1411277e5528a83043e27f24ecc1f703f22a024e9c2f907f9272e5428ab504fa28b220cc1f90192097a1b7c36f06110c76243848908320c724e2c3ed134d26fe16381cc936727bc525835d148d2556243848912a9269e19d830a93430014773499d81d63dea4cbc8e913070cfc1d6496792ce090a4bbc45b1bc20d4427b837b07060e8c7dd496781ce266a0b3c33f02cd1e06073878092970f0421e491d89e2158c7878d6691f705940b083c3003e3fa2461c5631c19221e2c983c90c41203602c805508811ea61e78d7b1fd51e9e01b8d8080330cd400c8ec68c430114024842a8abb039c12143879302212c23c89b086ef056c1bb85510aba0e1a30fc0491f6516de6b584d31cb916d610382d90b63143c298457785a639b229cc4e70a0a094c30f82208487090c4ec81d91019090e0ec89df04860b2c44342438a72278428082431296081c310453983b21ea2290c33306390ece132856f02b907660ec888709e616d41d988c3048614e44a543b383b2221c27982431296081c29085b7137e168c73c90511dc615f44d9891d13a612142d88da90aee1b2c1d98983132e14246d9900f12cd16c62b589ca8b17162c60141d98a4216c447d85b50d961a3c4bb88c3041639e42c8829f0cce1e9c27c81d91c591e9e14f81d51cf216444e99051136615f44ec87a71b62260a4bbc243129616c429c85b491f71484121894b0b6e26fc47d851b118636cc4cb85391a9523ee29085b7137e23ec46190650a9a39e247dc5b7137e1484121894b1b66247472e899705a212444d945398d8635e429c48d384d216a426b8357208921362d4904708b1183e13485a90792164c30744bf8b1a12fa406c5cb13bd16de4ce85b70f53171c4ef47a78a06260a33dc48309d619ec68745b78a42272c121894b090613ac2b58977130626cc2db905111850d36104834c8f47121c25646218db62472290c5210b6313ac4e5453391a61b0a290c9e10486252c29089e10486252c29984bb123a36bc32886cf0b6914ce4f085b50d8635943d18dba8a6316c429885331d6d14c66dd85310b6115c616a8f1e8a7321ac48e44bd84ce162416a8f008697187436585b4853f082c4d3427383fe073210cc273043236d2121c2bf11f60b0c4ef82c1110e35d43618d650d9618744068243097a0a7c461834b13b217242b889e0869708141298ff50696326214fc243042a36d4130891d057e23ec16189df0582221c6ba86c90c7a12f414f85cd0a3609240ea8539109a379472e89b28a73090c10a8db504c2247415f88fb0586277c2b78b4c853f090c10a8db504c2247415f88fb0586277c16088871aea1b2431e84bd0f521e9428a85c9049227840ea8589053e043c362819f13890d2e0b68cbc8487090c4f0834b137e056c4d042438b9214e415f88fb0b8e277c46189d9069626fc0ad884d097a0b044438983048618846ba4539857e414428d8215058209341248f891e5a26cc1a589bf02b6) (q (ReplayFast.packedGroup 6 0x3dac7c583f31eea116c1e986c70072133c26c855b098e121c2a284350ace0cbc3d181ed03fe0c84146822f059e36d4189805708c61aac0ab8249046610dc427891f118a275447e82a113450c4e243879913721e742f1846d0626129a2b3ca0502e228ca21ac4350466201a21ac48900060c2c07e833d0d8e203a186cd4b01f904260b5875481fb000c1858a811ec60c7424485f90ace04245798aeb141a032c7b4837514760c34184802d07a60cc456e80410bc6177421a85f501fa3b9452f475581b63dca2b3c1ed090e122c55f81f303ce2a8a084c31d018617e4001830b15023d8c084856707a60fcc7c68a3a8acf0c74061802b00063b047d88adc82130c74001817102da28ec52f83f301ca0422185c30b15ea022e243808a88630ca42f143218862000a185c30b0006122426384d707020c82185c31d00060dbc18580cb15c50c2e57a8003090e368c56d8af10652010418e813b0912000c19e8f8b07a60c2c3918a8f005e1e8c0f68ddd0bc618342018567035605dc09f473f8192030c4fc473d881a178a355c041007e2a6a2fcc13b090304e455d4463805a00bc511443595e63df456e431d800610d40018463141e120453e833d0f4629a453281f914e603345108135005a12247c583d3067a0c24021803909ae131c24581fd03fe298c5308f3d007e1aac53b86e3070201dc01480d7020217dc2fc8ddd1f06365414a831d14791aae01f8a65019a2884016842d065e0c2c3558dd489031224240472385163d52355c48b043a09cc52544ef89de369a339c12b1aed17961948fc88acf2bc42068a4e8a4315642448545061a0c2419d83fa890329e41f98f8b14f90dbe244833906dd1046208840908162922208cad908222932231c0030a9a1564243843514e6368c1c58a7114f21b8c53b8421081225cc2de823312e9111e244807906ea39947d340fd808a03ac07e4435950229e2218c3310f810c2e2ac84890a8a0cf45298f8a82130c2c035810886430c2419e8af48627172403a42fd87160e3c56b42f5808639ea153c3e9047716f423441c3847218a20d6c1431f31038e1f48464811714b4253400395a6038c11d8ad10386000c517854d0ab2156c2a2808b109a09440d68a1884a3010c43841c3880610240e18acc835b121c244884512e20c841c78acc811708ec071808b108a2b440e18acd081206b44da89ad046713ac0e4c56b114d06b640182cb08c23f3c0d68a008387121c2448520835b21fc046895e811708ec56880e3000628bc2a6855909163dbc23281ad148e08cc21282cb140200f417a813103921e3440189ad10fe19cc0458ddd03da070c0e68a868477038c0018a2f038f0cfc7b841ad86e2118a071ca6f000628bc071812d0276291c7bc8ad081c72b3c0d68a5b02f6032c0018a2f0356181c30585fb0ce2071c5688ebf000628bc06b80e3148e0bd408a41c7959e0cbc0e381c98866039c21a41c7890e1224201840906422b320d6c0cb000628bc0728f9715a204ec19781c70356182c3228671039209e40d68ab68393000c5178ddb0216291c1e982f50865071e0018a2f006a06040c28a47143201144ce41ad8276121c24581ad03da07cc0f38a98835b0a9456a8d4b04a22a62001c54d099e2adc09a81c700062a9c0e48a01006606b45378f61019201e456085c5030e01d40d58f410c16370432280eb054a0a4c52341c9800605c453741c7956e07e455341ad956e122c13c827d150e08a40e840fd89161224019899e800729bc00180c9154d000e55b8135035a2adc4f5848100122a1c11d8279156e12044f58aa703f2182c32286090bea04d401680fd02060a9c152800301be03742c285670bc21aac21886b50b2d002630586450c1218442fa8135005a07dc13e8fc701fa0a9c15280030012037c06e85850ace17840e381c90bca13bc34182fc84670c8c2a6855b0aa6121c2a28ad106523d6411942f58806121c244840b08222b446f98acc84a30a44560423b9eaa2b52119c2f51599023e05e80c9142501d6243848b088e08cc03a823b03ce352c02f82510e7d01d603a8765011e0aa4167423b8466133c26c82488467122c03a808f03a224843aa848703d608ec53f823305520b44481887c8477122c03a808f03a224843aa829115061f242438723088e24843aa84d90ab631940ed8db50f7e055a119c487091607ac03a808f03a2111c490875509b2156c54a8a7f0526290402282331b6a376c0ab8a2504fa1cf2119c87d0476071443b408f92421d54243848b058208cc0f58313113a300c54a8293011e2902189c755124208cc1688075058221f43b288db0476343c364867d0d6e236211dc95305a22332119c447099e1364263848709161224119823b1d0a092411780ad03ce352c019802900da0c6c3f6844700ea24843aa8487120223ac55f8add05260c4c528811d11e11fb6267875509b209246a5807504662a44490473f8eaa01d4119892115222382223c75512421cfc3f680751032209c41788230466111c3aa89210e7e206441788230466133c26c84c710b120663aa89210e7e133c26c84c705a60b7444e8233103221667d6822e90331d5403a873f12420b4c47088bb15091fb64a982d310b11cfe49087550582206416e87ed0e7e273a3f6c48b00ea0744490875510ba272c3e4c90311251cfe3aa89211032) (ReplayFast.packedGroup 6 0x426c34e4589801e016c39f80b3006a16245c78c370472309a2c4c73104fa00cc5b0820f0dce05c4663457389ce1cc42b78da9072a139c2888f0e8a63137c1bf450f89ca4222277c4e509870b447ef44b584fa32aa224c3bb089110fe2e483d981f61ec21b7c17102d62cba1adc4e3126d0b162b98e82841f171c107427b8e7e082410386ea841f03ec2de85b90f8217e20e2c36f17b20e245eb40fb848603ec16180fb0afe0b1413d820f038a094c16586f1059a1bb2107c57f041e09ec3b482cd0e6d071607d82c5059609ec0e286fd0d161bc20e2c05f041e0184258827b038a1d9c39a82d90d5d071601b8ef319ea0b640e28726858b0b2407dc0fb0f55083e07d820f0b960b1439d835b0b9603ec13d86e70b820b7c3a8435b838a1ee2166c2651d710b1613d820f040a143c07d82bf0ea21b6c3b5420f81f6172c38087c501f600cc01b82c5041e1daa162c57f04f603ec75c8265058e1cea140c44f02d109ee07d873f0e3e172c13d873f01f61c7c38d8501059a1bac16287050a321c1a13dc73f01f61c7c13d85cb0e3509ee39f827b0e1a1cfc07d871f0a02167c140873f0f321c3c38b84e30906017402d805f00c20b0c38386df040e130c3df870884f71cfc381873f01f61c7c13d828185961baa13dc73f0e2e071439f871709c614742b984830b3e00d401b803900be018438e84b10afe3bdc2478c1d1a021a0c1ec827a82bb0b6427740fb81f614742d6843e81f71e8407d873f0e2503ee0ae80fb0dfa343c3618d651b9e1bba07dc28101f61cd46ba86c31aca373c3a540fb840a143c07d859f00ba016c02f80611a1e19ec3658e07096a02341ad8d6d0dc112d668786c31aca373c365861d01f608142788223038a1c92140c73f057e1d740ae80fb057e13c428782810dfa1d9c102853085030afc2d8856b0c46343c3618d651b9e1d020aec21d0b621ce40ae850f050203ec2788fe10afe16243a7415d850203ec39f87030ade13e42788033006e083c383822f04ca080c0ae428189f203ec278855d0e7e00cc01b872b05020b6438182651cee1b0c11786751af2080c26f86dd096a0ad438781470a1b0f0c22c42818e7e00cc01b8281041e1c1a140c2df0e5a1d0207dc55d0e7e00cc01b82810df21d1407d87090e521bcc30c82d90a1918663b884eb0e7e1c2401980371fbe1436107875681f7143437b86f501f61862286c50d0e5603ec38582d90e5a1d62385c73f0e151cb60198037041d1cae39f8033006e1c3416c820f0eb5143628684eb0c4f017402d805f00c21e7a286c50d0e5a1cac238872f01f7116c07d450d8ade1dcc313850c8ee715fc3b947458df21cdc3db84eb0f0e1d142bf82428f0f1cfc38d82df0e991d162b7873f0e36143c7f046f9850216c230cc4710df116c639f82bf058e1e0430c86eb1c2613be10485b08503157439f828109de1c6c3db856b0c460afc3b4470b8e1611c4387453185b214c2277c7450e7e0afc277875d8e2e1c1c382856b115913be279821d0b7e143c10284ef0f0e1d643a985308eb31d64238875c8f0f00e44bb44ef8ee213bc3ab47458e7e1c343c3856b057e188c3ad42818aba1d1439f87390ee61cc46ba826305421b2436186351aca0a046e781c50e2d1dce3c487970ee51d162ae87450ede1d0c23b878f20d21f1c84647398ac615bc39c450d8e7e41fc6dd850d0e151e0616382bf0de119ce01e86728e7f090c39f87808e8f0ff41e184668e7f1f243ca879b04861e743cc87ab0e8e03d43b082c1057e1cfc6c547c9a0ce1e723cbc05b006600e4030877b08e21e5c22d83511efe0df23e3c45b08e21e523dfc05d006a00e4030857508c21efa3e0c05d006a00e403087bf87f23bd41ff4799878600d401c85750f311e76355879d0f611e962418df68f3b1e742a78e788f3b396402e8035007201841fe905108811e6622e83fe8f1b17243e1478b981a2d1c0b78c908ecb062c5cc47558a82153c1ff473f8df6071439846e3981e410464946c7827230c2355c7810f49186627584f30df917e63c580e70f8d1776279890486630b040b042ef86620bba2b3c0d106663e0418d4521846e0952231cea104d2390a21bc3e307de157a21ac4691cae11921b7c38f0716353a19ec3711f8a156c2a2854d0ab2213423343218a5e0c762e285cc8627040c02b831305ea283c05f8a6486270c4c02b8103003a3ad453c431380ae29cc0668a6485eb00cc245848905e90c2e2a685590616109a081c103018a015c532430b86663d62081c05713e903f624384891081023e30c811280af0324065808f0e7e2aac03b8eb5155d000e18e800300ae2714371830b06de3d2c39f80fd02660c4c7d1831d0006015c4e286e31e961cfc07e81330a420d644d383d30bea024408189fd04f209f47aa89f6812317a42fa89a101210c2e18583138006015c3718af48617121c2538313063a03f4099802d0006015c371833b090e147425681ed03fa368c355830b0bc20c841938ae28643000c02b86e315b50c2e189800300ae1b8c4e2852106b219ac185839f064e2b6a189c31d01960324555430b80060c2c02b430d864e3772185c6e315c503f60018057138a1b8c51b4057863a000c185848901fa0cf418483751f160fcc3638057146a281c0b888070466203a02bc00306162a0407e833d061a0c74244830906ea))) (q (ReplayFast.packedGroup 6 0x1c9c0f88d128e4f3484392c1f303f23432390c12b0526004c38fcfa505491c766288c8902fa2e9a003c237000d1c6e0bd87198e3206343b24719974a064c6264437988230f421b8c208e2f0c0c0144713928e076c25f42d582360512136c2d504da1fea16ac55105aa1c3e73c87f705a21faa358c7f10fe611ac3fa42d58fee0b5440845b382d21ac401444bd9af2359425e405b80b616ca386c2691fdd16d627985b48e17370c6e7400f8086003a384c1b5039504de09b813b027a301a383ccfd1a6a09f461c470597f232240b88b328e0706ec0f3470180d6041c29f46f98df221d2131c26504c51bfe0b7816d18111be643982d110c10d1e07986f882a305443eb8347105905460a887fb029624fa0a8c14902a22012377c6ef1075098e13189068dfb011c0fe806e8df703cc2af86f99caa05a237bc5050a0613fc45246ef8dde420442146ef88ea424a31bc8c1072a228a1b0c3610ff900e601c82db0ddd0b1616286371ad91bd64a483b7876e24ba379c90d05aa261a378c91905aa275a377c92105a6253a376c6ed129e248416888c68ddb1bb444d82df120d1bb616c82d511291b9e6fe86e68dd73314656827d181110de19284368dd33e447ca81688dcf37ec4e146e1987609f469b46df8792167a159c20905b20aca34ec3550d391b766d1904c8d1b157c1fb82f9000510162c1868d0cfa3a1c24984050b2d166e4b58395130d14e615085850b35081610285388db707fc14646d3837e0a3229fc53f07f517c643e82d505be223a047c293035637d4089400783e2374c2f880a5000a001c04740a9871602a2199c3331bdd14f629e82b08d8b053c369434b89e20d2c6b846b384a64022357c02b005e00c40168c1b161a0dd460b46ab80f20582206c02b005e2d3c5a9840d16451a9e0c4812f0526044c7d28d8c8bfb0a542fe416783d207ac03680270635003e007816682af003c0ab460f801e183a34ec00f11a5187e007861e8cf3003c33c469b801e23ea34ac00f0f511a4e0078dca8947003c2514317801e0c5a345c00f1af51a260078fe88d0f003c785467b801e4002313c00f1e49188e0078e6e8c33003c6de45f9801e3d0a2f2c00f0d8917560078e268b83003c6e343c5801e0f122d8c00f1b8112a600784a88053003c014406f801e01ba2d7c5ab0b520592098c1310e7916b609782ec8a6b156429a800289431adc25086b28b0f13ac2b28d0f0b0e16ba2cfc5a7209116261278f848aab15642a785550a8e1a4a089c12f02250c36020830c8123030c04844638286118a2bdc0410bc915ce27190248ad715944c4453781ce204a25fc5631c0507be16884be836307bc0d8453381763732291c26913551486134857a850b134c14245118ad21a2227ac5651d5912c62b7869a894315a477f448d8ad23a22176c03105d90bc610582f0861b032c186443f8a66359a1a6c14906990f661ec87b48323060c0c88c5e886f07c471b852087b31ba423e8776875704ec09c859a851b09a414643a98aba20f21aec35d16f20ca45b8435d864e0cbc5b940e9828610dc2314009826a030c0b8800901d109fe09a827d054909ee0338065095d09061958d52847b00b40158b0a841f19f435b41d9847208dc68b40fb97962f1411a8bd28147098c15082c4804b0084012816880c313ec1088095045d017e03f8db302d100e6428882b05aa20b201ac2150491004e1498f76801f003c00982610919004e00780350c4e15ac01c80fb0e7e004c3b687070f021a1c2e487688027003c16380350c4e09ec051805f0e7e004c0f280350c4e15ac07d806103b21c84382871d0b921c6c25884a11a1e0eac38c41d9801e0b1c01c873f1c2600d4313856b0ea60b442e486870e99028e4c582ae80bb21ac6f48d6880b7158c1214039857e003a01ac20f01f61f2c01a878c806f2ef411b8cb8806b083c39f871f001e00d412982c70e0100d628e805f00c212c4107873f0e3e141407d87cb001e004c02f82bf0ed607943a8820905a2128412087ba80672f34693823f1a19005605182d717a9003e21f87a1041e003c0ec87c4801f003c10784e50f55003e007876f0e6215a400a805b00c210fc1d6820f006600e41be87ab0a061cfc02e805b00be01842ce8da91da21b2c38986ab04a6116c37d879f0f2a0b0424185370ec1005621f8731041e1df43bc877b0ade13946d486c90cfa1adc3a1400f8eea1cfc21f800f0e360e54281820f0e7e1c7c48e871c801f003c21f8015072a1e8200ac05b087e01841ac83a90e6200d4129859f043e005201ac4f5040a016c21f8511068a01841ac83a90e62083c01a8037155a309c6788aa904fe1a54807869f0d96148c6d487c2801f003c21f820f0dfe15cc3804015806a00cc01b8b1916a209f45b0400f847a0e2c02d8061087e0d641d483d9001e1cfc0598033002a00e4771831b038a0d741c48b02847b10fc2c4873100b601841ac83a9001e1cfc05980350b3e08f45c7827d179d08f62c4843f041e1f0c27887310ade167402d806106b20ea42d68239047a2aa484d85d48b5b10fc10787c309e21cc47ef82c10ed1167e21f820f0f861cc42b7859d0a22016c03083590752003c39f80b3006e2a245df8d670d961d2411e8cfa8b13016c030843f06b20ea4007873f016600dc1ca85730b122a245468bbf19f6139c11c823d0d4e) (q (ReplayFast.packedGroup 6 0x1f0a3ccc24311ba161410b44ef8f3222f44e6894509de23d241dc361052e1ac2413c97d072a25822b5c1831092211c41f88330ad6090a00bc01702c11f661b082970fed1c6e0ce8cef0e361d743eb47d386c2358a3e8c7db0fb21f4c3e8856b0fb91e06673885519451d766778ca902d6312a095c75d02551cbe0a08eee863f0cd418f4613844a396a228caed0e5d0d6e0b78b44810b0b2c042422b828638c2090cee30a3642da042c24f058e0b04042822d044e08ac7cd81211bb6067c29d8183107e210c23588328243147412789830242067c29d8ee30a3a060c0cf8ee1085a0d6c17c878086b70bc40cf87550b8a134c1bd84508243093c0a084410f1a0cec3aa80770b8a06842698f5b024108ae2d380791d8636cc0b2816901ca03ac29a8fd90a3639e41b48754810b0b04163824f010a0fb40a181ad020e363c6ed837d003a067c05882f103060d6a042c51d1dc63b8416082c7049e0214115854f1cf2171426284d5050a260c11787f1033e20ea115c51d058e0b0404288530a6a3b8c770824f085a14fc1ff844100d20504413822b0c2521560b58c448c27067c17c851d075a3b8c2d3861310aa157c1c0857d0106060c0e448278a3a0eb43c4882710ab067c28e83ad0612008405882f108a1214e28e8ee31dc2093c2a08e790b8a131426a8285130608bc3f88fd9107702d4228c0151ac5021616082c7049e20ec042853f08a211042a880f100aa050473c8fd90d350216127854f07863e3c73c85c502ca02142628fd90fe208ba228c51d058e0b0441d8535049e169c29f83ff0abe11041d685c300d2114426587891df63c7475d445188a2209c01283089077093c2a085471cf2171426284d509a608bc22887f11fb20592417c3e106f5209e27d8380904705c45844819898a382210bc4e30aca3c1c3544047848e093402384df0426085c1e2481390263522040c01f01023d22409cd3f052631fa370c6e119fd1e26265903a886f10dc5c7401592da14743c487a10dea18dc00a908913091d2e37b874a8ffb0e2c5ca43c580520f1417b47f582661fce09c8c348fe30504220806d1f96073a3f6c0a5046e08e468a47cb91ae22a446588b70ad623423e4c1411f411f1e69f8d0504fa311a3dbc7b7181512d660284b519751f165db838f19b91f0e4a3893d0d4a24ca3e0c187030a2f423dfcc271a3a09f467847bb89ca3c3c7dc47b98dd6065c7058baa8f6f331c13e8cae8f63010401f803b17811d5e3ab82428f3700b4018802b162d1dd60e786130ee9031e063879a848309046ae83251aa91eae0bf817d17a104b6096813918e91cf6020873c825704ac5f4812f180d1ea6020803d18f51e8628e90848edf1e6c3b7479f8a3a129c3b9479d830e060463c477983da07a439247738ee634843b98778818f0324063479b818e03340628b448e5f34fc6238ae916fa002468240918bea02447648b2889eb00b4017802b161907263cb84e309ea072442d404b996633346618c1104fa012a065c51d094e366c661872f018a032c5a247578a3a42142b485970d761ad433f85d320723ee44ea473b82f6060462a471b8e361cea0d4c1a90ead083e107864c8e7f1cfc6154241864e090239cc73917cd1db63b68d428a6b151429a41099a6235746238ca519d203243b980410256042214bc2971a6631dc14a8d148f33249c49188c312490a5e14b8c710522319a14bc293052e34423cbc85710aa230c42947199042213c415849f1091060e0c187188f2b147425383b70c6e1e2416b8cd5030a2f523c7c18517c51e3619f8eda86b720c4416882110660d6c423476b8a3a129c3b58ccc8f130edc31b884710620d6c419473b830a2ea203bc0cf00ee1cea0c8cba3032231da186c30d1abd1a8e06486a28f0f3b8c28d8e388197033406547498e921a8a3c0c243107e160c12184f5108d1df60bd8c4e8ecb164c77187648ebb04cc3ae47659b4610aa0d4c1850ec9036e06d81a88e5f1cbc6744749819a1d2224cc07f09311dce0fa81f90ee633e23bdcc0b07d2339a3bcc7730ee11cbe397832719c51dd6245855e8ee73684392477183ee33d23b7cd970e5d1db60fb8d068ed707dc659476984fa315a3b3cc3503ee30723b2c18117351d4e31b8c3b172a08fc61246c7826e1b1a065c0cb19851c7603980a6825704d4099812b18b517f62fe8c2683071c6c38e818302fe2e5a2fecd1d18d617f468440c7818e030c0658b5a818f2cfc0638cbe81771d4c5d780bb167d02f605e87670ec91d863b08bb68ecf031c0608af88ecb2d1405d8bb6817b030c06580bd16091d860c88cce8ebb04e40968bea8eb7010c067806e8d473aac3518bc88eb3167c2d285cc8eaf2ebc0c98c588ea7030c05e8afc8ea313942b18dbe8e9f09bc13886230cf60bda3a6c2690db635fc257474b90ca218c31b891d10bd18de28e8637113d1d2605f8bb68e8b007409147438b3e133c2e24741861a310a39fc0c917de307461f8c43025a07d4176473d80762e82025cb4b018a012a339c0bf018a2be2025ccb318c62d2c0fa821f009619ca39dce79016504c601e81308e7305f40c18c788e6f122c2ad81cd05191cd611a823917151cc60a081228d4f0384353472f982219cc631472d84120d22395c4c709ae0dfa394c03f00762eb2393c7271a3e07d467b472783ee07e467947258e4a) (ReplayFast.packedGroup 6 0x11447c4842d0096020c23087871dc61802041c51d08a23a3c733871a80971cc40ce40138026012c28e8ebd010602f41f28e6707d236cc13c83d3085a0afc0b28ee31dc20bc40f280ca817b020c774851d017a04142a8854f002609a429f874d0096399c6d98015049e114414681cd02423f8c05a871a817b0fb405e41058106147412782850b89020e0258083027e004c082814307d20f8c28e858904d21e6415f8ee10882016434d8cef1f361cec0a882951949032e39d87d081073b8c06583df0a3a3b84228824f0b12012c00980150b4e0afc39b8e6701061f64096828d0aa239e405a82bc825b10b40df870d039a15f400f8023042e058410240cb8096032c009826907fe0f0c73387550a3a3b84228824f0b12005473c8083016a0af441d40cb80960f9428e8ee10b120c32041c6670e060a32025c08300960fb41f480bd835a0df2048cc4b02e22e0a041c04b0286110402c824f08a2187c7d489e5002604141f483ed07c614742c4842d05120a2c2e382bf1f3a12e43ab819f1fb217142d982130afa06f40ea80831ac5023e10f8d028107090c41386a90d761ad434785d3092a343c4ea40818f7a3302025c01308a2093c00a87370096154414681cd004606d47ae81211fb1012e13485a70b8a1cbc3ab40138026376c0a181071f520fb41f481ad06fa012c00e824f0162363c67780bd01ae060c14a812d18fe35240478d3e8097004c6ed81431b1e067a009c04b1b66004c22885c7002a14741678ee31a723b840e58e671dc60c7c28e824f13060f4c21680810fa2032c2ed8ded0e750206771831f0a3a093c4c1845106b20f4c04883850f3e020c2ed80b5010202c2041c12b09ea031c412805b0dc2020c39f40919dc6147421682f907ca0a146a685c50afa33bc0c381c88027093c2e38015059e004c0a08fa10e89004e0098177009600546d98ee3025614741278983018e11441ac83d31dc20c7c35881d3019613d440981a70c12183404887670e81004e00a85c7059e093c3a287c9002a1144025851d1dc63b840e984f5063e171c16782a9049e260c063817706b20f4c2df8fd9025608c400983e50f3e0b9c02d81710e7d0b9e5b782ed16ed004e09580c71c360b9c32a86150bfe181c0d58c11199a004c63141e586860794600436f8bae0dbc0b68b1083cb05c459d404b88a2093c28e8589002a012c2de8467059e0ddc7718ee103ca0114749867883cb3b8c1bb81e51bda1e1c0f482bd06c21fac69882970cc7094c3f242bd857a176e3ce9016857b0a5414b8ce90bb62054129881a83cb0ddc15e80b503c9012e28e8589002a171c1678ee31dc2012c186cd4d19de061c14a8d6280973b8c18f82a9049e0f4c3a282bb0f9205dc06385bf1fb204ac6a6823102420b9c32b86150c0e0c340d3804a861b13d40958cef0eda0c343314745857a06840cf80b302821d12102c2050dd62c640b68bfa8dd705ac0b88b34840b323c5a2816f0ef5079610c8183052a079414b88290f9a206c10288148cc7198c3758ae515c231140048b7a8f83208c5c947bd96ba05c461447a1898e135c1bd4795898e135c1c147178b821c5c1e2423f847e342a1cacc630316325214ac831072a20ca003c295000d1df60a18ec48e7b00f439e476f8676401a3abc51b1fb11c66018802b16dd005600a83c68dd730bc0b88b608bb72d6c0b88c2680e701cc3f6451783021df206cc70d0ee9021670b8bff02da2c7200ac085049e0f9c00a8227045a0b0428b80791d860dac22d816901b2169c07985c309c1145e04285bd002a08b411385db06d603642d3842d09c2170c28d851700ee0684300ce670342060c38c87968bb702142de8015049e0f7c233809b06ae116200acee30029175e1b78bf489df2cc40b88bf685e3366c178876e842f090c10b882688a301b476f4015858e00521a9c003146228ac09c82ec802b1474127898300290d0e0b5816d163d0056042801507ca16f46d982c11282093c27d842d06fe0d0c26f83530f1206fc09087f1016613bc7ec84e302ca060c41285db1d1504a67698384802b0b1c00a40f7898a1354267870d045d005600a80d9899e15342e2408382e203dc594808f16c9016e6088d9702563334631803d01b237742fb86010202004c3754015810a0f9c28e83df0b7a119c1f28ee10f3e162412782c107d2169c216831f0252110402c806d010615442be85c3002a3e84227812b1c32016a00ac31f010a0f9428e83df0b7a119c7708589049e0b041f483d308b200543f887888253021428e83e707be16f42338ee10b120f9418f879f049e0b041f483d30b4e10b403480550252050400a844f05ee020c2a8857d0b86016e30985d700b637b471c87950f82114202dc24112da1e6c0bb868b041a06f40ea84510486209c35486bb0d6a1a3c2e98e2f00b61d5c3de8f468baf304467487a1199a09f465940838b4e17143ba8818802b067c22c808300290426516810913e90bc609580c70f36366c6088d971c5200f42eb4109943e27b40b589f2802b09041788015021108ae11580e88f33169c24385911afe08ae144822a8daf2c9c0b88bec831331846698189192507660ec80fa8d0717843168255046a08e45d6466d87860f3c6d986d68baf03642eb4663983232bc0b88b508bb7138c24186f70d0619b433185db0d921e647dc87cb0412))))) (q (q (q (ReplayFast.packedGroup 6 0xbc2115c0070ffe11cc40241cda0ee001a074c75d010a3ebc29d81410305027e40884751009001e28e8007202a020c83a4007810603a421685fd08720f0404f85a70b26171c77181bd033a169c1e980910eba15ac29d80791fc637140b283eb02c6073418d82c101d602747dd835900ca079c003876d072906f614087dc813f17f4074851d0b9a13d42d282cb05920b0c041816508760f4c0de83ed1cea08ac0838773082e007434d809f013a069c677409f86b20df429d80bf013d1a6e3ee87e10f9e03d43e645fd810617f42d3859308c623a43eb80910eba1a260b2867385823eea2fec51d0b9a0b241618ea102ca06f63ae87d481d314740748ed31d1d03a62fe80e90106147434485a70b261e3413683a50ce615240de85c48ce7164c2d3843b078212bc33946898bfa03a4041851d0b9a13d416181650a3a17342d2843b0a3a09b40c1841b10dd19ce437818281d3020c28e86730b1217342d385930f1a03a2339c42d0fba1f542e38ee305031f7c46187da81d3024414080e88b13171c83a42818a921622060c1330d8d021e04382808153030405444e989d21aca13fc1f704fd198e0fc87708c1f221c307461589ce40922f9c20b045d170e27f891c89471654251431784d20c5a2b5c09102c21d7229bc17b030e296228bca390a2e29ea277c739202d05862af80f302c112be32a816489572f1c65e43ef83463fec0758028860f42341d24255997604d460240db808200ec5ef408381b6020c28e8255050f0f3c2e6851b1eca068212ac0db01060b2c80840db8106036c12a83ef0a3a15ac1e785cd09a2133c2e1822a84ab020c06d8f6f033d036e183808304aa0a1c1e98177010a031c1b08ca3188a036c673430781060a1c76a851d060e0f3e72e85cc860f020c0428d9d0b8e0f52143c51d04da068212ac0831b3a021412a819f0236106c7d7851d04da0f542e28ed50fa5095604181a0815702ac37e82488377090c29b8966811f17cc12a408382ee1474041819900fe06ec1e08439011e169c2c98e791dc6171484e80771f0e09b405984c509aa133c76a831b00ca09ec013802503d20ae429181cf01d208bc048812c811f06ec21c843b0106147427a85cd05860b2c1648d8f0cda023a096c361052e04b433187e8811f10ec6c785350a3a17342d2807f02d203cc2ca84a7011d09b606889828377020c03f81bb0b2639e447480b28377147427a808303321df4095804302ee23a42e685a505860b2c1648f8904da05541e486b9211a17e434489971fb2137c269876f018e09243cd81bb03c615e425384170f3e0244677824106c21ea46ef426d80fe14740b4808f06823ebc03484ab095e1654079408f9f1202441ea40838a3a020c0a18d8f0efa09a414483c102861a043a184ee8107020c04784390a3a427427a866c811f020c846815902aa23a4761908d079e0c1c3cd851d074a1ae426b8177213a38043408ffb034613d42bc8029023606ec2218faf0e4a0c8c04883610ce5020e13685350d020a1c28e808f0a9213d42e290150346020c07587d30122072e03c8ff1058205a2047c26d0a6a1a041e0851d07fe023c767875907c1023e1368535050e03541e086810caa14740d180eb0c2a17342d38e791dc617142cf8db9039603dc1a3870d01f618dc3a58d2f011e2dea30ac6550c2909b613686818836068a136c26d0b721482136c2870346011408d80eb082a18042218faf02d20cec03c837d01220d845738d4915d6157c13683468ce71ec405f8ce90fea377a143c51d074a0cfc76d85fd0346106c14385430a9206f42e284f4850f068c20d851d1da617f4747833f1db605dc1e08535050e19562d58e80850f147430a89410b9a169c2cf8347050e0244004c26d19fe2dac69b8cd51592002461d46158b4a0b2437d460d8ed22fa2300c5ab0572055c2af45fd8a3a265a2ebcb21043e315a1eac3d5102116b611b8b56840b15342a58205013116262ab855b0455123e340848e839b08a46be8065039915ae164854f9bb6067a298cfc30355145e0b58a5c89f704cc61944f58b721732277c5cd0592363c25ccddb033511861028d40831306240bd818118a50f8e0728168872b027c0608be6802f005c34d436f88ce1434234435b9b660f9c814434384862614461897e837b133c1f083e7037902460488cee863f2ef41c78ce2861b1cec1ca41d9907220dc46188348177076405d42f19762060436b42e789de05b40b58b12857b0af45fd86eb191d0af615e86eb02da2c6215ec35b18150a5628b8c84847f0cfc1be421799b6338c3b582ec81ef1354262822f01ee3e4a0b0c0790572058205ec0bd199d081627d822709c107961b78c8283b3032433941cb9bb20a120e4c20d045d06f626286bc817f1a8c3a440079a5e001c05f8be2800f001c69741a7995205b45c1419d87de08aa042c0850dc504b63df85fc81f7076407d823f1a4904166738c4502e22dea065cc2b02e22d7a025c04b0c9102f65b38171186d012e12186f904a6231446188be800f31f469e8d1b17c604bc0034015899a14c2009c3c7002a004c7c4804b02863e7405e8ff100f203946d981a302c502f60258143017a392422040bd8096050c7ce801500263e24216819d0ad5027e6ac8c811a8616b46af40838b4e131426985c3105d012e0098015049e027c04c801d1f76) (q (ReplayFast.packedGroup 6 0x231445a845f0a6d0cd62e682c304860cd42fb85cd05920b2c0cf81a11bb63e242da45f78bee1b9a222c445138517de1e385cd02aa11741e1857505923cac380866c88db11b448945b58b7a02122d9c261056a16b632886cf1df1169638286ff168605ac58a43238ab215342d2416f980e2d040b78c86856741fc6b982b2836f06dc4f1409b863e05c4191407d9b663b0c04d807d0a1916962ad85f910990f7e7d484da8707157c1f083df0705166e4c089b108d626f22b5c15b0dcd14de23b893102ba228a299c15902aa1a541f285b28a63270c0a7894e899736d4167407b8b52132c269835100f514ae0c58c89032a313227ac5450ab2274c00144f380060be4395427d9996303c13e8cb089df15142ad85590d19138e00182f90f29136e26584d30a5d0bce72782f31b3d10f621e85cc89631eb4399876309621c52264c4e51cf912be26684d50a5d062e0c5818f18b9126e020803b1769044e149811288ff11fc40843e380f20f8a23fc80308ee1ffa00bc0e5002d118e10b824288bf13ac82e444581ea2452221c92f12d603d44854437866a090a01cc039129e20b417089068833160c4db4415905a214442788170b6a2082209c239046a2f0a1ffc06b07fd0fae3f5849b07d50ffe03183ac87db0d441d243eb8fc20b743fc43dd842a10021e7c59b13b9084e1098aee87430e8c1d0806e87730834014439581ca428a1c7c20d060d085e10b894c8393149c0e440cb84d20f24065415789b2156c0ab8db4871703441b18d6f01650cc6198888b129e270c4f18921040e13cc0a7856304ce0d2205cc0b9070a415a06ac3a301a90e2653d816d14150e0636b8c6086fb1f045dd436196b2308c0b88cb681931064064853086b7273c4a280f5122d07be4a788ff1242275c0f788c6842f085c4f14347929a253c4a389070b0e25121a1c96b011a222a19fc9dd129203d448d433b81ea20aa19ac32710210cc61ee80f505590c9e3fb80f50ff50c8e191823504722bea191c5ad15fd0c7e39a8c1f046e2e3218ec47112290c5648f89d50e162312186c91f054223f2183c3810a4e1382180cbdd064a2f820e4c52b09c1012e13b804b03910bde3c4822f04220f12143c4f3050d0bc64f188ff111624842b18d751c7e14e2119c94d04662512143c20706910a06193832b1aa109061208cc1018a2d22120c0c901862d7211fc33f1bdd08ee19d823e84570b5c25841ef854207ba10bc0f5123d076626b85f91ad50736133891a837b15bc47641b7929a231422f891e803f007c1dc418d87160e245da416189a613141c0838507ca1192096c4e512f63be2004c18d1765001e004851d000e16f406cc54d099e0c72004c009000e14742de90150b99032e3a783b48173132426d837e80b703d444a40518486039c4ae404b8e1a3e4a005ce1d08c90026003804b067e3dc428e8edd0722100c2de85cd0b4e164c77183a5132e0eb4769826d06b20db41e983e70782116c05c80d90f36167c02d817720a238040d0877903d219541a387b1128209e4004800b00a21fcc608405198860bb461f400b8196085c0b8800b16ee0c945b7400b80a2377432c86610bee0404005830116da2c041c7831480b714742e68593085a12bc02d801910f1016e0c181d90f2e140c271851f0d3e174c77c884e809707340258019008a05dc00381bd07d20f941e083e702c2147420185bd0b9a119c1e785bf20a23b8c1bb859f088a134c2db87791b720bdc0cc81590f6209043458623017e06dc1678ea9043a016c6088753184e1fd421b405b80b6032e09981351999016e05f87b100a2196c23f404b839a05dc00381bd07d20f941e083e707a6058428e842d0b7a173423383cf0b4e164c8288ee306ee167c26284d503463f647cf80650172036438c8703045e1de402d812d0096032a0e6c1cd0032001c0de83c107ce14742de88790b99073600381bd02c20f0421c83e70a3a16f42e684670b263b8c2db842b0636195480941bd82c208ec0034161800e14742de85cd0b4e164c7718161082a05047bc80190b8a39e40ce838500ee06f41438079045605dc0e6422b87ce19541ad41cd8ef2067421688e9088638ac03683231d5207a43d883431a5a0c7c3fa8f46837b006420a81bd07ce21e20dec8e9086a03ac7dd8079066106761f2906c82c3147400385bd0b9a3b8c2c985a7039a01dc0d1819d066a104c18d822b07ce0584186851d000e16f42e68ee30b26073403b819d03460cd47b8842d03b206f43fe8c46837b10b4003851d0b7a17342c981cd00ee068c0de819d9f0e067421541bd9dc607642d3833508260c6c11583e702c206f4140838b19d205ac6524281977a05ac5d4422b804223a421a80990582404a0e6c51d000e16f42e685930b8a0e141f28765033b0f24232409f8a6e29540c78a6c8107027c3ea4007800e121c28e84a715e9001e00383c90106147484e85cd09ea16ec16582c905863ef40ce84391b3a3cac11583ff039a412c184422ba11a3fc20e6c51d060d06761e4851d11d2265c75083a908a637b47dd904b204e14744cb809106c21e3c67340e9847214ca003c0830a3a001c0e685a70b2608ac074819d0502405404880790a76058c07584ee8503073411580e90b4e164c0ce851d202a1d72074c22b039a164c2d38007010623a423180e91bda1a240488faf0282) (ReplayFast.packedGroup 6 0x147c819859703e20c441cc813d01ce178a03ac6d50ba63a6a006c00d0b9200342e3805d00ea200c405880f09ca20243ff82430ac6279c35242139c5a1a647f38f9f0cce1e2202ec05d0b8e003202ec00d0b9201720dec14f02df14f4816405d801a01741bb824302de26c44ed89bd1dc627440de82bf11f106f6242859d0776246c246829882df017403a816f13aa0afc0de41cda15634ec27441bd848612140068377138216844da83bb11fa128448f416f80ea090c006805d06ee05ba0dad033051e10120b7c16f057e08820b7cfb90d961b24347867d0d6e05ba03acee300190176006805d0486039c4ca898d1332158c6d586cb0d1e090c0738ee313261a944b7405d80ba06d402e800d0486073403a82431dc613942b18da90d8635e4365868f0d9205bc0de8213071a1272109c1bd135e11ac4bf405d801a36cc02e89b513b625a42738ee313aa13fc4c290870d4a34ec28f405d801a36cc11d805d1276252449789070b1e090c77185631ace251c36484ff097e19f4202828f0b3101760068db30992017411d82430ac636a436586c90d861a3c33f8d791dc6084c4d889d10d4a2602109c16f04ce158c6d9824f071a084a127c563055e177425d82c71106101443f416f92262434352891880bb0174006823b02de21a4121416f82de088e2ae88ec82df05bc1318ee30486039c4ca89931b5613fc11186c880bb01740da805d00ea01740068243039a158c6d586c30cea1b2411d824f029e096c47788dd0b060eec22482672041096e3618d790cea1b2413182b50976130411184491dc626ba127c5631b561b2433e88f304d62452107c94d11fa231448f820f10d5092e0a78914844323bc479846b11cd01d649d8075126106d613789b480bb00341218db31dc6017411089b11292276c47c896513a226042648e77090a1424365868f2162162c0da88848443092c110850309fe25fa125c8fd11c623dc84285c2844308ec131822080bb3b8c02e84b30dee25244ed88f91182130c48d423b8b3a168c4a64221844225a44ea908709ce088c35042219f721b2411082238cfa15a435b840512250886365867f0427258c4bf8573138d01766d9821311be23f4471889100ba2372109cee31b6615a41318213113622d446088c5117e168c1668fb88427084c4a489db12361324261421384c615a410989070546251a109c21313aa29d448f42138b4615a47dc84c909861b24489840512310036006847e8383085428a824b0d25003600686e702b7056c7938626809f173c485400d837642f402782430476003410989b70a62270c1dd81c10b460994165888b040e0ad432687a5139d084e0278331048506f64d489bb0d4a25e2027c00d0aea013c22e8e5105f20b2c127892104ce06f40e0c2c911fd06f6490888b04860a8416289ce829b1534277407588d624fa006d0bd08c6093c4b3824f124226dc2e6804f0486096c4e785630b1e099c03a87b50b46120c2758d0f0d961b2436186690c3a18d431e867d0d5a35e41d883bd077e0eec4e181bd11fe09a40a6800d130d053622d8de104263984345400d84621ecc3d7851d12d60d14163888b0686081c110822306be1a140fa81c1019a0534006825c837b163c15085390146101c44581bd0539096e2b1892104ce231c37682090d8a270c12d89ce859b1014364425b8412120c2758349028e37844c38e3d12d5093e12180f50a0d06f60ea869882df15b40de4141886a114a01ac51b0069048e173816e809f048c2e3804e8247013c2e4804f0246004c2cd412384b60f1c28684df09a60d5c027824f08a2067c0d08ee30282048c05980231e9109be4e0846b1309096e027825b0b92004c12189db0ac609bc70282c1110909be00989b10486160c2168f1484b7013c009824304b617240e6c9411362276c4a489bd0ac607341dd8ee313a2407481b425b809e004c1e382430b9236cc4d889db0ac613246d486cb0d921b0c3478d791dc627444ed89490ac616742c1814704b6252444282070d0a246a12dc485058e23e413286ad056a103c25d8209092e23040dac1d5053d013e23f86e7066a013c1e38de1049e0e9c0da423b8afe10620dac19f0a1a05041ef404f866a172c2b5804e835b0d8c0e4404f849e096c7dd82cd066a0f1c40682cf035a13dc027823b05e61b9c27184f70b5205540ac8351060e1c5c13781b5051906b61668335078e0ba40d6814307be36b437342e984b60b3c0a382430bf2096c16682cf04860fa41e38269078614fc336404f835a013c0a183df06f5096e1668335078e20341638f2b04b60ba429a823b05e61b9c27c85a902aa05641a8838f0e2d0ba61e3824f00fa1b9a12dcf2b066a087416681470a3a093c121842d02ee3b0c0408e1b0bee278c4a7896b11fe158c74d824109e2099436483490cfa082429c82e904b611b6317865687d33ccc198c0f508da2452166c3c704860b341f4845b06610fa616682cf078e0fa40a382430bee17e64e789e3129e25ac445856509d6081c1a4834b04c21b4a2fbc2430afe10b47da85378ac63c5474d42cd859a0f1c22d86e6859b0b1c0a38335101a090c23385a90bf2113c7f382cd13c6253c47f88c70ac6117c132872c859b203423385f9089e0cd42d48fe704860b344a6892f1136158c21f8906859b0b3447e889108be0572166c57f059a))) (q (ReplayFast.packedGroup 6 0xff41628595060a1384037852503da01cc6d086af0182003407b85cb0a3a100c0bb82f3007602a43db403b817603040d586070c1617bc01d40a9893602ec11e8cdf02c20e72039c7b101760304039823d19be17442f18cc30bde02a2094c4f7078215041f88421070a0dfc29785c10f4e394a083c5cb08ce119427a835907a61474201817701d23f141ba85ab05820aec1ee80bf06f23eec289852500ca07a4053877903a61abc06082f3041e182c33581ab073e1eda07bc107001a04dc01b80f704b600340838137210600dc094425b8d720d5c26f90831b3a0f240dd843d0aea376c12d8e51084609ac6d142a385462cf20e5cea9017e03040e5872905d2177c25a8cbb0c8e17c4152422d844e08b427042e98e521a0a15ac239114509b62a08547084909ae21180490b2a3bac2ea4107826e003413582e9056a376c083826d0335041e6ed84b901a2360c1ff83ad020e043419c83cd084e15041fb42b5826e0ba401b830d010a0ad47c4430d83420ba613582e907fe363a174c0370b9a0b0c00682e90253001c09442e9806e173416185b9001a04dc7318244811f386c0bb83ef06fa01c411c808e856b0b2c2e6426b85d200dc15a830d1e5609ac2e6433599a605b45b4430d856a0ba409b8037001a17342dc85bb058606ec186826a863f2dfc0b68cea861b0f041fb8d8f01ca00946eb806b00aa3fcc18442b5806e003415a80070b9a090c161833e856b04dc01b800d0b9a252c1748137010209bc0fc80c1020a031c0068403056a0c1e12180e70efe1e0c19840fb848e03ec175c8a3117211c446342e9806e173400682cb05863e24074427d882e38420c6cc6104fa332c607872119a505860c687c4826f16f407b4129867e090a074c1a30342047481540a7826e05846b040738e4a1ec406080c70356181c30585ef014e1784174835d1a6201cc5f240a7805a00ac0008af7014e2c62054c12919a2339420980a8817b2ca40b88bee80770304063803b05d20d7405e8d3101d22f92174c32f02521c745c0403b8ce21784219803b025105ae0b58b1b02da2ff20b5c17102d62cda172c23505220b92151c2a3161e05b45f942a382e205ac596420f8ce21784219803f00762f0a0e5c1cb19ca0cb466b41cb865e0cac66c4137865e072a060c0c1026e083a142c02700460c6c0358106848b00dc0dd420f999204d409c8c0c82532c1c0948bb883970cac6ab41678bda36946db4161865a3552094c171172103e612188ff11ba03d446f40f7806e1732048c0d11b0501de07e84f2806f17240068307001a164c2e284fd0b8e3b8c828803700ee0f240ad80f70486171c2db81470122164c2e284fd000e3c3418780f881ef090c2b480f71ce21b2c364868f0c6a19f44888897048a22ba07bc0e711650246121809101ee39c436486c30c6a35e48478939048a242207bc0e71349024607388b080ef003401b8335023a164c18885c71dc641442328077033202441d280f7118218dc0e5810481ef03dc02f82c11fe103de6eb81eb01f502460068037066a171c2328077033204742c983110b8a3b8c8288091025203dc02f41298486039c455409182d201e4142827b012103de16080fb1f7601940f4405f9c360a8c1be4037801a164c2e284fd20a210bc2e38ee300be056c2db8db3028e363c1d282cf006e01f4114827b0686001c786830f01ee090c07cc1611ce2083a07bc6370f8d00de2db8155028e42746d983c10b26171426784fd09aa131482885a701ee08bc36f81bf1b4a15841f38425094e066407c8129006700cc04d803682c31b2c361868f1af2423c4a38581092504a64b686370f76123c46540f9894e090c07c812911aa1922094ce710d8635e484789471212127c4a840f99142226446788c9054213b202fc00d20a210bc2e38ee300be01dc6c782e9000e0d0a03bc00d0b26067c0d08ddb00ee021202fc00d07820f4c7fd85c71dc641442c9840308ce0d6402f811d1bb604a416081610c0206641f383f1209a129c1878167061a3eec03380650636074c17582430dc20d7c019831f082608d407c841f1a310d7e4628895117e0a84753430d801a3b8c82883c10b8e119c02f811d02523fec2c98ddb02c218041f882c10b8a13f41c2839104860d0c3dd89cd11120c34288434393b6246c46089d1093e27220b0c5930b8a13540d08db500ee15241a1826d02c10d0e1e0861b209904a623383c10b26171426790510b4e0b3c1a181a11bae05a437d807900c20fc409481ce86870f0426785930b4e01dc07b855f07ce0fc482685670709017e1e085930b8a133c7fd85a7084a067c0d183e701e6180402f43359dc641442c98fd900ce23a41e5419d9bb63cdc212411b823600640ce83c486630cbc2f14311821a042c7508ac4860f3b8c2e3905105e723d444888dd11ee127c47e42e987821b741fc42e787860fea166c36508c10b161fd836707f9096665e8bb3196a364412c40a5840e168c817408f811e029215acc4919d605c45bf420b9c5a082c34c84f91f3e3684117412d84a604b2157c5ad10d50a8e11c8080853b376c04242999982326c0b68b5c851f332c8118c3284df30cc665817116c509ae0cf8ddb0b69096e6ed8d8f00c63f62127c5630b2d08ee11782ce83c71a640f18212844313942b185811b561d4436586c90d1e19fc33e84950926) (q (ReplayFast.packedGroup 6 0x3c9c2d2819f02460874117811d03f200a412f81af036618b41518617046a0a440ee402d802a001401d800c802b03dc007852d0a4a00342e58005001600dc233802d06820f9421d804b03ca031c00a80ab0b4a048c02386ec809703dc0078005001a172c233802d001640441a0843b012e1bf40d086991ec900b607b85cb08ce0d64007852d000a14740bb802d03ca031c15e80c10246011c167821d03f2097c3198665073e0324197878a808f07e42d2851d02ee0aa410c81c11c8a0a8c11a82e508da0972016c005001a00b401dcf091f3e0682016c0f7001e149400285cb001a119423383c109ea0dac78c8543045a4042007c00501ee003401d81a1001e35ac784823f09b5003e01d800d000a00b4793800f058203dc2e5803708ca119c1f2843b01520d8c1d081a10b4a3c9c0cf86ed015a1a640ef811d023500ee007800501ee003401d8d6b1e12068410583571f82136a01dc00d000a00b4084800f01ee172c2328467078200ec1b6836307fa150c7f381c904223f040d0403b81ee169416084f9006e3884376402d800a03dc2e5800d005a0f246b5843500fa034c26d402d801e03dc2e5846706e2025407b84f91c42025c05982c101d20032007c00501ee172c006803b001e04241678f270d0e0864232846703a20f9421d81c1005a02a201dc00501ee172c006800f02120b3c79382d50d0e0864232846703a20f0427b81c1005a02a4257852f060a0c0c265851306361544210402d843216ac793852706c607241d0821b04020e2c0dc819b023a128a007d011000b003400285a90792056c227800f1b1e06742a6800d01ee00b47f3842e805b03dc2e582ce801f001422780f70b96003c01d8469009600b402383e507ce003407b85290a4a05540ad85a91ff607642708613041a0bdc13b827c808f00b407b804b0a5214942e5803b08d20014227815902aa00340ad83c90b52051c01b84f509c23f9c10684a304ee011c17c83f1089a15f4037404781ee051c2e58037001a0ff42a080470841012e07b85cb007611a40078005089e00340168093010e0f941f384f902b205542d4804b1ff6068c0ec8333078a08340e4404b82aa056c1e485a9008a3d740ec804b0af1021e07b80930a4e00b42e5803b08d20014227815902aa00340ad85a909ea07247f3820d0946051c04380f6812700b401d800502b603dc27c8e210bd6144c0a380878b9600dc043402d81ee172c002815b059d003e002844f001a056c2d4814701ee172c01b800f06ea111c23488e507ca3f9c1778f0d0b2a021a000c02d005e00046098c1503862e22007cfc5000a113c0ac8155001a056c1e485a9028e03dc2e5803700763ce42348f6711ca3b0c27c8fe700ce019400780930a4a138410685330cf612b2049c0f7001a239427c815b0b9600dc4ab808781f2098c12186ed036e0d1c1ad856508be3932007cec300ca16a40aa8f3911ca3f9c10e8f9f017e0f4c0ad85cb0a3a100c0bb80c1045208b475485130a4a07a40538779001e1bb42588f470bc6348a01dc0051b66056c122400f814e030405f872903960962002c0f70b96119400283f308ce003c6c7805500d20fd40728f371bb613dc00683c1007614b41bf80870b8216541428422807713dc054852706c60c2c01d8dd7059e05a40e78060807716ac830400f9b1e018c33983e2800b003407b85cb08ca00ec21c843b07ce0f94216846709ee0f040a38037000a1494296800f002a02ac043857d0b2a024c160824301f21bb40f781b70ad21f8c127409381ee172c01b824305e214dc18a408789e6195405c400f88ca10e421d83e708ce0f040a3807906d6003c0cc8f89019e1d6c16082270dfa081425282491f0e011e187804680e30c4c001825f0d7e18b41958645052e28cc55c827f1515014e51e8a2114d229ac79e8720808f090c07c86ed03de0d1c2bf82b306bd003e340800f058203a2007c2cf1f76014c3004005801a03dc2e58465007610ec1f383e508ce13dc1e0808701520d8c002804300fe3f040078047059e17cc0fd8698808f055c6b7400581ee00343408e011d9602ec05483a30ee610e421d835907820f4c2e5840302ee011c09580710582375c37480051c5a07aa002c21d0e7a04ac05d80a90a4e1e6c27b835907a61474100822501aa041c82b85570252026c12f86bf000a18b431583010bfe17a4837811513e101c63b982cf0caa041c53e404781ee00343408e011d9602a4293877306b20f042e5851d006e05dc022811d0c02011c6eb82cf02d207ac13b821d00e2084404d8093027204cc3768c2c812702ec12a825f0c5617a40498b4a81371ec405d80a90f3613dc1ac83d30a3a0354083838302521afc04d8629060104a6514817113f5041e001835305da05c450140d58a3a364c35f8a6714ca0722054c4f709b60dfa043cecf1f8a38842978f6509a2133c340855e80e708e4712403b81ee172c232800d078200ec31c406f848603e437681ef046606dc1318569096d00ee00680f70b96119427a83c108ce04740cc810700de375c0b482cf010e09dc10880611c5a00ec0e4836d0a860ff201dc0f70b96119c27b803b09a23d4c297406f801a03dc0cc81070b96119427a84670b560aec15c83dd035a00ee07b85cb08ce0354006811d05aa3fec23284f509ee0d641e083d3080605dc094855f083a) (ReplayFast.packedGroup 6 0xc0e4409580061b7a049c0030b3d023e00185788117000c43c408780063f9a041c0030a45020600180f280ff000c20e407b80063a4203bc00301dd01ce00184e080e30b4c248406f824e049400e80630161009e0ca8c5a8043008401383550951017e1708f1e80a7014c79a403f8ac636ac364867d0d9619fc27288c3097e170c81c9033007e07c41cd805e80c3158c6d586c90cfa167427f81b5097d017e09e833080af3dbc086810b1ebe018c00e80b10305014e2b8838d128d01460ca818718bd012e025852b03023142026c1870a550026004818f030e065c5d24009809a0024644404d82f606145d3404b82f6062a023c267056d00562bf8014807b0ca40984031864e090a001c047007a012c29a814315ea00f453c8057000600c424384a713de0d045048aaf0a3a1bf40f681ff157a2a8409c803f009a1afc71289e104623d9404d404d807a000c192832b15b603f4571404b808e00f47358a0915e9011e023803d00060be4025808b0f41012e0458553007a05340288487091229e45788ae300ae04ec0258fab0cbe100c5508087060d012e01e80030aa6053412180e713220bec53c8af10276197456d404795ea00f601e8049008a15342ac8621101a10443c9403d8b7a00f42a685590ab6151406c85c9008e0a2c04a8ddb000a01a46c7884d033e1bba023c03d098e133c02580d90a5e071c2e4805309b208bc53e8047057e017c26b855909b21514191845904a2100420a8185030e285a023c54d01b2172401e84d90ab6001416784cb02ae011c377404b80a600f426b855909b2131c391822f011613cc153846700fe116412880730096013437287e7011e292a02fc8450dcd014e01e855b0a8a15642a68f3b109a038c19e84cf098e0c8401e8f3b0a9a156402f806f001900f6267803d0b7a036426c854500a6172404a81fb0492018403b832307a90186245805300e2074415f803d012a07ec26c84cf049216f406c85c9098e14bc19e806080e300f4029809503f6136426782490b7a03642e484c70a5e0cf42a282c100c201c4191807787d62b2a038c5bd098e133c01e80d90a5e0cf402985c909b202540fd824905820f54030c6ed13fd014e2de84c7099e00f406c852f067a040c26c855b045e29f42e4828d012e012c04984cb02ae011c233846506b20f4c03b8107010500f62de808b09ae156401e84f308ce11a422c84f5008e0d043d181ff012d00f62de89ef0ab601ec01e8fbb051a020201ec07b0096156c1468487094e17242de851d0116000c018821d058206ec1e984f506821e8c03281fd08a201f42338061014e16c406b808302ee0474029812b007a0264038832b1555029e000907480f7122c03d409789b2156c2638096811f000c018808e81372abc550823714350266001803100ae024c56186bf144d025e146823a812704cc04940958a9a15642a9848b0a8a26fc3ba4093827228aa047c0571bfd021e0f981f11549020626c855b0995012e02589d903ea2a0a026c04d090229da03fc00306560cb456f407b845209ca039c00305f2153426b8559098e0dfc4aa842100ba04fc208883f12e2257c17e89b30302283a02fc54d0ab2017c09f806f92aa108202fc54d0ab2121c24484251f56104429d8183107d013609e813b14d1012e4ec8aa4808f135c245848902be186201ec03f007a290201dc0eb0d5500de16e82d7120d00b626a84dd099a0e52014c16d16b1004e1f38520800f001c009402587823e1c30f8424802b161400a40198a920f0430d8d98801f05ac3c5400580520672000c0f70b960014007800d01ee00046ce80190d72135c841908d0b5200dc1678ffb1c361a540f186ec803342346ed8f5f1e56108c13682ef1ca1003e07b8005001a000435c84d7211a36741e4803708ae01ec7cf80631b1e08a4716908301f21bb43834001800a003407b802d00de000400782a9006e100c0408241003206641ee805f05d50066023826f03f2386c28e817707020a4c08b86030bf618c4329860704ba0b9411883610bda06ac0c6400f800200b40128dd7001a03dc002806f0a3a05dc137808104820b3c0fc8e1b043a023c12f819900fe18b41c081690bfe035c0894001801a03dc002802d00de00dc000800f05823e241ee824301f6088c4b380e702ce1c1c45582df121d003e01b81bb000300b400680f7000a003c0a985ab00de14d41e980790a3a05dc15c82bb05823e246a08ff10132068c1ee804b017e0d6403280191eba074c1f08727000200ec023c047027213ea023cccb026a303a01dc0db008e00ec6a281c5056a2f6a007c00d005a40ac08e80f7000a01bc02680730872009429a82cf01d213e47cf80cf0eb63f6428a800f03c21bf418d8e211f0e152c166407384da398a037cddb1ebe3cac1e0842304da109433783f6809b10ec0a2404b87820fe476b83690842144c6d1404780760bb45ef8d471ab60a04039403b9a520bb4695402d800a00b4160819f03423e2414e402d81ee0014006819f034204746ed808520060b3c17a828f03f202147cf8359043a089c801851d0a2e3d941188515001e3f9c12b837306d20d3c26d86330f02013433280cd05020e7a014c3c1062100562c08928801f091c34c8f88800b00142a7800501ee172c28e800d001e14b4294801502b635ac26f835506ae00b40f280c7059e)))) (q (q (ReplayFast.packedGroup 6 0x1ee00080a2805300a465b4079996205b45aa406d964e05b4630406781c20a4c097871f022500fe07f80c1020100ce00680a2805b106c03d4025804a06040c28b250a762e7a012cc5d1686064c29d8bb28027028c00480a3002600c429d85a48037006c17082dd118d006e44a82e31241004e73a804a800b011c01885c7014600fc11880bb000a004c00d80b500c6013200dc0470062171c051803f046202ec00280090027164c6e28e331dc6006c73a801280370f04212842b08720c6a009cee30b4e03ac0b180790026152403b80188027164c1e085c509a613147718dc5012602cc233801307e200b4420837e800b011c01f82310b6e38cc77180bb1b66164c2e4909d078200c42e380a30036020c0af82c1000a027401288f911fa421404d886c804b129c0128f2d0065009625387b9030e192200dc5930b8a135426285b71dc6172402380bb0b8e00fc051801b003e00941678067206a001c4ed88f904562522033c31b00ce01b403e8081839e08ba012c5b71dc60f042c985a704d202040458025063500fe828803f0b92230201fc593012a00fc02380a30b2639e445c8473114500fe2c984031cf21c4477180bb048622fc1e98db3007e227a04ac5c71cf2231202fc9150d8635e444040478b26100c01890510b8e3b8c2e482430b8a13f402387110e2a231445f88a304422302023cee30002171c12182bf0b92025402389070e262532023c05f0002011c48f80d713a9011e10485a70b2601ec13084e50ac603341a482d1008e092a04ac9d1123625242c681db04120282023c2690c1e02540a385b2806303cc02380f70fd603ec3fd803110163b8c121880901ae1fda023c0fb0ff603dc3f5820901de00c440580a301921fdc2d6804681ef03cc82880f6819303dc07980c901f6051c307815081e703ec21b40c981f61fec07780311016139407987eb0192057440840c981f61fec07987eb0fde0994077856f0062202c27281030192164c07e83d6820703ec3fd80f3020a1faa079c7ef01de00c440581031f721b2c34780f30fce0a7c12181d5092a20242c88e78820703bc3f7856f01f61fec0818810820b1fbc07780310a1e202a081c8ad0fed03ce07d87fb040e1fbc077856f0062202c27283b31c0a1b0c0798811097a1fda079c7ef01e61fda07ec0fb0e1e1fea079c0fb0ff603bc018880b09ca0b4c26180f3019103ee07d82c10fcd03ee3fb82430062202c15f87ef054214444034031a16a0bfc2e483d5216a028c0ad803081f31d1c1fc40f78ffe200c23c80c881e741443f540ef819e203a030c0610b8e2532030c06120a224ea030c2430b923b8c4a4890700c2251a059ce1b032e0df202fc0e700bd010e02180b28157010c055402180860082065c043019503a6021869c81c7010c33c40db80861a5202cc043062d015602186228093010c2f24045829e1b0c33a8d7902dd010e02180450346028c024804500aa108c3c984790eed01560bb80550086011402c81831c2a1104443817707b103660c08bb280bb017405140a185a2142c435863b0c9e043c31280a10345035e13382d10412141436c90ab03b6051c31f8691021e176405081a481ab2da45ae823516b1034e3b087ab03210096033806b00da0092067c2c30b8e10da03bc0770836399a00bc2cb0b8e005c05187ff08fa204200bc2c90b8e028c05d845d1b5a0f0c6d984571f360b0c00b85cb1e560fb40828e1b079e0b6c37a40cd89ca158c1eb40a38146033c42780d3105a033441082af10550336069882d0146033440b80d510a2140428c882a81ab033c42780a31cf23b8c121882b0b262124030883e819b0b1c41280cf109e15bc06980a31056033414f8ee30486075413a884881a70b04067884f0146205c06988511dc6090c42484ff0ea212fc12981d5006a2082069c0a3019e16fc3c840cf8586090c2e380cf10a1005e2ba845d002e0a0a051c0a310a2172442540a38146090c16080cf867620b2051c84b102e033c41682430b96213c2b18e050d9218d4423882b01460afc41240cf8676090a066c82b00723f4c42840c9801a1f5a060c279000102fe2058c72804b047c01240a78222029a03bc0771bf102ee12180e7017102b603088be80bf266405689350486158c05d899500be36aa05dcfd5017e20f4056893510020afc00040b9817202ec4cd8801000202fc41e40bb8172171c4cc85c9132a02ec48740b9815a0afc49a40ad855206ec05c887b015a0b1c47640b9848602e441e890f125a081c2e389990ac61b4205cc90f01722654121800d20a23b8c4558a75132502e67ea85bf055206ea056c279015a02e441e40ad815a26642e385cb1336090c4ca82db1e6a1b543258fdd100102b605680bf133502b64968e770d8635e4364863d211222ac060887b015a2002060d051131a0a7c0ea8577121d02fe23e896e80bf1b0c6b2824301ce25bc487805f017e259a02fc24301ce1e1402f847108ee0ea44c78687131902fe12180e7121e090c07382bf0b8e266405dc2230486158c05d8e3f1f7102ee12180e704460a847719033132502e6000880081670f2434e8d6a8163158c2bf907c815b0994103892a802f005c17340ab84220ee2026c04b1c8e0022025c04d009502a60438e231c59029e2c2829a81371414096402d87824132001c003005902660018212812f) (q (ReplayFast.packedGroup 6 0x1ec003803b1c66035c04a80250be63684066403b80ae00c401280d700f6028c05b803b00f205c4038803701c20b5c033405780ee035c03d80072026051c075802f0156039c01b81148077003c061402580f6001c29d803b0112028c012800f81aa061c0cb8b98800f01ec051805f000e01ec03640078062024c06b821d010a01ec05180570016033c0f283d30246027c2d281f9031e061c5958bf1006e08f406281350212024415e80f700ee001c007832f00e2041416b8f4481230d64068836d19160bb46468091015202d2049c07b1bb6012c0514071806e03ca02bc05700f6028c02f807b01460024286807b0146388c0388ddb009501c66f0803100f6028c15e803701b203b403b847d01ed015e03d80310146015c089810b0126028c29d800b0109017e29d8008806f01ec0518037000a017c47f847d11cd017e01b8005006201ec051805f00c30aac4a7405f814605240028e710d8635e444080a1124100de018807b014600dc05f8e710d8635e402f80ff1275017e73886c31af211ec4a78881124100de03d805f0062028c01b88df11de237444080710ca202e43678db31d2a238a01bc03100f6028c73886c90c7a03f449d8061006d029e6d980ba806f028c44d8907006e029c12140fd9ce21b0c6bc8101110211e4486405f81fa00c403d80a3127e23cc02f8e7081fb00c403d80a301fa001423788ef1276040673886c31af203fe440891281fb01ec0518475129e23fc03d80a30062052c01c8e350ca21b3c73840bd8e123cb407e401d8a3a007200cc51d003101ce03980bc81fb372405e40a9815202f2048c51d0121026604c80bc81f7136c05e40ef87ba02f2073c4010179025e04b80bc81b3147408740cd8d3202f2043c087017902de71680bc815b144c05e409589f202f2045c51d075d01de2e480bc80671474253402d8b92006200ec08b003300cc00c8ee3017a22540708005048602b445a4019803a00b42e284d5008200646da80eb000a049a00ccee30b5615240eb80771cea006405d402d81b202f40168243012a094c15f82c1173a21cc150886c812b08c40bb80cc805b00b406c817704620a5471981a8805b03641188177012a02dc05a854900c600b206cc041014503560ca80d8809b05dc02640bd81aa02f41c340d5801a02f6002808a80af05dc02b40af8bae3162005c10d02ee040c1e8800b024e012a03ac44f20e900560888563128e00544eb86f1096d011e08d8454807b16b4440403584d201da019ce79003b164c0198177003a012c2e480fb006a10b412180e701de16442c982bf057601d428d824d0492048429d84991bda031c031827b1b0e363c023840d0cc600f4324817f017901d60bb801d0b92164403a84a70bb501d62a880b6803b164c2a88541005a049c6e88063003a3a5c0578074806b090c2c882c1023a03f408080d5057e03fc2e482a10ad2041c72081cd03aa00d4070411d8582047435a85d30486158c6d58e050b92221208ec2430afa093a077c59301de0b0443f40b7816e38cc6da40ef823a0afc10a851b0b22164c0778913048626bc4778563054217244d88e0f1c8104762c88593122626bc45a803305ba0f6c2e489b081b3064c06c40b7842a02da07cc3370631005e00b80f88237005c1b74117802e132a005c0170015045600b81b68227005c0a04111802e085a087c017210d043600b84348217005c70e4109802e387a083c01713b5041600b87ac8207005c2324101802e247a07fc01711f903f600b89d481ef005c4f140f3802e2532077c017136903b600b898481c3005c46240d7802e0b3a06ac0171111006e00d80a2819f005c23340cd9c66012a064c0170f2100a62d7802881873b345d940c1889603a205fc8ff08f623ba050c26505b60ac204dcc6d03023312023c04718e6102463740958956065c0c38bae812715540c1408b8b9a005e067808b002e1622045c2c90001020e2ca804280ff222c03ec24310e603d443a405b9136016c46340738a4a14a4039407b800200c203ccb87030a06045c24075834201b600480a2807b33b4671803d18c5019e57f8b2502fa2d0a009c0390025011e08780be8083011c006402f8332378a016c11f024a0f340768092805715fc16c807520fd00a60148a5d143a29ec0bc85a909ba13442d58ac7049a2ac411c881d029e207a014c0290a7600a47c482c7000100a60148c93010a00bc0008c9d02720a2c64b81f71672030c13c817700560a943228f30805700bc00080291926021464e828b192e07dc1448b39018609a40158c9f027229741498c531ede3cbc03f802d07a6100c6508ca7008210c2017c0851cea06240514029810a01b46ed8289051609a47b783d30712019c03c900b005e00b418f8029027a3cbc201807f19c2010419482410bc500b66ed8f6f005a3cba014c16d00da02141c48e7502ee376c1458079005e402c0148067051209a418f8139048206ac305857b16ea069c03f8d8480cf019c805406d80da0cd414c818920161a9c13c807a80cf07e414c40298052402c03382910669019e0338029010a01f41458079201607dc144838904f2020c0368f6f011600b418f813d054a190432185e70c2206c47528299043e0352045cf2f0109020e087819e80cf021403e900b051601e40fb82791cea06240368067066901f60428ddb0312) (ReplayFast.packedGroup 5 0xc003800b001e16bc6f88f9f019203c40728037089e0a340088097004a06fc101811108860d2c03f40118176000c0bb8005000e003c6f880130016009c7cf80e5006e003400890131e5200e43244005804e0014020805d000e059403b80191ba23db4009c0510025009e05d8027008236cc0054027804e253c05382ac8053090c0888445008a3a6a013c243022202ec6d98e9b0d8619d46bc8027037a1112013c243022202ec6d985630de6008407a801f84ce14c4143801f00fd008618e8920803b16a4010401b8b0e0d6a006c01b00620074003804700020034060841b033d00761c88019003602ec1f2844f003a028c004844f028e006400d80310b52028c12180390886044427885631b521b0c6bc80611cd2009c0588920804f090c1a6869700b6021c03f4015802a24641338946803b051c01880bb07a6090c0bb8001001a10a40ac84430222032c278859d0ac636a436486cd0c0a00947f8807f018e02340b98175026606ac30485f5007e037c06e8e870029006e22d80ba8033029c03b8019076e036402080a3006200f4027400982ee002401785ab0a76009c15d801d003600b4019802900ea01ca019c17700760022017c01d004a00240bb801b005a16ac15d8031001e1b0473a80631f7602cc017807500e63352013c2bf004d00a63ce8cd4804f006c0198e1b0061006e01680270052006a013c0250052028c021800f1f120afc003802d1bda01940318d8f019202f40c38027032a02bc306886c808700b402180c901dd010e014800700771b040318fcc8067363c0318dec80530afc03d4023879216a413480ad0b2a0ed402180e904e2056404384a2802731dc0c08cce80170594003400982ee001e05180090016001c009800500dd002e016800b20e9008606780288017008428680a300161152010c0070042028c0378008804300841ab80e30006015413480490076134c26f85a90146042c3078f1b011e032407d80f9084639d401986db004604640f382490099012600385a901c600d4001403b9c4601b2019ce7509be049c08f8df9021601ac01980030092009408b403386a209a477d8016801f003c06a8b9f030a3172013c09b030e009a012c2c70582000a00fc2c70005001e025819f0145000e00f8003004a00c4003803b0c9100be0c28b8d02e22bfa003c07b000e000c0518187032e032477180331779001e03d80a3030e001c017807b0146000c0ca8c63007703247718032806f386c0598195005e0e0200fc00700f603947af8df11b1e018c0358ddb000605940518db30116034c01b80d88007009406b807b000e007c04a803b1b1e000c03480808077))) (q (ReplayFast.packedGroup 3 0x243430a800700ba000c121800b01ea028c015800500b63a6c361890d004e110c27885a90d9619a40078eed00b2036c011800d0cee01f2007c005004e090c2218345002a0264052807c8017009c49782430ac6359c365867f1262185405d8243004e001c02e8563125e359c36486cb0cd21b0c6b282ad0006241c21f80a3113624c40058005001e3bb402c8023001a19dc43a400f920e006c4a3400b8006241c33e892f0ebe1d8c2bf83c11b5a0d5c07482c7013a165443a8053011a19dc5a48b5d07260e5c1d58dea800f009c0bb801d001639d405d800304d2001c8098035002e1b040358308801705dc00280270486) (q (ReplayFast.packedGroup 2 0x40038002800b0afc00240078012028a002c00700ba00140138243000604442218563001613c46b3894f12421b0c133800d130e0d14012807f014a0a1c00a81470105003612180050222158c005894f003e2482005c00d0486002c07a800500520084379400d8486002c74d86cb0cfe03d400280270886) (ReplayFast.packedGroup 0 0x31000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22243 : (runProg 6 (evenMask 217) (s22243,get4 s22243 0) p22243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h52 h64 h78 h91 h94 h95 h96 h103 h112 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4861 u48 48) u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5998,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2188,(R Z7066 u52 52),Z2188,Z2188⟩,Z3427⟩,⟨⟨(R u65 Z213 65),(R (R Z5165 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1310 u30 30),(R Z6354 u88 88),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2507,(R (R Z7288 u46 46) u52 52),Z2507,Z2507⟩,Z3763⟩,⟨⟨Z464,Z5411,Z464,Z464⟩,⟨Z1734,Z6723,Z1734,Z1734⟩,⟨(R u53 Z2808 53),(R Z7544 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4182⟩,⟨⟨(R u47 Z712 47),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1974,(R Z6876 u52 52),Z1974,Z1974⟩,(R u57 Z3001 57),(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4930 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u30 30),(R Z6110 u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2236 u111 111),Z7101,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3536⟩,⟨⟨Z281,Z5254,Z281,Z281⟩,⟨Z1398,(R Z6434 u46 46),Z1398,Z1398⟩,⟨Z2661,(R Z7379 u46 46),Z2661,Z2661⟩,Z3828⟩,⟨⟨Z541,(R (R (R Z5493 u48 48) u91 91) u112 112),Z541,Z541⟩,⟨(R Z1817 u103 103),(R Z6749 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R (R Z7641 u52 52) u88 88) u92 92),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z4250⟩,⟨⟨(R (R (R Z755 u80 80) u95 95) u111 111),(R Z5777 u114 114),(R (R (R Z755 u80 80) u95 95) u111 111),(R (R (R Z755 u80 80) u95 95) u111 111)⟩,⟨Z2068,Z6910,Z2068,Z2068⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4658 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5028,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,Z6182,Z1151,Z1151⟩,⟨(R (R Z2293 u112 112) u124 124),Z7152,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3581⟩,⟨⟨(R u4 Z341 4),(R (R Z5294 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z6570 u95 95),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u53 Z2735 53),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3868⟩,⟨⟨(R u68 Z581 68),Z5564,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1864 68),(R (R Z6782 u80 80) u92 92),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2930 121),(R (R Z7723 u46 46) u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4314 u91 91)⟩,⟨⟨Z871,(R (R Z5821 u48 48) u112 112),Z871,Z871⟩,⟨(R u121 Z2112 121),Z6964,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3233 u64 64),Z4708⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5066 u48 48) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,(R Z6294 u80 80),Z1235,Z1235⟩,⟨Z2391,(R (R Z7198 u46 46) u80 80),Z2391,Z2391⟩,Z3641⟩,⟨⟨(R u1 Z398 1),Z5339,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1572,(R Z6657 u46 46),Z1572,Z1572⟩,⟨(R u117 Z2752 117),(R (R Z7470 u46 46) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5687 u48 48) u112 112) u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1949 u46 46),(R Z6833 u92 92),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2946,(R Z7835 u52 52),Z2946,Z2946⟩,(R (R Z4394 u48 48) u112 112)⟩,⟨⟨Z950,(R (R (R Z5851 u48 48) u112 112) u124 124),Z950,Z950⟩,⟨Z2164,(R Z7020 u52 52),Z2164,Z2164⟩,Z3353,(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4884 u48 48) u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R Z6014 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z2194 47),(R (R Z7073 u80 80) u95 95),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3470⟩,⟨⟨Z228,(R (R Z5176 u48 48) u112 112),Z228,Z228⟩,⟨(R u94 Z1320 94),Z6377,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7298 u80 80) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3780⟩,⟨⟨(R Z488 u78 78),(R Z5427 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1761 u114 114),(R Z6727 u46 46),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2818 53),(R Z7572 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4206⟩,⟨⟨Z717,(R (R Z5744 u103 103) u124 124),Z717,Z717⟩,⟨(R u47 Z1982 47),Z6887,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z3012 57),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4954 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 Z1119 94),(R Z6124 u88 88),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2240 u111 111),(R (R Z7114 u46 46) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3545⟩,⟨⟨Z306,(R Z5266 u103 103),Z306,Z306⟩,⟨Z1447,(R Z6469 u88 88),Z1447,Z1447⟩,⟨(R (R Z2714 u114 114) u124 124),(R (R Z7393 u46 46) u52 52),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z3833⟩,⟨⟨Z546,(R Z5502 u91 91),Z546,Z546⟩,⟨(R u4 Z1827 4),(R Z6762 u52 52),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2896 128),(R (R Z7663 u46 46) u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z4266⟩,⟨⟨(R Z780 u48 48),(R (R Z5789 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z2079 u103 103),(R Z6930 u52 52),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R (R Z4664 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5037 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1177 u88 88) u95 95),Z6206,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2320 u46 46),(R Z7163 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3589⟩,⟨⟨(R u4 Z351 4),(R Z5299 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z6593 u52 52) u95 95),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u117 Z2739 117),(R (R Z7439 u80 80) u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3876⟩,⟨⟨Z602,(R (R Z5568 u48 48) u112 112),Z602,Z602⟩,⟨(R u53 Z1883 53),(R (R Z6789 u46 46) u80 80),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 Z2934 121),(R (R Z7785 u52 52) u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨Z888,(R (R (R Z5839 u48 48) u112 112) u114 114),Z888,Z888⟩,⟨(R u121 Z2121 121),(R Z6976 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 (R u96 Z3299 96) 128),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5078,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),(R (R Z6306 u80 80) u92 92),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z7229 u88 88) u95 95),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3675⟩,⟨⟨(R u65 Z422 65),(R Z5369 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u32 32),(R Z6665 u52 52),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u53 Z2757 53),(R (R Z7477 u52 52) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R Z650 u78 78),(R (R Z5691 u48 48) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1957,(R (R Z6852 u46 46) u95 95),Z1957,Z1957⟩,(R u57 Z2950 57),Z4406⟩,⟨⟨(R Z968 u91 91),Z5903,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2175,(R Z7038 u80 80),Z2175,Z2175⟩,Z3373,(R (R Z4769 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4888 u48 48) u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1059 117),Z6050,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 Z2207 47),(R (R Z7080 u52 52) u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3489⟩,⟨⟨Z250,(R (R Z5201 u48 48) u112 112),Z250,Z250⟩,⟨Z1346,(R Z6394 u52 52),Z1346,Z1346⟩,⟨Z2585,(R Z7302 u80 80),Z2585,Z2585⟩,Z3792⟩,⟨⟨Z512,(R (R Z5467 u91 91) u114 114),Z512,Z512⟩,⟨Z1771,(R Z6736 u88 88),Z1771,Z1771⟩,⟨(R u53 Z2822 53),(R Z7582 u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨Z722,(R (R (R Z5768 u48 48) u112 112) u114 114),Z722,Z722⟩,⟨Z2030,Z6896,Z2030,Z2030⟩,(R u121 Z3036 121),(R (R Z4595 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4995 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z6142,Z1129,Z1129⟩,⟨Z2256,(R Z7123 u92 92),Z2256,Z2256⟩,Z3550⟩,⟨⟨(R Z329 u103 103),Z5273,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1470 u30 30),(R (R Z6480 u46 46) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2718 u114 114) u124 124),(R (R Z7407 u46 46) u80 80),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3854⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1848 68),(R Z6768 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R (R Z7676 u52 52) u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z5798 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2083,(R (R Z6935 u80 80) u92 92),Z2083,Z2083⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4670 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5041 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1181 u95 95),(R Z6226 u52 52),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2342 u111 111),(R Z7179 u95 95),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3596⟩,⟨⟨(R u68 Z367 68),Z5305,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1564,Z6610,Z1564,Z1564⟩,⟨(R u117 Z2743 117),(R (R Z7456 u80 80) u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3880⟩,⟨⟨Z615,(R Z5573 u114 114),Z615,Z615⟩,⟨(R u117 Z1905 117),Z6800,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2938 121),(R Z7799 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4362 u91 91)⟩,⟨⟨(R Z915 u114 114),(R (R Z5843 u48 48) u112 112),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u121 Z2128 121),(R Z7003 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319,(R (R Z4740 u78 78) u103 103)⟩⟩,⟨⟨⟨Z175,Z5087,Z175,Z175⟩,⟨(R u121 Z1271 121),(R Z6322 u80 80),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2415 47),(R Z7242 u92 92),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3727⟩,⟨⟨(R u65 Z430 65),Z5389,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z6674 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2761 53),(R Z7506 u88 88),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4134⟩,⟨⟨Z663,(R (R (R Z5718 u48 48) u103 103) u112 112),Z663,Z663⟩,⟨Z1965,Z6863,Z1965,Z1965⟩,(R u57 Z2954 57),(R Z4490 u114 114)⟩,⟨⟨(R u4 Z976 4),Z5964,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2179,(R Z7053 u80 80),Z2179,Z2179⟩,Z3385,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4920,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),Z6070,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2224,Z7089,Z2224,Z2224⟩,Z3503⟩,⟨⟨(R Z275 u78 78),(R Z5218 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1363,Z6418,Z1363,Z1363⟩,⟨Z2647,(R (R Z7334 u88 88) u95 95),Z2647,Z2647⟩,Z3809⟩,⟨⟨Z523,(R (R (R Z5489 u48 48) u91 91) u112 112),Z523,Z523⟩,⟨(R Z1813 u103 103),Z6742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2845 117),(R Z7610 u52 52),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4234⟩,⟨⟨Z742,(R (R Z5772 u48 48) u112 112),Z742,Z742⟩,⟨Z2040,(R Z6902 u80 80),Z2040,Z2040⟩,(R (R Z3074 u52 52) u64 64),(R (R (R Z4649 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5010 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,(R Z6156 u46 46),Z1137,Z1137⟩,⟨Z2270,(R (R Z7141 u46 46) u95 95),Z2270,Z2270⟩,Z3570⟩,⟨⟨Z334,(R (R Z5285 u48 48) u112 112),Z334,Z334⟩,⟨(R u94 Z1479 94),(R Z6510 u92 92),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u53 Z2726 53),(R (R Z7421 u52 52) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3861⟩,⟨⟨(R u4 Z563 4),Z5547,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1857 68),(R Z6775 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2926 57),(R (R Z7708 u46 46) u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2093 57),(R Z6941 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u128 (R u94 Z3197 94) 128),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5046 u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1205,(R Z6260 u95 95),Z1205,Z1205⟩,⟨(R Z2347 u111 111),(R (R Z7190 u80 80) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3611⟩,⟨⟨(R u1 Z389 1),(R Z5311 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1568,Z6634,Z1568,Z1568⟩,⟨(R u117 Z2748 117),(R Z7463 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3884⟩,⟨⟨Z640,(R Z5585 u124 124),Z640,Z640⟩,⟨Z1924,(R Z6814 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2942 121),(R (R Z7813 u46 46) u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4378 u103 103)⟩,⟨⟨Z932,(R (R (R Z5847 u48 48) u112 112) u124 124),Z932,Z932⟩,⟨Z2145,Z7010,Z2145,Z2145⟩,Z3339,(R (R Z4745 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5131 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R (R Z6334 u46 46) u80 80),Z1288,Z1288⟩,⟨(R u47 Z2419 47),(R (R Z7263 u52 52) u95 95),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3738⟩,⟨⟨Z452,(R (R Z5399 u48 48) u112 112),Z452,Z452⟩,⟨Z1712,(R Z6716 u80 80),Z1712,Z1712⟩,⟨(R u117 Z2783 117),(R (R Z7520 u52 52) u92 92),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z4158⟩,⟨⟨Z707,(R (R (R Z5725 u48 48) u103 103) u112 112),Z707,Z707⟩,⟨Z1970,Z6869,Z1970,Z1970⟩,(R u121 Z2982 121),(R Z4538 u103 103)⟩,⟨⟨(R u4 Z987 4),(R Z5982 u88 88),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2184,(R Z7059 u95 95),Z2184,Z2184⟩,Z3418,(R (R Z4812 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4869 u48 48) u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z6002,Z1023,Z1023⟩,⟨Z2189,(R Z7069 u80 80),Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u65 Z214 65),(R (R Z5173 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u30 30),(R Z6358 u92 92),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7294 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3775⟩,⟨⟨Z466,Z5414,Z466,Z466⟩,⟨Z1743,Z6724,Z1743,Z1743⟩,⟨(R u53 Z2809 53),(R Z7553 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4190⟩,⟨⟨Z713,(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),Z713,Z713⟩,⟨Z1975,(R (R Z6879 u46 46) u52 52),Z1975,Z1975⟩,(R u57 Z3002 57),(R (R Z4563 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4936,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),Z6114,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2237 u111 111),(R Z7103 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3539⟩,⟨⟨Z301,(R (R (R Z5261 u48 48) u103 103) u112 112),Z301,Z301⟩,⟨Z1404,(R Z6442 u52 52),Z1404,Z1404⟩,⟨Z2665,(R Z7384 u46 46),Z2665,Z2665⟩,Z3829⟩,⟨⟨(R Z543 u91 91),(R (R Z5494 u91 91) u114 114),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨(R Z2883 u64 64),(R (R Z7655 u88 88) u95 95),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4252⟩,⟨⟨(R (R (R Z756 u80 80) u95 95) u111 111),(R Z5778 u114 114),(R (R (R Z756 u80 80) u95 95) u111 111),(R (R (R Z756 u80 80) u95 95) u111 111)⟩,⟨Z2072,Z6911,Z2072,Z2072⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4661 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5029 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R Z6190 u92 92),Z1153,Z1153⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7156 u52 52),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3582⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6581 u95 95),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u53 Z2736 53),(R (R (R Z7432 u52 52) u80 80) u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3873⟩,⟨⟨(R u68 Z587 68),Z5565,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1871,(R (R Z6784 u80 80) u95 95),Z1871,Z1871⟩,⟨(R u121 Z2931 121),(R (R (R Z7728 u46 46) u52 52) u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨Z877,(R (R Z5822 u48 48) u112 112),Z877,Z877⟩,⟨(R u121 Z2115 121),Z6966,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 Z3242 128),Z4714⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5070 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),(R Z6298 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2396 u78 78) u112 112),(R (R Z7200 u52 52) u80 80),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),(R (R Z5356 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1573,(R Z6658 u46 46),Z1573,Z1573⟩,⟨(R u53 Z2754 53),(R (R Z7472 u52 52) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z3988 u78 78)⟩,⟨⟨(R Z647 u78 78),(R (R Z5688 u48 48) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1952,(R (R Z6835 u46 46) u92 92),Z1952,Z1952⟩,⟨(R u57 Z2947 57),(R (R Z7838 u46 46) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4395 u48 48) u112 112)⟩,⟨⟨Z956,(R (R Z5852 u48 48) u112 112),Z956,Z956⟩,⟨Z2166,(R Z7023 u46 46),Z2166,Z2166⟩,Z3355,(R Z4752 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4885 u48 48) u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R Z6016 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u47 Z2196 47),(R Z7076 u80 80),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3471⟩,⟨⟨Z242,(R (R Z5177 u48 48) u112 112),Z242,Z242⟩,⟨(R u94 Z1331 94),Z6378,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7299 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨(R Z491 u78 78),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1762 u114 114),(R Z6733 u80 80),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2819 53),(R (R Z7574 u46 46) u88 88),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4210 u103 103)⟩,⟨⟨(R u47 Z718 47),(R (R Z5751 u103 103) u124 124),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u47 Z1986 47),Z6888,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z3013 57),Z4586⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u94 Z1120 94),(R Z6126 u92 92),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2241 u111 111),(R (R Z7116 u52 52) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3546⟩,⟨⟨Z315,(R (R Z5270 u48 48) u112 112),Z315,Z315⟩,⟨Z1458,(R Z6470 u88 88),Z1458,Z1458⟩,⟨(R Z2715 u114 114),(R (R Z7399 u80 80) u88 88),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3835⟩,⟨⟨(R u4 Z548 4),(R (R Z5503 u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1831 4),(R Z6764 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2899 128),(R (R Z7669 u46 46) u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩,(R Z4270 u103 103)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5795,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6932 u80 80),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5038 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1178 u88 88),Z6210,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2326,(R (R Z7168 u46 46) u52 52),Z2326,Z2326⟩,Z3591⟩,⟨⟨(R u4 Z352 4),(R Z5301 u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z6594 u52 52) u95 95),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u117 Z2740 117),(R (R (R Z7440 u46 46) u80 80) u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3877⟩,⟨⟨Z603,(R (R (R Z5569 u48 48) u112 112) u124 124),Z603,Z603⟩,⟨(R u53 Z1885 53),(R (R Z6791 u52 52) u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2935 121),(R (R Z7787 u46 46) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4346 u91 91) u114 114)⟩,⟨⟨Z911,(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),Z911,Z911⟩,⟨(R u121 Z2123 121),(R (R Z6978 u46 46) u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 (R u96 Z3305 96) 128),Z4730⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5080,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),(R (R Z6314 u80 80) u95 95),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2412 47),(R Z7232 u88 88),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3691⟩,⟨⟨(R u65 Z424 65),(R Z5372 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,(R Z6666 u52 52),Z1659,Z1659⟩,⟨(R u53 Z2758 53),(R (R Z7479 u46 46) u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4122⟩,⟨⟨Z653,(R (R Z5692 u48 48) u112 112),Z653,Z653⟩,⟨Z1959,(R (R Z6854 u52 52) u95 95),Z1959,Z1959⟩,(R u57 Z2951 57),Z4414⟩,⟨⟨(R Z969 u91 91),Z5923,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2176,(R Z7042 u92 92),Z2176,Z2176⟩,Z3376,(R (R (R Z4777 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4902 u78 78) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),(R Z6054 u88 88),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2217,(R Z7083 u88 88),Z2217,Z2217⟩,Z3495⟩,⟨⟨Z251,Z5207,Z251,Z251⟩,⟨Z1347,(R Z6402 u88 88),Z1347,Z1347⟩,⟨(R Z2634 u52 52),(R (R Z7303 u46 46) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3801⟩,⟨⟨Z514,(R (R (R Z5474 u48 48) u91 91) u112 112),Z514,Z514⟩,⟨Z1782,(R Z6737 u92 92),Z1782,Z1782⟩,⟨(R u117 Z2833 117),(R (R Z7586 u52 52) u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R u47 Z723 47),(R (R Z5769 u48 48) u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z2031,(R Z6897 u46 46),Z2031,Z2031⟩,(R u121 Z3037 121),(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5005 u48 48) u103 103) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1131,Z6146,Z1131,Z1131⟩,⟨(R Z2264 u48 48),(R (R Z7124 u46 46) u92 92),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3551⟩,⟨⟨(R Z330 u103 103),Z5275,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1471 u30 30),(R (R Z6486 u52 52) u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u53 Z2721 53),(R (R Z7409 u52 52) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3858⟩,⟨⟨(R u4 Z557 4),(R Z5540 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1851 68),(R Z6770 u95 95),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2918 57),(R (R Z7699 u92 92) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4287 u48 48) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),(R (R Z6937 u80 80) u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4671 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5042 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,(R Z6234 u80 80),Z1186,Z1186⟩,⟨(R Z2344 u111 111),(R Z7184 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3606⟩,⟨⟨(R u68 Z373 68),(R Z5307 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1565,(R Z6614 u46 46),Z1565,Z1565⟩,⟨(R u117 Z2744 117),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3881⟩,⟨⟨Z637,(R Z5576 u114 114),Z637,Z637⟩,⟨(R u117 Z1907 117),Z6801,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2939 121),(R Z7801 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4366 u91 91)⟩,⟨⟨(R Z916 u114 114),(R (R (R Z5844 u48 48) u112 112) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2136,(R (R Z7005 u46 46) u95 95),Z2136,Z2136⟩,Z3331,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z6326 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2416 47),(R Z7243 u92 92),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3729⟩,⟨⟨(R u65 Z431 65),(R (R Z5390 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z6682 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2762 53),(R (R Z7508 u46 46) u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4142⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5719 u103 103) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1966,Z6864,Z1966,Z1966⟩,(R u57 Z2955 57),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z978 4),Z5966,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2180,Z7055,Z2180,Z2180⟩,Z3388,(R (R Z4804 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4922 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z6086 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2225,(R Z7091 u46 46),Z2225,Z2225⟩,Z3530⟩,⟨⟨(R Z276 u78 78),(R (R Z5228 u48 48) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1364,Z6422,Z1364,Z1364⟩,⟨Z2648,(R (R Z7339 u46 46) u88 88),Z2648,Z2648⟩,Z3823⟩,⟨⟨Z526,(R (R (R Z5490 u48 48) u91 91) u112 112),Z526,Z526⟩,⟨(R Z1814 u103 103),Z6743,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2847 117),(R Z7619 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4238⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R Z5773 u48 48) u112 112),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨Z2046,(R Z6905 u88 88),Z2046,Z2046⟩,(R Z3075 u64 64),(R (R (R Z4650 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5011 u103 103),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1138,(R Z6162 u52 52),Z1138,Z1138⟩,⟨Z2272,(R (R Z7143 u52 52) u95 95),Z2272,Z2272⟩,Z3574⟩,⟨⟨(R u4 Z335 4),Z5291,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u94 Z1481 94),(R Z6514 u92 92),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u53 Z2729 53),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3862⟩,⟨⟨(R u4 Z564 4),(R (R Z5552 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1859 68),(R Z6777 u52 52),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2927 57),(R Z7713 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4306⟩,⟨⟨(R u65 Z851 65),(R (R Z5818 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),(R (R Z6942 u46 46) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 (R u94 Z3199 94) 128),Z4702⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5054 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1206 u32 32),Z6262,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2379,(R (R Z7191 u80 80) u92 92),Z2379,Z2379⟩,Z3613⟩,⟨⟨(R u1 Z392 1),Z5312,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1569,(R Z6638 u46 46),Z1569,Z1569⟩,⟨(R u117 Z2749 117),(R (R Z7466 u52 52) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3886⟩,⟨⟨Z641,Z5586,Z641,Z641⟩,⟨Z1931,(R Z6823 u88 88),Z1931,Z1931⟩,⟨(R u121 Z2943 121),(R Z7819 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4382⟩,⟨⟨Z935,(R (R Z5848 u48 48) u112 112),Z935,Z935⟩,⟨Z2151,(R Z7012 u46 46),Z2151,Z2151⟩,Z3341,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5150 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1291,(R (R Z6336 u46 46) u80 80),Z1291,Z1291⟩,⟨(R u47 Z2420 47),Z7272,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3739⟩,⟨⟨Z459,(R (R (R Z5400 u48 48) u112 112) u124 124),Z459,Z459⟩,⟨Z1718,Z6718,Z1718,Z1718⟩,⟨(R u117 Z2789 117),(R Z7533 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R u47 Z709 47),(R Z5731 u103 103),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1971,(R Z6870 u46 46),Z1971,Z1971⟩,(R (R Z2998 u114 114) u124 124),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u68 Z999 68),(R Z5984 u88 88),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2185,Z7062,Z2185,Z2185⟩,Z3422,(R (R (R Z4819 u48 48) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4876 u48 48) u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),Z6006,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2191,(R (R Z7070 u80 80) u88 88),Z2191,Z2191⟩,Z3456⟩,⟨⟨(R u65 Z218 65),(R (R Z5174 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1313 u30 30),(R Z6366 u95 95),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7295 u80 80) u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3776⟩,⟨⟨Z476,(R Z5416 u124 124),Z476,Z476⟩,⟨Z1749,Z6725,Z1749,Z1749⟩,⟨(R u53 Z2810 53),(R Z7555 u52 52),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4194 u91 91)⟩,⟨⟨(R u47 Z714 47),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1976,Z6884,Z1976,Z1976⟩,(R u57 Z3003 57),(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4945 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1107 94),Z6118,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2238 u111 111),(R Z7105 u52 52),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3540⟩,⟨⟨Z302,(R Z5263 u103 103),Z302,Z302⟩,⟨(R Z1415 u32 32),(R (R Z6450 u88 88) u92 92),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2699,(R Z7386 u52 52),Z2699,Z2699⟩,Z3830⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5496 u91 91) u114 114) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1822 4),(R Z6755 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2890 128),(R (R (R Z7656 u46 46) u88 88) u95 95),(R u128 Z2890 128),(R u128 Z2890 128)⟩,(R Z4254 u91 91)⟩,⟨⟨(R (R Z757 u95 95) u111 111),Z5784,(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6917 u80 80),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4662 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5035,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R Z6198 u95 95),Z1155,Z1155⟩,⟨Z2295,(R Z7159 u46 46),Z2295,Z2295⟩,Z3583⟩,⟨⟨(R u4 Z346 4),(R (R Z5296 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u94 Z1533 94),(R (R Z6585 u46 46) u95 95),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u117 Z2737 117),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3874⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R (R Z5566 u48 48) u112 112) u114 114),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u53 Z1874 53),(R Z6787 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2932 121),(R (R Z7772 u46 46) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4330 u91 91)⟩,⟨⟨Z882,(R Z5836 u124 124),Z882,Z882⟩,⟨(R u121 Z2117 121),(R Z6967 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3263 u95 95) u111 111),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5071,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R (R Z6302 u80 80) u88 88),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z7206 u95 95),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,Z3651⟩,⟨⟨(R u65 Z418 65),(R Z5363 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u32 32),(R Z6659 u46 46),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u53 Z2755 53),(R Z7474 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R (R Z4023 u48 48) u78 78) u112 112)⟩,⟨⟨(R Z648 u78 78),(R (R Z5689 u48 48) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1954,(R (R Z6837 u52 52) u92 92),Z1954,Z1954⟩,(R u57 Z2948 57),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R Z964 u91 91),(R Z5855 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2173,(R Z7025 u52 52),Z2173,Z2173⟩,Z3357,(R (R Z4753 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R Z6022 u52 52),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2198,(R Z7077 u80 80),Z2198,Z2198⟩,Z3472⟩,⟨⟨Z248,(R Z5191 u124 124),Z248,Z248⟩,⟨(R Z1338 u92 92),Z6379,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2581 u52 52),(R Z7300 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3787⟩,⟨⟨(R Z492 u78 78),(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1763 u114 114),Z6734,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2820 53),(R (R Z7576 u52 52) u88 88),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4214⟩,⟨⟨(R u47 Z720 47),(R (R Z5754 u48 48) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u47 Z1988 47),(R Z6892 u95 95),(R u47 Z1988 47),(R u47 Z1988 47)⟩,(R u57 Z3014 57),(R (R Z4593 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4972 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u94 Z1122 94),(R Z6134 u95 95),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2242,(R (R Z7119 u92 92) u95 95),Z2242,Z2242⟩,Z3547⟩,⟨⟨Z321,(R Z5271 u114 114),Z321,Z321⟩,⟨Z1461,(R Z6471 u88 88),Z1461,Z1461⟩,⟨(R (R Z2716 u114 114) u124 124),(R (R Z7402 u80 80) u95 95),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3837⟩,⟨⟨(R u4 Z551 4),(R Z5504 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1833 4),Z6766,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2902 128),(R (R Z7671 u52 52) u88 88),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z4274⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R (R Z5796 u48 48) u112 112) u114 114),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6933 u80 80),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,Z3158,(R (R Z4667 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5039 u48 48) u112 112) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6214,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2328,(R Z7173 u80 80),Z2328,Z2328⟩,Z3593⟩,⟨⟨(R u4 Z353 4),(R Z5302 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u94 Z1544 94),Z6602,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u117 Z2741 117),(R (R (R Z7442 u52 52) u80 80) u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3878⟩,⟨⟨Z607,(R (R Z5570 u48 48) u112 112),Z607,Z607⟩,⟨(R u53 Z1887 53),(R Z6797 u95 95),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2936 121),(R (R (R Z7792 u46 46) u52 52) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4354 u91 91)⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5841 u48 48) u112 112) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u121 Z2125 121),(R (R Z6980 u52 52) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z4736 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5081 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R (R Z6316 u80 80) u95 95),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2413 47),(R (R Z7239 u92 92) u95 95),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3696⟩,⟨⟨(R u65 Z427 65),(R (R Z5375 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z6667 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2759 53),(R (R Z7481 u52 52) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4126⟩,⟨⟨Z654,(R Z5696 u114 114),Z654,Z654⟩,⟨Z1961,Z6856,Z1961,Z1961⟩,(R u57 Z2952 57),Z4418⟩,⟨⟨Z970,Z5958,Z970,Z970⟩,⟨Z2177,(R Z7049 u46 46),Z2177,Z2177⟩,Z3378,(R Z4783 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4906 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R Z6058 u92 92),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2219,(R Z7086 u95 95),Z2219,Z2219⟩,Z3498⟩,⟨⟨Z264,(R (R (R Z5215 u48 48) u91 91) u112 112),Z264,Z264⟩,⟨Z1349,(R Z6406 u92 92),Z1349,Z1349⟩,⟨(R Z2635 u52 52),(R (R Z7305 u52 52) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩,⟨⟨Z515,(R (R (R Z5481 u48 48) u91 91) u112 112),Z515,Z515⟩,⟨Z1787,(R Z6739 u95 95),Z1787,Z1787⟩,⟨(R u117 Z2836 117),(R Z7599 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u47 Z724 47),(R (R Z5770 u48 48) u112 112),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z2033,(R Z6899 u52 52),Z2033,Z2033⟩,(R u121 Z3039 121),(R (R Z4622 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5007 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z6150,Z1134,Z1134⟩,⟨(R Z2267 u48 48),(R (R Z7126 u52 52) u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3566⟩,⟨⟨(R Z332 u103 103),(R (R Z5278 u48 48) u112 112),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1472 u30 30),(R (R Z6498 u92 92) u95 95),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u53 Z2722 53),(R (R Z7414 u80 80) u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3859⟩,⟨⟨(R u4 Z560 4),(R (R Z5544 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1853 68),Z6773,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2920 57),(R (R (R Z7701 u46 46) u92 92) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4290 u114 114)⟩,⟨⟨(R u65 Z843 65),(R (R Z5800 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z6939 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4672 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5044 u114 114) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),(R Z6236 u80 80),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2345 u111 111),(R Z7186 u52 52),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3609⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z5308,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1566,(R Z6622 u52 52),Z1566,Z1566⟩,⟨(R u117 Z2745 117),(R (R (R Z7459 u52 52) u80 80) u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3882⟩,⟨⟨Z638,(R Z5581 u124 124),Z638,Z638⟩,⟨(R u117 Z1914 117),(R Z6802 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2940 121),(R Z7806 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4368 u91 91)⟩,⟨⟨Z917,(R (R Z5845 u48 48) u112 112),Z917,Z917⟩,⟨Z2138,(R (R Z7007 u52 52) u95 95),Z2138,Z2138⟩,Z3333,(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5108 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R Z6329 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2417 47),(R (R Z7246 u52 52) u92 92),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3733⟩,⟨⟨Z440,(R (R (R Z5397 u48 48) u112 112) u114 114),Z440,Z440⟩,⟨(R u65 Z1700 65),(R (R Z6694 u46 46) u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2763 53),(R (R Z7510 u52 52) u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4146 u103 103)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5723 u103 103),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1968,(R Z6865 u46 46),Z1968,Z1968⟩,(R u121 Z2978 121),(R (R (R Z4526 u48 48) u103 103) u112 112)⟩,⟨⟨(R u4 Z982 4),(R Z5970 u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2181,(R Z7056 u88 88),Z2181,Z2181⟩,Z3413,(R (R Z4805 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4923,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z6088 u46 46),Z1076,Z1076⟩,⟨Z2230,(R Z7093 u52 52),Z2230,Z2230⟩,Z3531⟩,⟨⟨(R Z279 u78 78),Z5234,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1365,Z6426,Z1365,Z1365⟩,⟨Z2649,(R (R Z7349 u46 46) u92 92),Z2649,Z2649⟩,Z3826⟩,⟨⟨Z532,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),Z532,Z532⟩,⟨Z1815,(R Z6744 u46 46),Z1815,Z1815⟩,⟨Z2859,(R (R Z7637 u88 88) u92 92),Z2859,Z2859⟩,(R Z4242 u124 124)⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z5774 u114 114),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z2053,(R Z6906 u92 92),Z2053,Z2053⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4651 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5014 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1143,(R Z6174 u80 80),Z1143,Z1143⟩,⟨(R (R Z2289 u112 112) u124 124),Z7146,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3575⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5292 u48 48) u112 112) u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u95 95),(R (R Z6518 u46 46) u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u53 Z2731 53),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3864⟩,⟨⟨(R u4 Z566 4),Z5557,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1860 68),(R Z6780 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2928 57),(R (R Z7719 u46 46) u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4310⟩,⟨⟨Z859,(R (R Z5819 u48 48) u112 112),Z859,Z859⟩,⟨(R u57 Z2097 57),(R (R Z6944 u52 52) u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u128 (R u94 Z3200 94) 128),Z4703⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5055 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R Z6280 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2380,(R (R Z7193 u80 80) u95 95),Z2380,Z2380⟩,Z3620⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1570,(R Z6646 u52 52),Z1570,Z1570⟩,⟨(R u117 Z2750 117),(R Z7468 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3982 u78 78)⟩,⟨⟨Z644,(R (R Z5665 u48 48) u112 112),Z644,Z644⟩,⟨Z1937,(R (R Z6825 u46 46) u88 88),Z1937,Z1937⟩,⟨(R u121 Z2944 121),(R Z7821 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4390⟩,⟨⟨Z938,(R (R Z5849 u48 48) u112 112),Z938,Z938⟩,⟨(R Z2159 u46 46),(R Z7014 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3351,(R (R Z4748 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5151 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,(R (R Z6342 u52 52) u80 80),Z1302,Z1302⟩,⟨(R u47 Z2421 47),(R Z7279 u46 46),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3756⟩,⟨⟨Z461,(R (R Z5401 u48 48) u112 112),Z461,Z461⟩,⟨Z1726,(R Z6719 u88 88),Z1726,Z1726⟩,⟨Z2806,(R (R Z7535 u46 46) u95 95),Z2806,Z2806⟩,(R Z4166 u114 114)⟩,⟨⟨Z710,(R (R (R (R Z5732 u48 48) u103 103) u112 112) u114 114),Z710,Z710⟩,⟨Z1972,(R Z6872 u52 52),Z1972,Z1972⟩,Z2999,(R Z4546 u103 103)⟩,⟨⟨(R u68 Z1006 68),(R Z5986 u92 92),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2186,Z7063,Z2186,Z2186⟩,Z3424,(R (R (R Z4842 u48 48) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z4883 u48 48) u78 78) u112 112) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),Z6010,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2193,(R (R Z7071 u80 80) u92 92),Z2193,Z2193⟩,Z3469⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u94 Z1319 94),Z6370,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7296 u80 80) u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3778⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5424 u48 48) u91 91) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1760,Z6726,Z1760,Z1760⟩,⟨(R u53 Z2817 53),(R (R Z7562 u46 46) u52 52),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4198⟩,⟨⟨(R u47 Z715 47),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u47 Z1979 47),(R Z6886 u80 80),(R u47 Z1979 47),(R u47 Z1979 47)⟩,(R u57 Z3010 57),(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4951,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1110 94),(R Z6122 u88 88),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2239,(R Z7112 u88 88),Z2239,Z2239⟩,Z3543⟩,⟨⟨Z303,(R (R Z5265 u103 103) u124 124),Z303,Z303⟩,⟨(R Z1420 u32 32),(R Z6462 u88 88),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7388 u46 46),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,Z3832⟩,⟨⟨(R Z545 u91 91),(R (R Z5497 u91 91) u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1825 4),(R Z6760 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2893 128),(R (R (R Z7658 u52 52) u88 88) u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z4258⟩,⟨⟨(R Z779 u32 32),(R Z5787 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6923 u95 95),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 (R u117 Z3142 117) 121),(R (R (R Z4663 u48 48) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5036 u48 48) u112 112) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6202,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u47 Z2310 47),(R Z7161 u52 52),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3586⟩,⟨⟨(R u4 Z347 4),(R (R Z5297 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z6588 u46 46) u95 95),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u117 Z2738 117),(R (R Z7438 u80 80) u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3875⟩,⟨⟨Z599,(R (R Z5567 u48 48) u112 112),Z599,Z599⟩,⟨(R u53 Z1879 53),(R Z6788 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2933 121),(R (R Z7778 u46 46) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨Z885,(R (R (R Z5838 u48 48) u112 112) u114 114),Z885,Z885⟩,⟨(R u121 Z2119 121),(R (R Z6973 u88 88) u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u96 Z3294 96) 128),(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5072,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),(R (R Z6304 u80 80) u88 88),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2398 u78 78) u112 112),Z7221,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3674⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5366 u48 48) u103 103) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1577 u32 32),(R Z6660 u46 46),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u53 Z2756 53),(R (R Z7475 u46 46) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4042 u78 78)⟩,⟨⟨(R Z649 u78 78),(R (R (R Z5690 u48 48) u112 112) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1955,(R Z6850 u95 95),Z1955,Z1955⟩,(R u57 Z2949 57),(R Z4398 u114 114)⟩,⟨⟨(R Z967 u91 91),(R (R Z5860 u114 114) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2174,(R (R Z7032 u46 46) u52 52),Z2174,Z2174⟩,Z3359,(R (R (R Z4761 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4887 u48 48) u78 78) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1058 117),(R Z6042 u80 80),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z2200 47),(R (R Z7078 u46 46) u80 80),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3488⟩,⟨⟨Z249,Z5194,Z249,Z249⟩,⟨Z1343,(R Z6386 u46 46),Z1343,Z1343⟩,⟨(R Z2582 u52 52),(R Z7301 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3789⟩,⟨⟨Z493,(R (R (R Z5466 u48 48) u91 91) u112 112),Z493,Z493⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,⟨(R u53 Z2821 53),(R (R Z7579 u92 92) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4222⟩,⟨⟨(R u47 Z721 47),(R (R Z5761 u48 48) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u47 Z1995 47),Z6895,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z3015 57),(R (R Z4594 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4978,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1125 u88 88),Z6138,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2245,(R Z7122 u92 92),Z2245,Z2245⟩,Z3548⟩,⟨⟨Z328,Z5272,Z328,Z328⟩,⟨(R Z1469 u30 30),(R (R Z6478 u46 46) u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2717 u124 124),(R Z7405 u80 80),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3841⟩,⟨⟨(R u4 Z554 4),(R (R Z5525 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u4 Z1836 4),(R Z6767 u88 88),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2908 u88 88),(R (R Z7674 u46 46) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z4282⟩,⟨⟨Z811,(R (R Z5797 u48 48) u112 112),Z811,Z811⟩,⟨(R Z2082 u112 112),(R (R Z6934 u80 80) u88 88),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4669 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5040 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z6218 u46 46),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2330,(R Z7176 u88 88),Z2330,Z2330⟩,Z3594⟩,⟨⟨(R u68 Z361 68),Z5303,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z6606,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u117 Z2742 117),(R (R Z7455 u80 80) u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3879⟩,⟨⟨Z609,(R (R Z5571 u48 48) u112 112),Z609,Z609⟩,⟨(R u117 Z1903 117),Z6799,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2937 121),Z7797,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5842 u48 48) u112 112) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u121 Z2126 121),(R Z6986 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5084,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z6318 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2414 47),(R Z7241 u92 92),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3710⟩,⟨⟨(R u65 Z428 65),(R (R Z5383 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z6673 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2760 53),(R (R (R Z7484 u46 46) u52 52) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4130 u91 91)⟩,⟨⟨Z657,(R (R (R Z5710 u48 48) u103 103) u112 112),Z657,Z657⟩,⟨Z1963,(R Z6861 u52 52),Z1963,Z1963⟩,(R u57 Z2953 57),(R (R Z4486 u48 48) u112 112)⟩,⟨⟨(R u4 Z973 4),Z5962,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2178,(R Z7051 u52 52),Z2178,Z2178⟩,Z3382,(R (R (R Z4792 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4914 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R Z6066 u95 95),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2223,Z7087,Z2223,Z2223⟩,Z3501⟩,⟨⟨Z270,(R Z5217 u91 91),Z270,Z270⟩,⟨Z1358,(R Z6414 u95 95),Z1358,Z1358⟩,⟨Z2639,(R Z7316 u46 46),Z2639,Z2639⟩,Z3806⟩,⟨⟨Z518,(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114),Z518,Z518⟩,⟨Z1805,Z6740,Z1805,Z1805⟩,⟨(R u117 Z2843 117),(R (R Z7601 u46 46) u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u47 Z725 47),(R (R (R Z5771 u48 48) u112 112) u124 124),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z2034,Z6901,Z2034,Z2034⟩,(R (R Z3073 u52 52) u64 64),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5009 u103 103) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R Z6154 u46 46),Z1135,Z1135⟩,⟨(R Z2268 u48 48),(R Z7139 u95 95),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3568⟩,⟨⟨(R Z333 u103 103),Z5283,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1473,(R Z6502 u92 92),Z1473,Z1473⟩,⟨(R u53 Z2725 53),(R (R Z7419 u46 46) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3860⟩,⟨⟨(R u4 Z561 4),(R Z5545 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1854 68),Z6774,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2922 57),(R (R (R Z7703 u52 52) u92 92) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4298⟩,⟨⟨(R u65 Z845 65),(R (R Z5801 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2091 57),(R Z6940 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3183 u30 30) u46 46),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5045 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1204 u32 32),Z6242,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2346,(R Z7188 u80 80),Z2346,Z2346⟩,Z3610⟩,⟨⟨Z387,(R Z5310 u124 124),Z387,Z387⟩,⟨Z1567,Z6630,Z1567,Z1567⟩,⟨(R u117 Z2747 117),(R Z7462 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3883⟩,⟨⟨Z639,Z5582,Z639,Z639⟩,⟨(R u117 Z1917 117),(R Z6809 u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2941 121),(R Z7810 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4374⟩,⟨⟨Z926,(R (R Z5846 u48 48) u112 112),Z926,Z926⟩,⟨Z2140,Z7009,Z2140,Z2140⟩,Z3337,(R (R (R Z4744 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5114,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),(R Z6330 u80 80),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2418 47),(R Z7259 u95 95),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3737⟩,⟨⟨Z446,(R (R Z5398 u48 48) u112 112),Z446,Z446⟩,⟨Z1706,Z6713,Z1706,Z1706⟩,⟨(R u117 Z2782 117),(R (R Z7518 u46 46) u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4150⟩,⟨⟨Z705,(R Z5724 u103 103),Z705,Z705⟩,⟨Z1969,(R Z6867 u52 52),Z1969,Z1969⟩,(R u121 Z2979 121),(R (R (R Z4528 u48 48) u103 103) u112 112)⟩,⟨⟨(R u4 Z984 4),Z5974,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2183,(R Z7057 u92 92),Z2183,Z2183⟩,Z3417,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4929,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z6106,Z1088,Z1088⟩,⟨Z2235,(R Z7098 u95 95),Z2235,Z2235⟩,Z3534⟩,⟨⟨(R Z280 u78 78),(R (R Z5251 u48 48) u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1367,Z6430,Z1367,Z1367⟩,⟨Z2660,(R (R Z7366 u46 46) u95 95),Z2660,Z2660⟩,Z3827⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1816 u103 103),(R Z6746 u52 52),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R (R Z7639 u46 46) u88 88) u92 92),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z4246⟩,⟨⟨(R (R (R Z754 u80 80) u95 95) u111 111),(R Z5775 u114 114),(R (R (R Z754 u80 80) u95 95) u111 111),(R (R (R Z754 u80 80) u95 95) u111 111)⟩,⟨(R Z2056 u48 48),(R Z6908 u95 95),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4652 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5022 u48 48) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z6178,Z1146,Z1146⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z7150 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3579⟩,⟨⟨(R u4 Z340 4),(R (R Z5293 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z6526 u52 52) u92 92),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u53 Z2732 53),(R (R Z7428 u80 80) u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3866⟩,⟨⟨(R u68 Z574 68),(R (R Z5559 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1862 68),(R (R Z6781 u80 80) u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2929 57),(R (R Z7721 u52 52) u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4312⟩,⟨⟨Z864,(R (R (R Z5820 u48 48) u112 112) u124 124),Z864,Z864⟩,⟨(R u57 Z2099 57),Z6953,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3211,Z4706⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5061,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R Z6286 u52 52),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2382,(R Z7196 u80 80),Z2382,Z2382⟩,Z3637⟩,⟨⟨(R u1 Z396 1),(R (R Z5333 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1571,Z6654,Z1571,Z1571⟩,⟨(R u117 Z2751 117),(R Z7469 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3984 u78 78)⟩,⟨⟨Z645,(R (R Z5673 u48 48) u112 112),Z645,Z645⟩,⟨(R Z1948 u46 46),(R (R Z6827 u52 52) u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z7828 u46 46) u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4393 u48 48) u112 112)⟩,⟨⟨Z944,(R (R (R Z5850 u48 48) u112 112) u124 124),Z944,Z944⟩,⟨Z2163,(R Z7018 u46 46),Z2163,Z2163⟩,Z3352,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5158 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1308,Z6350,Z1308,Z1308⟩,⟨(R (R u47 Z2424 47) u48 48),(R Z7281 u52 52),(R (R u47 Z2424 47) u48 48),(R (R u47 Z2424 47) u48 48)⟩,Z3757⟩,⟨⟨Z462,(R (R Z5402 u48 48) u112 112),Z462,Z462⟩,⟨Z1729,(R Z6722 u95 95),Z1729,Z1729⟩,⟨(R u53 Z2807 53),(R (R Z7537 u52 52) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4174⟩,⟨⟨Z711,(R (R (R Z5733 u48 48) u103 103) u112 112),Z711,Z711⟩,⟨Z1973,(R Z6874 u46 46),Z1973,Z1973⟩,(R u57 Z3000 57),(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z5994 u95 95),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2187,(R Z7064 u46 46),Z2187,Z2187⟩,Z3425,(R (R (R (R Z4852 u48 48) u78 78) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22243 ok22243)
