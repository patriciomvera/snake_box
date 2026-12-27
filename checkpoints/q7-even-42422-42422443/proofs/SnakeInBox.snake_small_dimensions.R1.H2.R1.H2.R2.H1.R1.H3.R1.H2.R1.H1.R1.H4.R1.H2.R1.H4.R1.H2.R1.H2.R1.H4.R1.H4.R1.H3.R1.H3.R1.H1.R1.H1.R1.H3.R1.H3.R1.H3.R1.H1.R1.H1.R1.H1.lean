import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s29503 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 15435874358) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 117655261102166) (lf 7047094345) (lf 7047094345)) (node (lf 15638241449) (lf 118759604551736) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 13825515598) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 138553901154406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 1044959919126413348) (lf 131406606491847) (lf 131406606491847)) (node (lf 974965) (lf 7010609521500759752752) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 1135006071070359604) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 7516930092) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 1153025967607234572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347516)) (node (node (lf 52231030431771) (lf 1144052852743716988) (lf 52231030431771) (lf 52231030431771)) (node (lf 139650796044446) (lf 7516930102) (lf 139650796044446) (lf 139650796044446)) (node (lf 105784551419033653416149022) (lf 96767089967126) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 116561923440716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 1144052852273938522) (lf 13893214411) (lf 13893214411)) (node (lf 1941675) (lf 127556100358206) (lf 1941675) (lf 1941675))) (node (node (lf 112709673787531) (lf 17046757502) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879645328) (lf 9297996769550045495326) (lf 11879645328) (lf 11879645328)) (node (lf 62128917192777) (lf 1022420481854636088) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 1153035865627951152) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 954865384510095418) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911276715) (lf 9371783754641110941742) (lf 105015911276715) (lf 105015911276715)) (node (lf 999917328870719638) (lf 122055320911886) (lf 999917328870719638) (lf 999917328870719638)) (lf 140203773386943)) (node (node (lf 855771350710796430) (lf 12080021548) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624713411) (lf 954865383100809274) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 6936804516513626652694) (lf 827491) (lf 827491)) (lf 3473717))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 33538124849165) (lf 138552290541646) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1022413882368851988) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 127558247841886) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124955787) (lf 113258623778860) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 954858784151683116) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 7674485122781442850828) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1153043563148984382) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 113258758094926) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 95665028595758) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 90169885884436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260681)) (node (node (lf 88253503491431971867082756) (lf 102266258800686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 1153018271965249562) (lf 130307497435301) (lf 130307497435301)) (lf 3408193))) (node (node (node (lf 1187973) (lf 360453) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 139652339056726) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 16845865020) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 1153025969217847332) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 963882476215304236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 127552744914956) (lf 117112149942421) (lf 117112149942421)) (lf 17248887001)) (node (node (lf 50031738707987) (lf 125353386082394) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341871) (lf 9298086853637220974644) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034719) (lf 1153018271562596372) (lf 53332690034719) (lf 53332690034719)) (lf 3277077)) (node (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 113256140849230) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999206) (lf 122056931524646) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3178833)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 112162668904506) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 117655261151318) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 104466221613116) (lf 1007725) (lf 1007725))) (node (node (lf 10403045515) (lf 1106010) (lf 10403045515) (lf 10403045515)) (node (lf 3288719405) (lf 139654889193596) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 1022425978204897318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 7674701315354766327856) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 116557158711350) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 139646433230892) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441748167) (lf 1153049057351761932) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345131196)) (node (node (lf 52231030431759) (lf 10603642910) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228358193) (lf 1135033558256894006) (lf 4228358193) (lf 4228358193)) (node (lf 140202699579551) (lf 107762206408726) (lf 140202699579551) (lf 140202699579551)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 125358016593996) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1135032458745348196) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 122058944790596) (lf 1958059) (lf 1958059))) (node (node (lf 112159850864772) (lf 927828393717252126) (lf 112159850864772) (lf 112159850864772)) (node (lf 3959873587) (lf 9371873817837565493278) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 1022424880169648188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 8560136028093227171896) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 1026922978548154426) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150619963546) (lf 7896134300734210031662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348761) (lf 7674593210272011567118) (lf 53332287348761) (lf 53332287348761)) (lf 9445881521099197104318)) (node (node (lf 999903581552427150) (lf 13825065004) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14161633475) (lf 102261024571450) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1153043560464629782) (lf 1859779) (lf 1859779)) (lf 3473719))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 14227865684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 15234940950) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315497005) (lf 6936768495413189017636) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600770206283894702214) (lf 125353251864620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 1144009971319816236) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 82472767504396) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 1153049061109858372) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410069) (lf 1135020364721520718) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198964) (lf 1144009971320356910) (lf 138551150198964) (lf 138551150198964)) (node (lf 6107603021) (lf 104463537258516) (lf 6107603021) (lf 6107603021)) (lf 3195149)) (node (node (lf 125906229436579) (lf 117659421818926) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 963882477960216652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 1153035864151556122) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195205))) (node (node (node (lf 1253521) (lf 11678031918) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 917594) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 15235334214) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 6936768496512700645414) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424645268) (lf 1144026463994478636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 8191093036038052151308) (lf 134704470204565) (lf 134704470204565)) (lf 140753864818904)) (node (node (lf 837756402512576650) (lf 139646903238746) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 1026919678603984948) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 8560136008302017871892) (lf 69825498701903) (lf 69825498701903)) (lf 3211543)) (node (node (lf 127005338443943) (lf 126455917625396) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 9371981930616901648462) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 104465416306736) (lf 62129454243941) (lf 62129454243941)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 12482986042) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1135024762163953750) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 122058407919676) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 15436128358) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 86867861405726) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 1022418282294476848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 679987) (lf 1153025970023153712) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 8926265398) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124558541550600218) (lf 138546787516460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 84671925010446) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 122606218076311) (lf 10603937822) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441185969646010416) (lf 918836584605384762) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 139652943757470) (lf 122055857782806) (lf 139652943757470) (lf 139652943757470)) (lf 3457325))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 139651667968076) (lf 12550791339) (lf 12550791339)) (node (lf 5167996941) (lf 1022420478901846028) (lf 5167996941) (lf 5167996941)) (node (lf 1663147) (lf 122059079008326) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 86870344990750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824099) (lf 86867861782558) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 140752723673156) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564565) (lf 7969876246530466807864) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517546408279848181766) (lf 927853682350473292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124085) (lf 954858784957300782) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1153024868229808142) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 11476967587) (lf 786476) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 102262098362426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 104463939911706) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 138552693194836) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027648652) (lf 1044959918186889238) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 138554371768524) (lf 8191147092427720228900) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1187857) (lf 810743599364210734) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 7516635180) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933397) (lf 101164465455116) (lf 5704933397) (lf 5704933397)) (lf 7986798679)) (node (node (lf 12416393367) (lf 1026937269984591879) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 837768493180338228) (lf 4228341815) (lf 4228341815)) (node (lf 8389402709) (lf 17181081620) (lf 8389402709) (lf 8389402709)) (lf 3326221)) (node (node (lf 8412526037914533249156) (lf 11677859886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687883331) (lf 1144026463994593356) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 104464611000356) (lf 57731273252903) (lf 57731273252903)) (lf 3211591))) (node (node (node (lf 1646745) (lf 12080701492) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 15435874400) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967751) (lf 16846143582) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 8560118003799113007142) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 116554273030188) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 7231916387398939181068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1024123)) (node (node (lf 102264984453258) (lf 139646903238752) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216672815) (lf 1135009369000722486) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 1153029266679037972) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 1035920284480454790) (lf 12482723894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1135023662652145748) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 118759067680816) (lf 62129454227497) (lf 62129454227497)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 12483166266) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 139646433230938) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 108864402407486) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 1106032) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879694504) (lf 86867861487646) (lf 11879694504) (lf 11879694504)) (node (lf 53331750412365) (lf 936845487771353136) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 1153029268558086192) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 8926396470) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 837765192095285294) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917878962176198) (lf 103363622961166) (lf 999917878962176198) (lf 999917878962176198)) (lf 14093884496544365527102)) (node (node (lf 105014031999119) (lf 10604118046) (lf 105014031999119) (lf 105014031999119)) (node (lf 175925887434800) (lf 927843784262795322) (lf 175925887434800) (lf 175925887434800)) (node (lf 53332690018385) (lf 7305658333195195957270) (lf 53332690018385) (lf 53332690018385)) (lf 3440943))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 13825212494) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167947789) (lf 936826794463068174) (lf 5167947789) (lf 5167947789)) (node (lf 8389533805) (lf 127557308317776) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938927759) (lf 98964972404780) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538930286629) (lf 1134993975838244894) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 140752723771472) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7674728344649111994430) (lf 2007269) (lf 2007269))) (node (node (lf 7895918115861830975622) (lf 112159112429644) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 963865985285799982) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 1153043559927758862) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 12013887651) (lf 16912449580) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1135009369001164858) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 17181130778) (lf 130307766132933) (lf 130307766132933)) (lf 3473723))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 34637770743823) (lf 125358687682646) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 15235153968) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 8560118002699601379364) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 954858787440328750) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 102261024309292) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 108861046964236) (lf 48933972254741) (lf 48933972254741)) (lf 17248985273)) (node (node (lf 14564139161) (lf 117656670437462) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 918833286473154612) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 6936768486617095995412) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 56628540153895) (lf 102266661453876) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 17181212708) (lf 131407277777095) (lf 131407277777095)) (lf 3440975))) (node (node (node (lf 1006739467) (lf 12483338298) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 15301738596) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 1022413883442593828) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225344864161882050265136) (lf 7674674293757002055728) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013707411) (lf 1026919680147488820) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1144030862041055276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 7674674273965792755724) (lf 52232775720983) (lf 52232775720983)) (lf 2072827)) (node (node (lf 34636696870935) (lf 126452763590758) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 1026932871938015286) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451359) (lf 8191048005539336503318) (lf 69825364451359) (lf 69825364451359)) (lf 3227941)) (node (node (lf 2751782949) (lf 14362001462) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1026937270790029396) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 103366441533496) (lf 15638257893) (lf 15638257893)) (lf 3490139))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 917558) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1135024762163773526) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 122058139484216) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403029131) (lf 13825531982) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 139653412798566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 140752723410980) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 8191201142220318539824) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 1144013270325116980) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 138546787336236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511405016791359471638) (lf 1153029266142167052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304224719037)) (node (node (lf 34636696838159) (lf 10603560990) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019321196232862) (lf 7516979254) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424664121374) (lf 101165136543766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 117661435084876) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 138546787516512) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 17181425726) (lf 1958115) (lf 1958115))) (node (node (lf 79174300680324) (lf 783713205506916382) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9371783745845017919518) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 1022424879901212728) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 1153043562209460272) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 963872583764852794) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 7600977388355065577518) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777753) (lf 127552879132686) (lf 1777753) (lf 1777753)) (lf 1153061709118554334)) (node (node (lf 999886538786652302) (lf 442412) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14161584323) (lf 9371900854828492554298) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 7010609507207108591638) (lf 843875) (lf 843875)) (lf 3522869))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 90671650296583557193433100) (lf 139651802185806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 1022418280415428628) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 17181687902) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198697611) (lf 116557158711340) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593337380) (lf 95663551791148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 81373255860236) (lf 14295916739) (lf 14295916739)) (node (lf 16980549813) (lf 8191291225207982391364) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 113258623926350) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021045) (lf 1135002771931267118) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305365) (lf 96766955749396) (lf 6510305365) (lf 6510305365)) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 112161863598126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 954875277631717452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 7010591495007622332442) (lf 134705543946405) (lf 134705543946405)) (lf 3473729))) (node (node (node (lf 1253509) (lf 1089580) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 786522) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 15235268670) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 7674728330355460833316) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 1144009971924451374) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 112156226453548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 17181016076) (lf 134704738771141) (lf 134704738771141)) (lf 17248886969)) (node (node (lf 10404368998033136959498) (lf 126452763508826) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523341855) (lf 98963563429940) (lf 8523341855) (lf 8523341855)) (node (lf 53332690001999) (lf 7231952420594004721684) (lf 53332690001999) (lf 53332690001999)) (lf 3293461)) (node (node (lf 88859811120685952419553286) (lf 12080332852) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 1144027563506221134) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 17181229094) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 113262180548666) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 1144031961552781398) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 107764756545596) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 1089632) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 783713199668428830) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 936839988602601510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 116557292929078) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 1144039658134208556) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 81373390077966) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606975676)) (node (node (lf 10551960982613777399830) (lf 102265185058846) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228325425) (lf 138546787516470) (lf 4228325425) (lf 4228325425)) (node (lf 140202699514015) (lf 108861718052886) (lf 140202699514015) (lf 140202699514015)) (lf 3375405))) (node (node (node (lf 106501) (lf 3457393) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 126457528238156) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 15234859020) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 127556503011396) (lf 1859787) (lf 1859787))) (node (node (lf 1171471) (lf 86870344810526) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 963857187716382750) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 1022431477239513148) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 1153024871048380472) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 1035930177802911802) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224218816401005428890) (lf 927837186790375470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103971162662587912732344344) (lf 6789194530728616263694) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1148555359906676926)) (node (node (lf 1335331) (lf 14227767340) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 102262098313274) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 96767358402586) (lf 1859747) (lf 1859747)) (lf 3522871))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 125358553464916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 1022407285433204758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 7010555471708161441828) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 126452763508780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 837768490630152236) (lf 101716973740181) (lf 101716973740181)) (node (lf 963886882651390098) (lf 90169349013516) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800679) (lf 1153035867104346182) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 116557158760532) (lf 5972893717) (lf 5972893717)) (node (lf 16912982202) (lf 98963563135028) (lf 16912982202) (lf 16912982202)) (node (lf 8389353557) (lf 114359142055956) (lf 8389353557) (lf 8389353557)) (lf 3244301)) (node (node (lf 125906229469349) (lf 11677679662) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167501956) (lf 112156629221452) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003056068993060733092) (lf 96768029491236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227973))) (node (node (node (lf 1384593) (lf 11678048302) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 16912449626) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945547) (lf 15235416144) (lf 122609573945547) (lf 122609573945547)) (node (lf 16040911023) (lf 7674638259462424887334) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845489248256140) (lf 927840488210939956) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638441930791) (lf 113255738097708) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098997070630109380) (lf 1153011673955860492) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140753864818872)) (node (node (lf 86871821664394) (lf 125353251864672) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576082975) (lf 918836583665713206) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332689936415) (lf 1153024868632461332) (lf 53332689936415) (lf 53332689936415)) (lf 3227927)) (node (node (lf 127005338427555) (lf 12080513076) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 963886876006727764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 107763951239216) (lf 57731273498697) (lf 57731273498697)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 12483035194) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 9372081014206750490710) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 127555966140476) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 15436144742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1134993975837818910) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1022420481317765168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395718072385586) (lf 7305793455477668479024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108257235091) (lf 9060483126) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 139646433361964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122609976631495) (lf 91268994875406) (lf 122609976631495) (lf 122609976631495)) (lf 14093884496544902529118)) (node (node (lf 105014032031887) (lf 10603986974) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926021685304) (lf 918836585008037946) (lf 175926021685304) (lf 175926021685304)) (node (lf 139652943691934) (lf 127553416003606) (lf 139652943691934) (lf 139652943691934)) (lf 3522861))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 116562057658446) (lf 11745452171) (lf 11745452171)) (node (lf 5436448837) (lf 15234875406) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023323630321834) (lf 127556637229126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723237347941498886) (lf 1134993976442454046) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 1144001175227154462) (lf 12550824083) (lf 12550824083)) (node (lf 114912791199888) (lf 1044959921408114758) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 8560172056890246201400) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 112159112249420) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 954858786031042606) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1153025967741452302) (lf 14564384969) (lf 14564384969)) (lf 3416479)) (node (node (lf 12013838499) (lf 15301640236) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1135009369001033786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 114359544709146) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035))) (node (node (node (lf 598041) (lf 3408255) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 139652204838996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 15234973722) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 8560081973902582349860) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 95666437537838) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 138546787041324) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 103363488743436) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 14563877015) (lf 116557158940756) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 837768494254080052) (lf 4228341807) (lf 4228341807)) (node (lf 8389402701) (lf 6493992585651732906004) (lf 8389402701) (lf 8389402701)) (lf 3162383)) (node (node (lf 1026919682161262724) (lf 138550143057966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687948871) (lf 1026932871938179148) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 114360215797796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227975))) (node (node (node (lf 1646761) (lf 1089590) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 917600) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 15571116136) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 1153035864956862502) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 98964972716084) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 116554675683372) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 7674638245168773726220) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1040507)) (node (node (lf 837756402512576650) (lf 125353251962980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 1144016568389681206) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909938719) (lf 1153035863748902932) (lf 52232909938719) (lf 52232909938719)) (lf 3490079)) (node (node (lf 1035923583082487942) (lf 13690830902) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 1144030862041104468) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 122057602613296) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 138550948364346) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1035953265466703962) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 114361960628286) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 16912523388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318457376912) (lf 1035914782559354910) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 1022439173015715888) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 7674737344151785357360) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 138547391594550) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 95665028251694) (lf 103916399648939) (lf 103916399648939)) (node (lf 999917878962176150) (lf 104463134605326) (lf 999917878962176150) (lf 999917878962176150)) (lf 115457101795695841518534718)) (node (node (lf 122606218043535) (lf 138549069316126) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 927843785336537146) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 6936768487716607623190) (lf 6510288977) (lf 6510288977)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 125358150811726) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 1044959917650018318) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 17181573200) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124972175) (lf 8925921324) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538930286613) (lf 1144001175227203614) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839167571) (lf 1044959923018727518) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1153035866567475262) (lf 2007253) (lf 2007253))) (node (node (lf 963853893275631750) (lf 1135019265209892940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 95663954804782) (lf 4094074925) (lf 4094074925)) (node (lf 977398781112287384) (lf 82473304375316) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178761)) (node (node (lf 8338730055520019054755) (lf 17046683692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 9372080998813587701818) (lf 125908377182403) (lf 125908377182403)) (node (lf 134705812644037) (lf 6789194537325686030362) (lf 134705812644037) (lf 134705812644037)) (lf 3522875))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 126458199326806) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 16845766704) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735143) (lf 8191201135623248773156) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 95666437881902) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 1135009369000722476) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704818709) (lf 114358605185036) (lf 5704818709) (lf 5704818709)) (lf 16443580633)) (node (node (lf 1269787) (lf 117656670568534) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 918833287546896436) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034775) (lf 7305703368091958116372) (lf 53332690034775) (lf 53332690034775)) (lf 3178773)) (node (node (lf 56628540203047) (lf 112162266251316) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486189767) (lf 963883575995449422) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 96768163708966) (lf 128108608413863) (lf 128108608413863)) (lf 3457359))) (node (node (node (lf 1812045835) (lf 12483354682) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 138553766936676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 1022418281489170468) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510795824) (lf 8191183127821809025072) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 1035926879268028468) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 117653784674348) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 8191201122429109239820) (lf 48934106488855) (lf 48934106488855)) (lf 2089211)) (node (node (lf 52228882915351) (lf 1135033558861054054) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551768223) (lf 116555749425206) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364418639) (lf 1153006177068728342) (lf 69825364418639) (lf 69825364418639)) (lf 3260709)) (node (node (lf 3288670247) (lf 737334) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1035944470044786772) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 104465953177656) (lf 15638257865) (lf 15638257865)) (lf 3539291))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 16912449590) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1144031961552732246) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 127555697705016) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 14228168788) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 16912449648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 1022418281623388198) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 1153024870511509552) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 102263507337270) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 139646433181740) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038389123694614) (lf 8191291194421656813580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224653501)) (node (node (lf 52228882882575) (lf 95668115193886) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650795946142) (lf 138546787385398) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699579599) (lf 103364159832086) (lf 140202699579599) (lf 140202699579599)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 13690945612) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1035953266137808996) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 108864805060676) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 810734803271188510) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 927828390697353246) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 1022425979412856888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 7010609525898806263864) (lf 1728691) (lf 1728691))) (node (node (lf 47830836387863) (lf 102263507599418) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150620029098) (lf 918829987938271278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348821) (lf 17181032462) (lf 53332287348821) (lf 53332287348821)) (lf 1153061709118554302)) (node (node (lf 999903581552459926) (lf 12482723884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 963872580879171642) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1153024868766679062) (lf 1876195) (lf 1876195)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 117661971955796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1022420479438716948) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 17181769832) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198828687) (lf 8926216236) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025196665124454420) (lf 95663954444332) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 6493920523659648335884) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 1153035866970128452) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410071) (lf 1026933973664432206) (lf 3825410071) (lf 3825410071)) (node (lf 12685099188) (lf 1144009971320225838) (lf 12685099188) (lf 12685099188)) (node (lf 6510305357) (lf 101165002326036) (lf 6510305357) (lf 6510305357)) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 113261375242286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298113888429124780108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 7010609509406131847194) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881))) (node (node (node (lf 1384581) (lf 360455) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 15301640282) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364581849158054887438) (lf 16845881406) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 8191237164420267802660) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 98964972421172) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 112156629106732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 6493992581253686394892) (lf 119311307415701) (lf 119311307415701)) (lf 17248755897)) (node (node (lf 102815008776339) (lf 8926396506) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 98963563479092) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 7969822183543728963604) (lf 69825498701911) (lf 69825498701911)) (lf 3326229)) (node (node (lf 96218610196643) (lf 12080382004) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 1026933971449806926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 101166881374256) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 116560715481146) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 8486529212276024311894) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 114361826410556) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 1106016) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 837756396002181150) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 1044959919260631078) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 8191210149419573297200) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 117656670355510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665770) (lf 126451354222636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 6493920524759159963662) (lf 122610110881991) (lf 122610110881991)) (lf 1153060609606910140)) (node (node (lf 87421577519247) (lf 112160789856286) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107697) (lf 7600977394952135344186) (lf 4094107697) (lf 4094107697)) (node (lf 139652943757518) (lf 114359276273686) (lf 139652943757518) (lf 139652943757518)) (lf 3391789))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 13691125836) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921869) (lf 1022413881831981068) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 17181474884) (lf 1859755) (lf 1859755))) (node (node (lf 43433863667727) (lf 86870479028254) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170915) (lf 963857188119035934) (lf 12148170915) (lf 12148170915)) (node (lf 114912791199944) (lf 1044959920737026108) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389566549) (lf 1153025970560024632) (lf 8389566549) (lf 8389566549))) (node (node (lf 84022336846697872777953286) (lf 102263507779642) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 927837187193028654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691760790363645214744) (lf 6936768483318561112078) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249067261)) (node (node (lf 2617548835) (lf 14362001452) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1135009369000984634) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 101165404979226) (lf 1876069) (lf 1876069)) (lf 3211577))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 1022408384944848918) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 7231916400593078714404) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 8926396460) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915996995749) (lf 98963563118636) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 91268860657676) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1153043563685855302) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 116557158809684) (lf 5973155865) (lf 5973155865)) (node (lf 16912982196) (lf 7527109350565335220276) (lf 16912982196) (lf 16912982196)) (node (lf 8389353549) (lf 122055723565076) (lf 8389353549) (lf 8389353549)) (lf 3260685)) (node (node (lf 810740302977712260) (lf 11677728814) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 112157702963276) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 101166076067876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509))) (node (node (node (lf 1646737) (lf 12080021509) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 17046683738) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 15235481688) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 8560081975002093977638) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 954862085975212084) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 113256140750892) (lf 34638441930775) (lf 34638441930775)) (node (lf 972894631594852500) (lf 7674593209172499939340) (lf 972894631594852500) (lf 972894631594852500)) (lf 140753864687800)) (node (node (lf 102265185853586) (lf 126452763508832) (lf 102265185853586) (lf 102265185853586)) (node (lf 69823216705583) (lf 102260621656118) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701855) (lf 7674701299961603538964) (lf 69825498701855) (lf 69825498701855)) (lf 3277079)) (node (node (lf 783718705347707014) (lf 138550545711156) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 116554675732564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 108863462883376) (lf 57731273498665) (lf 57731273498665)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 125356808634426) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 7516979290) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 17181409340) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 917509) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 783713200205316126) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1022421580829409328) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674728336952530599984) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 125353251864630) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 1144052852273938476) (lf 105016045559987) (lf 105016045559987)) (node (lf 118211661586583) (lf 96766553096206) (lf 118211661586583) (lf 118211661586583)) (lf 14093884496544902529086)) (node (node (lf 122606218076303) (lf 125354929586206) (lf 122606218076303) (lf 122606218076303)) (node (lf 175926021685296) (lf 918836586081779770) (lf 175926021685296) (lf 175926021685296)) (node (lf 6510338137) (lf 17181098006) (lf 6510338137) (lf 6510338137)) (lf 3359023))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 117661569302606) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 118761215164496) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 95666437472300) (lf 96216999387275) (lf 96216999387275)) (node (lf 837768498751226002) (lf 1026907583170740254) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791167120) (lf 140752723689542) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852433461) (lf 1153035866164822072) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 112159112298572) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 9298113871936450363438) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1153030365788028942) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 11476983971) (lf 15435874348) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 1026922977138868282) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598382910851810972958756) (lf 122056126218266) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391803))) (node (node (node (lf 598057) (lf 3441023) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 14362034262) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 15235055652) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523751535) (lf 1153018272636338212) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 918836583665713196) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 104463000387596) (lf 5973385285) (lf 5973385285)) (lf 7986667575)) (node (node (lf 12416393365) (lf 1135023663256404052) (lf 12416393365) (lf 12416393365)) (node (lf 4228341791) (lf 9371783757939645825076) (lf 4228341791) (lf 4228341791)) (node (lf 8389304397) (lf 6789140490831622602772) (lf 8389304397) (lf 8389304397)) (lf 3211535)) (node (node (lf 1026919682362613892) (lf 139649654702126) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98530627489893313900199942) (lf 1135019264605683788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 122056797306916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 7379454317793767374980) (lf 442375) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 16912449632) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606508239) (lf 2097379) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510992464) (lf 6936804530807277813808) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 98964972765236) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 116555749425196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070629994644) (lf 8191147079233580695564) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1007707)) (node (node (lf 1302559) (lf 1135032459349426276) (lf 1302559) (lf 1302559)) (node (lf 105015911243935) (lf 954875276826345526) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364451407) (lf 1153049057888632852) (lf 69825364451407) (lf 69825364451407)) (lf 3178789)) (node (node (lf 1035923583015338118) (lf 13825065014) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1135023662652194900) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960348811304) (lf 127555160834096) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 139650460008506) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 125351842578522) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 118760007204926) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270128132100) (lf 16912539772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879694480) (lf 837756398149779486) (lf 11879694480) (lf 11879694480)) (node (lf 62128917192783) (lf 1044959919931719728) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 8560181059691454447664) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 138547525812278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399648923) (lf 1135002771930923054) (lf 103916399648923) (lf 103916399648923)) (node (lf 972895731106496662) (lf 114358739402766) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304358887647)) (node (node (lf 122608365592727) (lf 139648580960286) (lf 122608365592727) (lf 122608365592727)) (node (lf 4765294659) (lf 9298086856935755857978) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457315920) (lf 7674638250666331865110) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522863))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 126457662455886) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 15234924564) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 122060286967896) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 102263507337260) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 810743593928343596) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 140753059471464) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 8191327250706466537534) (lf 2007221) (lf 2007221))) (node (node (lf 963857191877664902) (lf 1144026464464650316) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107765) (lf 95665028546606) (lf 8389107765) (lf 8389107765)) (node (lf 6376087579) (lf 84672327663636) (lf 6376087579) (lf 6376087579)) (lf 3211529)) (node (node (lf 1351717) (lf 98967723868206) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 8412643151291691417676) (lf 117111747322053) (lf 117111747322053)) (node (lf 134705812644005) (lf 6936768489915630878746) (lf 134705812644005) (lf 134705812644005)) (lf 3350935))) (node (node (node (lf 1384583) (lf 10604290078) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 14362214486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 15235219512) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 8560136017098110894116) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 95666438012974) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 1144016568389681196) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 118756651761676) (lf 119311307530437) (lf 119311307530437)) (lf 16443580601)) (node (node (lf 50029859659795) (lf 8926265434) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523341879) (lf 927840485727911988) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034767) (lf 7674638249566820237332) (lf 53332690034767) (lf 53332690034767)) (lf 3195157)) (node (node (lf 88858040197222780681601030) (lf 113261777895476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 963883576398102606) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 103365233573926) (lf 131407143297191) (lf 131407143297191)) (lf 3490127))) (node (node (node (lf 1812062219) (lf 13691297868) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 1022420480512458788) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 8560118009296671146032) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 6443188268) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1153024868095590412) (lf 52232641372183) (lf 52232641372183)) (lf 2056379)) (node (node (lf 34636696870927) (lf 138547391594608) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015844126878) (lf 1035945568885194806) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364418591) (lf 90170020102166) (lf 69825364418591) (lf 69825364418591)) (lf 3309861)) (node (node (lf 3825541159) (lf 786486) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1135023662652325972) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 107764488110136) (lf 15638257833) (lf 15638257833)) (lf 3195229))))) (node (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 17046683702) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1035945568885276758) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 17181376568) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 1089626) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 17046683760) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 1022424878693253158) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 7231979457584931782704) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 112159112134710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 138546787385388) (lf 12416622745) (lf 12416622745)) (node (lf 122610110882003) (lf 1153035863212032012) (lf 122610110882003) (lf 122610110882003)) (lf 1153060609606975724)) (node (node (lf 52231030431767) (lf 98966650126366) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228358201) (lf 125351842578486) (lf 4228358201) (lf 4228358201)) (node (lf 122609976598687) (lf 104463671476246) (lf 122609976598687) (lf 122609976598687)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 13690994764) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 9298194966416557129828) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 114362363281476) (lf 1958091) (lf 1958091))) (node (node (lf 112159649513604) (lf 918821194328277022) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959857203) (lf 927828391100006430) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 1044959920468590648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1126034062429536434) (lf 8191201146618365050936) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 47832447000599) (lf 102263507648570) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029082) (lf 918829989012013102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348809) (lf 8191093037137563779086) (lf 53332287348809) (lf 53332287348809)) (lf 1153061709118423230)) (node (node (lf 999903581552459918) (lf 13690830892) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14161600707) (lf 9298122885732774887482) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 1153035863883120662) (lf 1892579) (lf 1892579)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 14227816532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062963875027697860) (lf 1044959918052671508) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389500973) (lf 6789194542823244169252) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 8926265388) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447603) (lf 1135002771930857516) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 1153043563551637572) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 113258624057422) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198964) (lf 1135002771931398190) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389402715) (lf 103364025614356) (lf 8389402715) (lf 8389402715)) (lf 3178765)) (node (node (lf 88255274414894044227608580) (lf 116559910174766) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 963882476483821644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 1153024869035114522) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567))) (node (node (node (lf 1646725) (lf 1105964) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 15435874394) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 15235317828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 6789194543922755797030) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 98965106638900) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 112157702848556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 7674584201973245181964) (lf 134704738771093) (lf 134704738771093)) (lf 15638143161)) (node (node (lf 102815008776331) (lf 138547391594586) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148511) (lf 1135006070466150452) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001951) (lf 8560117993903508357140) (lf 53332690001951) (lf 53332690001951)) (lf 3162391)) (node (node (lf 127004935774371) (lf 125356405981236) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 1144027563506270286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 103365904662576) (lf 1908841) (lf 1908841)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 117660227125306) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1026938370301657174) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 118759872987196) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 15301910628) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 918821190502809630) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 140752723427366) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811059) (lf 8560145030894435418160) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 8926216246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 1135033558256893996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110881943) (lf 82472901722126) (lf 122610110881943) (lf 122610110881943)) (lf 1139548161054703804)) (node (node (lf 105014032031895) (lf 116558836432926) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969646010416) (lf 7822338323837052616762) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 122609909481630) (lf 118757322850326) (lf 122609909481630) (lf 122609909481630)) (lf 3440941))) (node (node (node (lf 303109) (lf 3506545) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 138552156323916) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1022418279878557708) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 114362497499206) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 86870344859678) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 9371909846634584522782) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 1044959920871243838) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566517) (lf 7674728341350577111096) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517438318590189256710) (lf 1135009369605242938) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 954858784554647598) (lf 1548349) (lf 1548349)) (node (lf 12691792317210304249880) (lf 7674638246268285353998) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249059068)) (node (node (lf 11208532131) (lf 737324) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1144016568389943354) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 103364428267546) (lf 57731139018789) (lf 57731139018789)) (lf 3277113))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 14227996756) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 1022425977131155478) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484301) (lf 7674638258362913259556) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842271574514024582) (lf 138547391594540) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996995733) (lf 112155286749228) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704933445) (lf 96766418878476) (lf 5704933445) (lf 5704933445)) (node (lf 8523800631) (lf 1153043564356943952) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 1026937272199315540) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 837768492777685044) (lf 1564735) (lf 1564735)) (node (lf 6510256205) (lf 127553281785876) (lf 6510256205) (lf 6510256205)) (lf 3293453)) (node (node (lf 1026913085091496068) (lf 125356003328046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687899719) (lf 1135019264605634636) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 103365099356196) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 1384601) (lf 12080685108) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 15301640288) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945543) (lf 15235530846) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718383) (lf 6936804525309719674918) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 954862082686615559) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 963886874261880876) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109332) (lf 7010555458514021908492) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 134155989614776)) (node (node (lf 102265185853578) (lf 8926396512) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705567) (lf 102261024309302) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 7674728321559367811092) (lf 52232909938767) (lf 52232909938767)) (lf 3293463)) (node (node (lf 8486285992611741450374) (lf 139650057355316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 116555749474388) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 114361021104176) (lf 62129454227529) (lf 62129454227529)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 126456320278586) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 138546787385434) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 107764890763326) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 1089648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318457376912) (lf 9371729702649489375262) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523156041) (lf 936845486160740400) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007251) (lf 8560172052492199690288) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 126452763508790) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559979) (lf 9297969756748374245422) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976533143) (lf 101164599672846) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544902398014)) (node (node (lf 122608365592731) (lf 126454441230366) (lf 122608365592731) (lf 122608365592731)) (node (lf 175926021652528) (lf 9371864826031473524794) (lf 175926021652528) (lf 175926021652528)) (node (lf 6510338129) (lf 8191093041535610290198) (lf 6510338129) (lf 6510338129)) (lf 3408175))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 13825163342) (lf 12550758539) (lf 12550758539)) (node (lf 5436448781) (lf 1022425976594284558) (lf 5436448781) (lf 5436448781)) (node (lf 7584194661) (lf 122059750096976) (lf 7584194661) (lf 7584194661))) (node (node (lf 113809185431691) (lf 95666571690028) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 1035914782559698974) (lf 1482805) (lf 1482805)) (node (lf 114912656949392) (lf 1022439175163199568) (lf 114912656949392) (lf 114912656949392)) (node (lf 2072821) (lf 7305766440476973973564) (lf 2072821) (lf 2072821))) (node (node (lf 711652314142883974) (lf 1026932874152804428) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860085) (lf 963865983809404974) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368585) (lf 1153035863346249742) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 12013854883) (lf 917548) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 9371972912422530613306) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 127553684439066) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 14362083414) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 15235072038) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211023) (lf 7231952429390097743908) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 927837189676056622) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 102260621656108) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385237) (lf 107761535320076) (lf 5973385237) (lf 5973385237)) (lf 17248985305)) (node (node (lf 14563877013) (lf 117656670388310) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 7600977391653600460852) (lf 8523341883) (lf 8523341883)) (node (lf 1567305452923551820) (lf 8191093040436098662420) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3244303)) (node (node (lf 1368103) (lf 12080037940) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1144026463994642508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 127554355527716) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663))) (node (node (node (lf 1138699) (lf 1105974) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 17046683744) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945487) (lf 1022408385884373028) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 7010591507102250238000) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 1026919680013271092) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1135023662652096556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1153018271025725452) (lf 1761367) (lf 1761367)) (lf 1007675)) (node (node (lf 17044242358287) (lf 1144039658604183652) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866543) (lf 112156226453558) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909873183) (lf 84672461881366) (lf 52232909873183) (lf 52232909873183)) (lf 3195173)) (node (node (lf 1384489) (lf 14227767350) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1144030862041153620) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960214593576) (lf 17181311024) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473755)))) (node (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 113263388508236) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 138546787516506) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 122058542137406) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270329483268) (lf 17046741118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318457376912) (lf 837756398552432670) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192781) (lf 140752723509296) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 8191291214212866113584) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 918836587491065914) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399583387) (lf 1144009971319881774) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962077846) (lf 118756785979406) (lf 999917878962077846) (lf 999917878962077846)) (lf 141304358756543)) (node (node (lf 122608365592719) (lf 11677319212) (lf 122608365592719) (lf 122608365592719)) (node (lf 13356277955) (lf 954865381624414266) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 1153018271696814102) (lf 1859683) (lf 1859683)) (lf 3424565))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 33538393350157) (lf 13825343566) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 1022407285298987028) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 17181638744) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911371) (lf 112159112134700) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 918829986595848236) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 78074720927756) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 8560262132181328658494) (lf 16980549861) (lf 16980549861))) (node (node (lf 963857191810515078) (lf 113258623877198) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 1135002771931217966) (lf 8389107757) (lf 8389107757)) (node (lf 6107521051) (lf 6493947549655459119124) (lf 6107521051) (lf 6107521051)) (lf 3227913)) (node (node (lf 55528894341157) (lf 11677384750) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 9371873843126332932172) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 7010555466210603302938) (lf 128108474179749) (lf 128108474179749)) (lf 3375425))) (node (node (node (lf 1646727) (lf 10604306462) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 138552827412566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104534031) (lf 15235252284) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449927727) (lf 1153024869706203172) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1135002772535476270) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 954875276826345516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 122055186694156) (lf 119311307530389) (lf 119311307530389)) (lf 16443449529)) (node (node (lf 50031738740763) (lf 125353251864666) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 927840486801653812) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701915) (lf 8191147083631627206676) (lf 69825498701915) (lf 69825498701915)) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 116560312827956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 9371909873022863589454) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999238) (lf 104464745218086) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539279))) (node (node (node (lf 2885902347) (lf 13691314252) (lf 2885902347) (lf 2885902347)) (node (lf 8781442908838841073806) (lf 15435956326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 1022425978070679588) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312604388730732592) (lf 1153022671488221232) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 98964972896308) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 126450683035692) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7674701295563557027852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2072701)) (node (node (lf 52228882915343) (lf 139646903238768) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650796044462) (lf 117655261069366) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364353055) (lf 91269531746326) (lf 69825364353055) (lf 69825364353055)) (lf 3162407)) (node (node (lf 7046766631) (lf 15301640246) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 117654187360342) (lf 5973352521) (lf 5973352521)) (node (lf 15638241481) (lf 114361557975096) (lf 15638241481) (lf 15638241481)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p29503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc380c6f10e01403e1ae8357120940361b18f8ea0170b0c1228eab8f421e4641687909ad7397c6b582bd1d5525b601a80370d7a3bd24b1c9630a8e25b27a7c22b1f813b961158ee49b5b0bf46c18d1702ee36b2427c7011e9e213a3edc82d0fb540262b88712a00f21343e283909f1f1bc47c78700a00b14243535003837e400a3c7c1bf0f1d400e32185a10d660cec15282fd0b660b0c406c80d105a1e82800cff3071d3ffe11483331f811e3e35985a10c860a24112833b0b660914405883d0f1d3fc61448ff09ffb0a9417e82f49ff71e6c3dc4eff9dfe1a4a3cac8510f293fe60fc8c8c97c72f8c02b4ff784ce09bc1964ff580ae2f8c04f4ff39df21efa7f8c22504b92046408883d0fb13fbe29885189fdb20b4406493392663fae2a389349fd315344a54753807a20fc3a980b09fb7196c2e9473f90761cfc02b4c179fb6015a5fac50d0a2206a23b3c83f0ecd20ce42388330d251d76420875c97e3015c04b8be38e921cf25e1c5470a9a152c5e14bdf81de04ba5eecbdd0ab615742af8bde97bb2f745f3856f18152f762b8857517b92f6e5f0857b17fd2f56602856317c52f3e2b2856917b52f165e78bc517aa15245fa4bc58a8615145e24bcf982e2f3c2a78bf09fcf054c09b4fe587d2124a7f1c2f710aa1e9e41e87a6906b20f441a86928fdb20ec3f64fe1907e1d4a7efc35706ba2dc23a4c8410e913f76022848c92c31d24420876892bf25844af80749fb71cfc41d87e49fb30114142477990761de27ebc0e300e93f5676c839082df056403a416d82de00740b64fd3828a053428047bb86221eec2a044f584020702276c4ed0d2e13d27e8c3a7073e13aa7c4c2b305623e0a3fdc6fb0cde3e223ddc7bb0f8e1fea7e7c6fb0cce1c927e6c6f706d220127dbc6d51f6d1fa641e87e89f97201c3ee4fc981d201d27e3c7c70f75204e41688129ea31bdc1b48f509f8b0a2412f484f909e1ecc38ac6f30e2a1a341864fc39df2210a7e0c6f706a23d427dfc0e9096e01cc1504fbd8c7a3da27aac5a31ea93eee365865b0e253ee607080c89f6f04ac17c4fb587a6174a7d9c421088d3ec620880748ee320fc3b847418e82015a3d8c8010f61211625f85008e731ce43c548218caa1c4a30bc8210c2d1cce39988449f5f126c33d4fad846218ca7d5c0c5091d3ea61e084469f4f1a6435284ee9f4b1bf41bb866f0e551fce42887f28e331bcc38c4fa386ee0a627d0c6610e313bc637e8ef09f3f0e547cec845108e1f02402c6cf0e2d1cd639a88049f3703f409f4f998caa1b3c3894f978d8213ba7cac4c3098a00a214ec6fd06f21caa14cc29d00d60a620f2c1e505093e4e33186f30d9e0dc438a4f918852109c0144f8f8f3a3e3637986cb0cb61c522ebc5a30bad3e2e2d3866907c617927c4c3770e493e1e109820d0b8d207e2d385ab03dd207639c881d0c2d1e5e30b825d103e211c3cb4ee18b4a1a647708f070426171a3fcc7350ff13e1642387f49f0710942118028896712cc3fa4f81804a05aa1d4c091075204140144f7f852619da7becf5b10a93dee2d485ab00513de6366857b0e253dde24a848e9eeb05940b380289ee7211442388269ee33b5c4124f6f8c7a3d5c33b879510a220927b6c6551ed71bcc38a4f69852619ea7b3c5a50d7e192c2e34f65836e07d27b1c0c504620dd41404f6184620a023cecf4f109d1cde39b879c9ebf0e3417a4f5d8f323d6e41e88109eb308ac12e4f57844a0a2c12e4ee39dc6185a7aac3d30bad3d4e072829e9ea30aa418647138de61c4a7a7c85110851e6e416879a9e9b1e6c41688569e9707b433581f09e9301240f6866b1e0d1d0641187409e8f0e7c1f342e9806e08340d781d085bf0b7c34c82e89e8b0124107826903d903e607d80f90d4d3d0e15583249e8300d435d86bd02413cfe35285189e7b141c3534f3b9e7637941058df49e77081c1048e049e73041426e84ca9e6f00d40aa80749e37176c2058f1a8bbb169c2ee86329e6b06bc0e74f338d7a0b8a798c5a50b520f12797ce1907ee3882795cf2b1c560fe471c4f2d8c9a180a712ce251c660fc47154e2587ee0ff4712447b88f60e941f24f2b88020ff47134f298cd23c9e21086329e37012478d4f25841208146e54f238092084403a4f2181ee046278fc37d0cde0e0278ec0f702aa046278dc1f1004e0fa2289c5130d4d3c66203846f09693c5e025840b00e9391672286731c753c56720871f1c893c4e6ea871f1bb13c466f9871f1bed3c3e2d38f0d8df61a9a785c3091e131af41734169863205a2051c03301451dde42087769e0f083402481af03e13c1637c864b0d7e1c22781c41500e93c0642187390f6620c418686130d25181e303860b0d260c3477fc835107a1eda77ec0690a753bee33884929df321443d944b38e66214a256c4ad00da12ca2dbc5a10d66190c2db4ef785fa0e4a77ac2ab05cd3bce0d2826f034517162d285c49de30c9c19486990c421c3a777c85b072a1f1639b87c49ddb103c37448039dae200a0c5c12b03150ee61dc80289dd716941e085cc9dd31abc32383410e013b9e42987b5908e1ed2772c2a7061916de0df85b69dc7211c40f4ee1856207c276fc39f080a1ae435d83c69dbb1bd40af83109db70a24331836107221c5476cc7bf1daf21444274ed58d821c3a769c73510b13b46034806f0541) (ReplayFast.packedGroup 6 0x42b626084eea1570edc27550a980d212da853c2ab05c5429618c816ca11b15fc84650a38eba1cf2850c64d078d427e1a1870ea13b0ccc1148310a13719c4319509985561a9a60bc2310709129e60b84a6a12f022c0675095846a424e11b8f94a1230214051508f87c61222820c5f9208142361b18fa0a1170e8c1e150898cce1c8a843c647067e1c02842c6b51069420e37485df0a460f3427f507d8bce0f342ef45e38bf2177c2f186190cd63e1c83e81ec8f3b1e7438050818cd6177a83fc1b3039941f60d785c6a0f70e7c1f250798cce102420b85dea0ef130427540b5846602d41405075862a0e02839c3c509d541c610981eca0df0554184506d81f20b2c08c506b87621ef402b43bf8c9a0efc2e2506984620a12826c64b2099419e04480c6a0cb0d0c1be506381fa054409b50618c520ca282fced120bb086c184505b85020a0c11781f0a0b3055408c505784620c9282ac089019d41063269040a0a703e408c50518ece1cea827c6c50b89413635f85c49f5319347d4504b81120322824c4210911411e3378722a08b19bc39450438c9a1b14820c3c10b8940fe07180cca07b193c3844ff78c9e1c1a7fac6b70c961c1a7f2c21503a93f6e35b86ea9f6b08743014f6f81fa04da7abc6b70e0d3ce65bd8b838aa22e0a772c66d0e451f663ec8ee18fd213fa76dc0e10199122e313848a97bf0e7c1f4400d801a1cea428c19702d5211e0158ff48f771bdc3dd408d808a0232420c0171fc918261458f6e8c0f1824303483f8de63b6a41ec6d11f6920ee37e8ff690731bdc7724837807e2f7a416c5a31fb513d601784f490570124770482382a20c2240dc6591ead079611781e4900b1bcc40248178a0e3ce2404c0e505410c4637b83108b6316842d8410b805a042a2e9c5a30ba5070e01781c2838b00bc0e241c1805e07021d9c03107650ec601883b0813700ac04d409d8056027204bc02b012d02660158098813f00ac04f412f807e04ba098c03f026104b601f812c821f00b408740af807a02ba059c03d016502c601e80b083bf01040ef41e1808207820eec04103b904460168110876b00c41da41c7805e071a0f1c04103c50436016810c87af010c1eb43d580860f521ecc04307b11c5e37987168bab168c2ea478d908e1e32403c84710111d1642887448f0b208c3c2477b90461dea3a6c8230e991d6641187588fab208c3ea47d39076205a3e5c83b0f951e0e41d87828ed720ec3b5475f90761d7a3e3c83b0fa51eae3e387aa8f471f1c3d147938f8e1e4a3f5c8070fd51dce40387728c2f20b430b480b905a20aa3cfc83d0f3d1f3e41e880a8f7b1ef43e748198f7a206a3f8c7bd0fe11f9e3de87e68faf1ef43eb4801900220623c3c8010f0d1df6400877c8ffb21043fe47c990821f22006c83f00191dfe41f877e8d2720e43494831906e1a4a3a2c8310d25015e3a280568e871d0c02b473d8e7a015a39dc73b00ad1fd62bc836f02be0c3c34886f30622185434686110e36214c42387f50a813e863798fa0861b1bdc18643138dee0c4a187c6f7061d1c6e379871a8a831bd42a045b38b4216ca2dac5a10b690e9602583a4a05b012c8164fe7808e3f9a7dcc0451f713d960248f649e9308347a44f4b80923d2a81dc0e501453b5637c8ed49f0f16947c34f4780963d1a7b1c6711ec53e6e0238f9a9ef319847bc4f438dfa3d0a23dc04b08f53cd61068f349e3b00d478e4f1b84263c6a790c0351e4140ae04180a283db01240f641ef809207ba0f8c04903e107d602481f487d3012c1f443ed80960fb21f3c04b07cd0f9602583e487d7012c1f547278df61c9a392c6fb0e491ca637d87288e471bec391472b8df61caa0f9c04903e5073e01b81ce865b1bf4196470b8df21c2a053c033014d06ee2d581ba875716a41d5411f806a047a08dc0350235046601a81188197011406540cf808a033a2f2c5a70bc904e602381388277011c09d413f808e04fa09ec0470279033602280cc818f011406340c9808a0322052c033014902a601980a8823b00d408e4137808e04da090c0350241171e2d285c68b9716942e545e38b4e178a2f0c5a70bc1177e2d385de839b00dc0e641d5806e07520e8c03703a1074e01b81d2878b00e41e243c380720f0a1e4c03907910f1e01c83c6879700e41e543258dfa0c92193c6fd064d0ca637e832886571bf41954ee98de23ba22e4c5a50b9117362d285cc8e1f1be4387470d8df21c32384c6f90e111c1e37c8706a04f01148154f318de2409a40fc049103d3b7e01c8f3099d700e476f4731847e08ec675400d8e62003254ac25515290236063808b011a18ca81cc05702161d7439e4b47968e0a341498ac6968f2d1c1448b10a06f0fa42d483a70d4d40d63538107205d40ce3168237046a1a9c818c4c7099200a2817c62d0c56024c7bd4ed39cd239d41778d9a8fbb1bcc33084670e363b4c3ee502b81c611b4815502d88d20e961d283e6a05702340645029808a012413f50278dea1bdc5d650258c8606fc12250238d7614c43764fe5804210a47f2502188520304049501f82a60544376501d8dd21bac0ac8308a0371084247451f8a6a147a80cc017003205aa80bc6bb0a6e1ba2427c5a30cbe1b4c42747b386da1eca427c1db0ba91ece33186f1109d1ce639c87b2a02b1a5c28586eca0273d7412e50118d56)) (q (ReplayFast.packedGroup 6 0xfbc6318c65085610ec21f84ab07ce173c2ec85db0c66377c0989147035606b46e881e18b7e073a098c23d1ba216fc0d881ce819316046c383fb1c2e0fd470c839f00960ffc70d84031c422adc029805507de318c6328fb10426086410f821d1bbe37446fd8de9035a0bbc54a842b088210ec21f8cd5047a1e0468d847307ca0f9c27b85cf0bb20784319878701161dbc064817502611e06028805504aa01e43c081dc952b084c6ef8d87043e37ec177821d1bd212c4237847308e2387c68d81a90506061454a4775880638841fd8e1707ea38641cf83ef078a16fc6e885ad07fe386c02a83e70962173c2ed80e701d2377c66a8de9035a09543ba45b981e204322c0c3f51c32012c1fd8e1707fe386c2018e21156e01441f78b451e8e114c2398d1b0b0210ac22084ab19aa3ec403c8213043208746ef8dd11bd2095411e8fb90eaa026a2c0c3ff1c360fd470c83fb1c2e0fbc5a28f4708e6346c238845317be145427b902d073e450470f85950072012c2018e210a4601446318c6507860f1436285b909de1a9c31980f5037200a403b808f1b6214f40bf858101621ffe3ac87fe8eeb08f40ef87750385451e028805504aa01e40ef878181361d243c04b4587ea38642018e2107de0ffc70d83fb1c2e0e7c8a08e1f0b2a012c55b8b45228e17f47d8514787fe386c1fa8e19080638841fd8e17073e0fbc25585f907892d161fa8e19080638842ec83ef07fe386c1fd8e17073e450439585db1bbe387c25a80e301d2346c1418de904aa2cb45a2857516754506237851707c92ade1f791411c3a0fd41fd8e191c2e0e7c8a39155078e2adc0a78ceb09dd45568a08e1d07fe386c1f7806907ea38648aa84b508de11cc1f18e1f1a3616548ab8d870352061427c8aaca2af450470e83f51c32100c71091550bb6377c1fd8e170b7e37440d685ad02a2053c6fd8d49057a135c8a55155a28e450470e83fb1c2e0fd470c83ff1c360fbc5ef8f4708de387c8aa85950a36053c6a484d7149145568a08e1d07f6385c1f784031c4201bc8aa83c10c0545568a08e1d07fe386c1f790a8a28f451c55bcd87228238741fa8e1907fe386c201806907de12d4237847308e2387c3958d1b035213e42ca818515762ab41f19119156d454e68d915188e612d28a3d1411c3a0fec70b83f51c320ffc70d806900a20fbc28a810120f6114c2398d1b027e05d48a384b6a29f023c0b5514b80a601540e2914d02211dd63bf8774a283450470d84011c420fe470b83f31c3214d41f78539229545363be8762a283054c6c391410a721dc48a4514b873e2f7c2fc83c6a293114c02883ef1c423cbc1fe846f08e6385c70f8d1b073e06141e191478856110466a914580f202c404c87558e921d528a1cd4900a60144215844119aa01e408690f70131450629a83ef2276386c89fc069096944f60859107025d44ee1f783f307f2386483d8e1692c3258404c5139873e14827dcc07901651dc63708e228ed3038c22983ef0969125e029805107de114c6318c6507e6125c1ff84011c323874710804b073e0f9427b85090a2214346c38e1f08b6346c2dd86a70ee23ee43b48db09f7300e4029805120aa02240818175019600a403480e101be0ab40d98de919aa374411e809b0e961dac41b8d4909ca04723b8cc6518c60fcc70c83ff1c3a0fbc1cf83e50a1210047108f470b761a9c2888d8709ee17642ed804b0072014c02a824d227236c40448103005206ac117877104fa1e1c0708fb9043a1dbc0ba8075106e055c6a445bb8b76138c1e3513987e638641ff8e1d07de0e7c1f2850d1c3e14446c384f700a601440ad876981e605ec0d2812f226e1da466a874901311dc61f783f3080238647108f470b9e176c0ef8dde82c701ec04b81630ee21d1a89bc08101be032238aced71df21c5289ac7c10f7e1ed476b8714a2671bdc89886170f72215c38a51318d121a3c897cf6b1dce0c32896c21503a144167c89104a257085c0e75129854a0b0e17e82c2a24f15345134fb180723ec2892c37f018a0e0256ccad9067e2eca891c6c91f2a13c2346c68d0619448606a8deea23f035c68a511d89ae043288dc6470d5a1c0288cc6cb1f1a3df44165117820e00a288ac22b04bd2f7e2028bdea22706b40e0511186620cec4d24acb867e0cd419e8acaa21f0aac60bc32b182e0c9a886c6fd05561af4195862d0d4d442e0ab8120a213042c883c75d0ed144163348632a207020c0b55101811205aa87fc0df015143f60bb8d1aa1f71b0c1a182ab0e12188419550ed86b643b287cc3290c521c9287bc74d0ec143d61538331061d43ce034829ea1e308c419650ef899600840b550ed82561b5487350eb8d6e1ba2874c0fd0271439e17e82a505ed43961af90b7844a42da5cdcb9b09322e52871c37d0e49438636486a6a1bf01a408d50dd8cd20f8c2ef50db837e1acc2d950d986e6201286bc337107143563318718a1a71b0c38450d18d6e1bb2867c1bf05852d7e5ad849916bd433615590331e853bde19e8ef6a1970c7435350c9a0660caa847c669211d431e36385c48bc71ae42f150c5810200a2861c14f026d43060ed825ca17f168c3698834a17b0aac19350bb846e0ca285cc5e70bc142de056866504bd1d163a28842a16b107c056866508cd42ce0a9813c8f471e8c34950b18bce171a857c6150a81) (ReplayFast.packedGroup 6 0x4b40ee8175049a031a5b9c6210c621132248c415096d122e24584909653199c395456b86c20d4c1ac8b728137390c04d8b29051a3b94823856a98cb03a425b4b3781ce12d2595c1e1096d2ca64b08df6956f01bc879400b825a002c0ee4961a08e0a6248ec66d0c65244e10d829e921719b480d47698cde0dec39445bb8c32189c22641638a7a058a2b5c56b0ab6158c595456b966e1574594409b8bd616ec1498295051a3b94256842b1c861da425a80e301ce3494671807901361d1c7f080af0ad63ee23b7c07300d612d23b4c415080e104c28c86970dd116ee8238ee50bd616ec6fb475380fa1d4a2f5ce430b2e38ea2e1d10b02361af407c45bd87ee1cfa2ddc0e9096a138e039829e892f3bdc7ce84698c721abc19e870087df202c3e141e1887a110c31941c3840600bc01f81450e81032629d86bb0d4d01de26e84e30d4d01560a180ef030a04340f080b080a70fbc0288053156e032470e81c31bd2015407480e101ca386c68d8cd507e60fe403c8e191c2e125c1cf8077078613342728d49205a10dc04c874b0e8e1d7c7f0810d016203b407781750272361a03bc42b038637a402a80e91c36100471083f91c2e0fcc70c80e519aa038468d807900d6032470e8ab700a601441f780770a1a14ec26684e507821b9c6a48dfb01321d2c3af8111056e0af40ea8dd080ef070c6f4805501d2386c1fc8e1701ca33540708d1b00f2125c1f98e190192387470f8077227614446c381a9030a165c5534077838637a402a80e901ca0384210848f0c32113202ac1c31bd22adc1f780551c2e0ff41f883f91c42386470d821d1e2e00cc03b84b508e211cc234844f0c423cb42ed8285053501de02a8e1707f2386c1f784b680ab070c6f48ab70072015470d83f308023864710821d1e2d015601c81c31bd2032470e8ab707de015410e8075008e01146c38d1b00ee13342728d4901de450c25b40778092377c1f780c91c3a006c2dd80471b0e0f0c21f86e10e0e1b9c6fd82ef12160bbc48985511239015601c81c31bd22adc1f78f2f00960e7c03a82150b8610fc02a8a95078d015679785c30856070c6f483ef00722adc0258075042a37441078ddf035a086c6fd85bd19aa38840648e1d00a6014402a84cd09ca352415e914b022217ac3ad87610efe1d340ef8099049a01dc03c8d1b08e6032a2e1c1c31bd20fbc01c8ab7009601d410a8dd1041e377c0d6821b1bf60e7c0648e1d07860f1426684e50b5a352415e914a8207040c041831d02e1070e0e18cd50ede16f6710840107fa386c70b82dd81ce110405441e18ebe1d5a0e1c0c91c3a2adc1f78c6318ca070c6e8803705ba35240f0876f1c423cbc20083fd0096386c70b839f078e0f0c2e1842b0a76143428885091c3e361c3539149036616f468d9141005202243b48db10a7a28da2dec05100f225840648e1d00a613dc28685111c3e361c0778185025d16062df83c683c30b740e18dd1006e0a1c55b83ef0b7a008c00c8581043201d48a38d1b01c6386c1fc81e11c2d451e00c83ef006e2adc10c807501da00942668095015603ac8a38e1907e2385c2df91430789451e26284cd1a92032470e83ef18c631948169146a2a7040c35351478432008c01283e90db617e435382af03a116062de80ed003a008c01284cd05ba35240e18dd1006e2adc029805107de318c6328e211e5e10041fe8e1b1c2e04343ad8fe12282346c03c902d228616045ef907b078a08fc334845308de11a42e08e09016602c470f8633049a05fc11c831f1b61450600e801901c611cc06580751e8e19ac0f485e08b7b133416e81c31ba20a1c1f7876f1c423cbc2008e1b0b7a01ac10691531bbe38841fe8e171e5e0b746a48ab700a601441f78079205a095483d845301661d5c09d875f1b0e43de077810c8b7b3cbc71083fd1c2e0e7c2008e1b0096352401b8ab707de318c632807501c6346c2de83c50b8240b45ef907b0cd211a431981b10052178405a81eca05b032470e805309ee14342888e1f1b0e03bc0c2810d220e20da2dec0e31a3635240648e1d07de12ac8a1907b01de14446c342dd838637440648e1d156e318c63285bd09ca137c2738e1707fa388416e86a705a30b4408c45bd8386374455b8c6318ca40b470b83fd1c42046c16ec219004603e416e85bd03a140b60e18dd1156e0fbc6318c65205a382416d811d004a0f1c2e180f8a05b070c6e88ab7071a37ec16b8120968b08340f6477d89ca046a0e1c76f03851d3e029805100aa07043be87630e9e042c00280968263014c0288007001604c20e1c23d01923874029805100aa0fbc7108f2f07fa385c1cf8b45099a13946a4902d0e96025c04f8005000e10ac08683c50ec216b43bd81c2a05b032470e83fd1c2e13946a484cd156e014c3af810d01da03bc6c3851102752d167978e2107fa385c1cf81bd07de0f1c1e1864d152b1ae42e3478180d6180a3bac4f70a751dc607b811a8edf03243b88e1c8b03032470e805300a213342728d490263025c87b810c8193014c028805507de100c1ff83f507f6388470d8e191c2e0e7c2c08d870192038c07380e91a3633546f4807902620f143ba85ad0b7e114c2378dd11c3e08f427c818501621d5c3b58779025e002c0e1413187fe386c06480e719aa038c68d80e91bd201ac1fd8e1707ea38641cf84031c42))) (q (q (ReplayFast.packedGroup 6 0x12be22084ae8fff103c29d458381ae116c2cb853d01621ffc2c1525380f602628fbc5852431441e0a1910723ed49461088308a49f01e406980b0a49b450409c524b88120f92924c0fd0275491e10c8f16a48b03d409d52438a7a05fc4c847298cda1ca22dec0430b7949060d982b4a47f003c00b8074a47b03e408d42d985b20b24353522b832248aa91dc439013148e61d083c4a46f20cc40785d69e8304647a080f8a46b010c1ce906a83a30b240e85233873e2f7c1f292318cd21782917c10502e13c7616a8f1ca45b02140438632a457143c87452298826054c287853a8b0310442c05227841a46aa912c4590161488e0358073014a00841e151ff805a47fa1ebc39d0ba20f5a910c19320cd1df607b877ca1d3054c874521f88da11e4319521d882612da90dc3f1073a0f541d887c90fa14866336872aa3f7122c21084890b7619c48fd483986620d4c41c521786f607b290ac5851f491c561ab82290e29484e2c28ee4a4231b3c1ae82fd1faa3daa907c3a307912f165e28bc3241e1554512520f9786291a242c47d090a18ca906c26704e618ca125c0f1057a042a121c2430c16092a905c1530a1e04e277ec06d1df913c626085310d7613c2883d10702193c0e0748f02a41302247bd4c43a39629ba61fcc3f18f6328415f8c42a40f19cc6355205987a052c6365203857605240855201828647de077812c9ff3202c3fb4c81a3ee3fe464051ff8e821d8408651fd81be47ee04080c6a25b16942d5912c988b053c07a811a987f47ec62282b9187d47ee15d82bd18f947e662e8c5f071a31628fbc20503fe31da8fac73d0eba04428f9c2d7238930d6020803d186947c604080caa3c710248f151ef8eda04ba8d9c14f236547162d285ab238947b62d78c66a3d7010c01f8c4ea3d31a842d385a90a3a146c23783e6a3cf02ec24751dda3ba31b28f2c5a50b5608640e844d998ce1364636480190021d0a8f1c5a70b5214341f4487190de21c403a486b90d221ac03a51e1832e05b28efc2ef189147762cd8c6aa38300d48e051db82aa0482525c5a50b4e292c52747bd80ae1ef41da4a4b949a17a452551d9949e150c53451d7942e17a450a51d58b4a169c4f589e90bd2279a8e9d1c313bd474642987b5061d473e2d285a700be017430151cda37e1bba651cc7b0b5e328a8e5ca710bd229ca8e4c6032039471e2038492a38b085c0e84bdb8e222f745ed51c398ba315415e8c3ca38303dc0418f7aa37f16942d3807100de180a8dec0e9096946ee35f870ea3730d447ff8ff3072946de30c8621050146d60db82b4a36703d408c51b1873e0f1a8d7c21103e146b607a814f027546ae0d781cca3531b047fb51a7856208d419251a58bca41c42ef51a38b9a08642e24b23893e12745914e5b82ae3c8267dccfb1cb608f474151a181ca03a4225519f897e15028cec6cf1ed5466e10b81d4a30b46144e550d38686434a870c4c121c146663ce8712939f273c4e8483d8b4620f28cbc66d0b160a728cac80b1efd464e8438f731efd46168c289c6939f272c4e789d5139a151c4e9872d22e6267a8c8c72d139a151c4e9518f9bde386c1c58dfea2c704ac6c8515782a204f2804c6cd2011273e4e691570caa458c38988571016273c4e1849f0c7619ec149899e939f19548b1871310ae1e44405914b13a61adc4e7864f0e1d273e1978343133e26f4149863d1efe19ec2f38495093a127c4e289c30c9e10844e7824b012a1132794c5a71e5146367e3885b1ed53bae3628eeaa3170d747b551898bd2194c7bf5187a10e267a8c2c5431399460e14c82931d0946067b586110619091614982449eff18f47bf49cf837a06fc2e389ce886310c41245129903a1e2a418c61710611e8e89482a50f453bb61e584111dd945fe10c81d4a2fb10441e546b58d6a27328bdc4c30dd210441e251798caa0d5c89951778bf21bba2bdc3d31ef215ec42b87db08c51ad635a914b13a545ce14c82931bed1ad635a89d522e618644cf89d10e5a1c94391855905320a4c7885175813627428b9c6a90d6a27548b7c72d0e0d45ae14983908d6b1ad42a289caa2cb195431d849f0ce91ad635a88530d02274432a91648d6b270c35a89c722d6272a35ac7b513861ab435a89d3137a193c354870f22de0d0c8b689c0a2e3179c1438676a2df1a1c354870f065e0d0c4e08357061945ae3da914b13a61aa4327870f065e1a1c8b589c106ae0c348b6c229133d45ae2af86810d52274432a871310ae202c2a289c30c9e1c3c1a1899f137a18f414986b30cee273c8b4c5e72085459e1ae89bea2cb1c4c8b1c55f1395424e3528f2f21260caa8b0c3730315457e0958d94a2b3179c7b5829322b2215a8aec2db09d9456e1558ef505c2055408d4807900e209a300c64d088e113c2e280e70c0217fc03a5159901619da8abc6cf137d0cde35783370e0145567b88712a297151c4e550cd878213ca597c6fd21992c0e2a38b2e95ef452c5818af10a8e2bda581c5430aa22c0a8a5caf315fa152c5835149895a12dc0718492a28f1b6c35341c1857a07028a1c13b2283040407f86a6a2770204879c0df014540b611781eb0cd609f26a4cd490e75406e30c8627089511462f286028893114430f84489f730ab41844f2f856208d41954f278ba2077a70cc0010131377e1e383c30c9a3c9a6a4c7670efe) (ReplayFast.packedGroup 6 0xcd4378835105521b543038f010e014d4677c868f8c261a3c186530d8bce4c328b8c1eb22e14d3e196832905560d329a6c35913810ece2d783b2a6971ae497153498d2e1bba9a3c4010e7d4d16338848ea68708c41ba8328a6831a64377533f9f86421a99ec6650c2d4cee024804b0bc907760ee87858f0a1db259ecb0105122cf2363c6c72131206e0ed881aa2d72f7c2444f9da10e3e748b55109a21204b22e4c64d0b9145ae19f916aa64f168c993411f81f2047a99cc6f705523ffc36a8efe8b63190c7f687910b6209241d6809508914cde8a28248a66b02e407545b18c8616c2999c1d70ba94cc60418170a65f0f1c224532d803a046a995c38d1c254ca68a98170a5830cc496053278da220d27aec25d1eba1752992c1230a4142e63cd880b04ba19dc0eb90b8a00308ac14690010619359633385e08787103c1e14d639aca358a991c29323714c861498394a63f123c20c8616885b10b433d531d866626e2550c02115414c6e210844c954300940b94a9395420ccc54953199be636ac0bd8d809d63192430b4d6589ae136c7584d639ac613546b253179c06360c0c28d16a62b12f42bb841f0a813ebe32b8faea6270ddc118832887731b1c1dc50f186ee43c2988c21d053d4c3e26d8d66a61b0bec377530b81ca02a2984c6190c4e111a983c40f078d49d693a832aa60b196433b53038bf217827c0c0211f014c061ba92d2969327bc19d89ba9627171c2e58405073e19341e14ac996922b24589526d867649b297fc0e720554bf679a827d050a4bee10a92e4900f18dc2f49189100e436a97cc49508914bde10e82a096930a4c1448b48a5eb454c0b552f3808e01140d452f181d20a82564c28d15913cfe79f8fe70a414bbe15892bd06594bb631e8248a5d7112422680391f054ba637a84bd10654b9e14292e581c20a821dcc64d0b8a2a540e483b8a5c717348d181cc9f5719c47d552e186ba467296fc23106ea0cb296ec083014d4b6e7bf92d9903a2092895c33313550b8e15592d901ee3bd489582e2a5b30aac8ad81cf00de085c08d82e2a5af08ac15481db0f530bd412e879b0f5145c6335827d22e2178296ac5e70ced4b4e1188f42a027197c1469012a5a302ec24552cf81ea04e2966d157027a053c17152cb8d9e3b5c77c8f6b0c223f0238ac6590e294aee014804b25754a6695e8f2ea027076c8099298a593195419d829324214b1e19d8289258b089481252c3867626aa960c2fd06a23a9295fc335045640447e18fc08c1f15e40af87190e2e1844307868b0f754af600f802302d54aae331828d1dde1c62894c28b044a44a41244341868208941458ee90f2740943c9884c8f3b1e747b550d7866e3f0c86b52998bd2213a91bc5a3246d2cae0738b2a8c031ae430040c98b4e0322882c5a72209432637e90c8812318bc04852918c724aaa3b2c14b0ec948d61f89234a2f713748bd50338dfa40ca81bc04b206d4636367918c90730cc441c528188064a6293fc0d3252144c631c92808e2b18e493f458386661c5203ec07d0b05430e07a90c28af719842bd460d8c1a44c2304c6590c114ac615492b0a577199c8d2519d8caa467294bc403252d4a4e0a4929284970524125522581ae48921ebc3fd07ad48ce2029232a28b034c8a24f2783fe3c9a0e0c203038143662b690d8a24f151c89352a181ca4aa293bc4772541448e1a19276a227045489141d1842e07423bec1570ef907e60fc9112907b197441e52b9842a073a890c0d72241447e06e911ea0831ae48204837828620da416c6cb1059205e1d18816a56f086c40449c1939e27028d8c405236147c606f91f0a56b193c76a507b880a41ea7a4c1af1e913d1e2028f469e6b00dc79a52b38ce20314142518d86d246347a852b184520da41864091a2a602440b952af86620a3441c52ad867a0a348038468a5170abc94552ab8f3a467241cc353200220e285ac57721692fb69358bec82df086c0b752a9842a0a82953c2150399498e1e19263078d4a9607380a8a5471b142e544e9880e11bc1f544e189c213a435352a1833640fa94fc03f028e1cfa863c1cd218e073a825c0e308ee0654825529d8c3e123a94dc67109194476078814b22394a66105814d0e7d4a5e0a6852e800700c43e5873f00060ec294ac0e520551d3e3148631092504c6098874ea5270af4088529188724512947c01b07894a2693592889e070874781528d8122023c319528b855a00a2944ca6b148e15445314b45835e2d1284cc6fd21314a1e337837b0e494a1615682af1f214a0e90680e101194a0614990871ee73dcc33d527f851a19da141c40707cd09ee141862904f549f632c825ea4f7168c329881ca4f31adc38551bb8c9646ea93bcf430d8649d6310870ea4e73f3c30151618afa4582850d0a1089933ae7bd8ceb073e1a9c1588028a4e316a42d283c690072084401859ca2c343648b0877310b149ae93585430a8e2942937c0a3089149b60df8e48a20f03bc883526b94ea152c52450f7828643da934c3e524620fa2933c43724cb01e49324eeb8c9a3baa932c0d30131498e32685c6a4c306b40ee525f881201d2912c07d24491d963b2810ca4bb3a041768e74a4b71b5c8a05153820a454a891c01d0032004401191228fe31aec27747658eca1fc42965259803a028a92bc411078d49561cf84050785)) (q (ReplayFast.packedGroup 6 0x14c43744ecb9a6e11847654d399d9e3b3422c8d38a64b19b42108492a4bf199c99d4ff78d6e3fda923ce410ba238c27e2c28d07de4d6a7afc647264933e601b924699db33b467c821103d93d661128fc49e9f011c025852085f31b2c0ed8f9306e2215c42a88130f4e0be42eb4b138d7217e45894815a41a0232407c04b24bd1eae33282a906a21b540ed8f55101e20543da87370f563d3c7af8f58a87f10841db93ae84bb197c12e534588424d12a1ec6811ed546d620383e88e371b342be871a9eab1b447aa42f58da60bd2418c6b11061421625e90849ae3169c1f186691ae21a9c2f29141236909861308492a7b710a40608492a73316849cc52db8c7a4b6a9a8c63d27b609127d0c6f70e02212c42193511f4150ee4269010862308ac188519d86d24672a1cc6390e0109761b28f4f03b63fec12e54378432073a11ac2b1046a0cb2a1ad22d207550ce81d8d008f2f089414487969eab19747aa50b18e0a42c433b4ef786b63bdaa18c083005150be35e8037006a0b928f3c4ab23cd2f565ee8bd495170a4c5454b138cce2c4c9b043ef87de0e52589cb130bc13f0e7e193d09b1f347c0c18d8ea6ab0ccc7ff8ff326a950b60d88238a85718c422354299d3216bc72a537b81c209ac9bd542781ba036c124542587ba12228cad19510ad508e1ae8804a1ab0d8486a431186d60c42992c2251dc51a3638c87170c221a3223ec63108fa0a127d0c22b26793d462ba8fa085f30be41e693249dff1bcc1548eff1ea1508632a8718a83f0a3419a83531f3e4042a0ec49d26b5506e33085750e254c560ad9314a8333dc47b552d99096202c38a48018b424b622fac8010be9505e2568e3aa82b1cb490954138cda1222a08c40907d13ebe1468faea81f14c42c7540d8d56421aa05c58b28131cb477254078b163b92a02c64f22df1adc8b754038aca20863668820a5570d849555401881a45229ffc28d044a4bb29feced723171b3c8c553fb898214c428d52ad85fa4ab29fcc72d01354126244848d018a16423b5cbdf2091002e3b5878300154fde03c80aea7eb103c01c804501c205ba851c14b01e2428a9bfc23126fd4fce1078284a7e3029c96e82370655426e118909aa2bb3bac1e0915ca7df0eb408484f2a7db202c3dc53eb81de47fa99fd33f1ffd4fa620e8616a7cf12fc303460f9ece489c2f0436f86de183a5aec6a316b90ece1fe83b2a5df08d4977531d866a4c7203ec17f00f91b1e2d286c68baf1b2c2eb50db8c86436a0e8c1b303a135260208d4899d7012c67542f585520bd47a7516d845645b29f2c49508994f8e2a78a228d871b0c7fb53e18e463c7c3934b13968a2c4a0dac1b503e94f7e3338b450bc1140e021803f0a054f763259358a7b71ce418653d9818a3bea9ebc657093a19d29ead141026d44f6077913ca7a71ed49e8c22b06193ebe31d8faea79f0cc44f653cd873e0f129e5c49d0cf54f2624f863b0cf54f1632a8674a77b010401f82f88d931b2427584ef077a4ef2320c5a10c824f129e3c627089d4f1637b86630456185a9e1c6c30e152ef624e849f17792d5e24f8b56a7830dfc0d353bf881e13ca9dec11700e94eee1d684f28feb19c49dd460f8fea3b9c3074d79825635e2851d0a3021d4eee062827ea7730c2c1a24d7187c61482268c2292771133e26884cf1ae14ee632a918ca76f19ac2f050b7851642da9dac0ff027d4a4632a9290a7530aa49d453b38c324eca880c19522014ece2dd844f081a12d29d8c21b1e6d456e15582e701ee456a9d7c3dd07554eb6023804503414eae114918c85eb076c3db87a705e941f620d867520fa118a8b8d141027d08be1179170a75308a419c87451f860c32869c3431e8618848694eb188363ac2259c4b320114e9e3618343165d4e9632a9008a74719c49b453a1a51a05c2406c1bf21b62034162512f86da198c115912ea73f199420d881ca67b107c99e539d8e4a1c9c336858e9dc33b8442a539b837a091a2ebc65b0bad1ece19c82290c8e1eca556c57115591d1619c911a866f0a9c3a28336a73318dc30b4b65810605ca5aec6950b4a3cd41704b5996b22d9424d8b5ca72f160c3c55395944e0ebc537538d8c924e326b1c039006a358a9c9c2cd0d4d4e463da868f1dc54306112828921814e3e01b803505cd4e36330841b22654e2e11c8632a59f053c967538987c619a48d2538786c246029c1d3831361439614490e48f2f168c32f81db0f2d4e162be8bfea7031b0c3834b51a7022d4419e8bb295b34de456c5383867e29d2309c6f30c2546063318f6a8f3b195431c879c907f0cec41f46938d320a8c387832f0619184e3068693106a3f1c42a91808c1b184c3064261815609829bfc0bf012515de9bf85770afe15e45f04577983215dc5f35381866a0cc45b35375a6ea2d9c19d8b06a6ff2aec5588575154d4df6323833f0f394dee1078296a6f30cd41998b0689c701b427153778b121c9a9bac33d13c94dce25d860713f94dc61aa830c958b0a4c1468ac4a6df068438f81a2a21303bc0a19108a0a34144097536d86f64dae2c59218a6d34a349945367866626c29b2c37720ad4d8e24e8e88a6c3199c2ef5305851a4c129afc40f07954d76337935ca6b70a349ad535d8b123c029adc6590cf54d6601c80370b994d5e1ad8396a6ab0d6c1c953538cde3c061bd872a8c0f) (ReplayFast.packedGroup 6 0x1c92036cc6700da31a405985a50b5210141e2842b2362169c7a3804b0156188c31586a10d2a31ac24791e318da0ffca3484ef2382166c28b8c52816716942d48c69080a0f1421591b10b4e3d1c3508695088211bc6158c6f228a06140ba8c49190e430c277406d98ce01b405943d98d2a1bba086c14327d502ce2d285a70b5231ac206844124e20f14615842b005601e40698099228a1d2c3a381751fc202cc126810d28ae315c12a8fb518b104363af87c7099a00f463983f7021a31b4a2f8c3d21ee31241ec8c5d0292082c39f43d9996a31cc1fb83cd28ce0f6427b9156821b0fdc01e86a10d2a148c94084ef18ba47cc62a8205253e430c624406d879a0fcc633806d0219053e35085a50b521a541e483c5081e13ba086c62b0c4602ac24a848d01ae00f42d285a718a6043463d8c49147628f444191c1163630f40768143029e103ca2984cd23fe07dc2f6860318e5053e61e86a10d2a13bc63684d71465043606b84950c56169430d85a9089a30ac1e28079086e0264207875118da1f9c2cd84a480db18ac1e6862301561254246806d021a151c51b410d8c560f3431180ab092a123451b806d0dea14fc2a185450c560f3431180ab092a123430d8a1f146611341de8a3f0b4a28ec52089a90c86025430d86950e1e0cbc2d38a3d0c4618b42cf85e90ca644a44e28c730c063ed4109827e80db043421b842b0b4a16a41e2806d015230aa086c62b02b60f3431180ab092a12341f980d70c5a1a8c25287e11fc24894086832f0656282c0af8a36821b035c252817f0fc61ff43f287ed0ebe02ac0868c5f02ea02ac64a8c6d223a30f48d980f5259e053c16a811b09ee3174266814d0a5504360ba945f28a613342ab815d192a31bc61e850f021a455c0a48c5c8a2f035c05586230c56169c7a38bdf08a6123c25285170fc232543a94bdb997a327c65c44418b4a16a42068440979f2f3c5ed4c7b808e03f458d4c4f8b4a169c7da40978eaa025a626c045218930be99680a2945f449c53a8545145d2eee07a920a976f0adc8d94b5d94d6154c5124b49808a2d225aac5a70b5246d258dc5ab0b5200cca18481f841e09ac40f4b198aa22792585c26f24412b76126829e95470d7458d4a97808207fc39e48e381de40e241dc35d1631115622a8a0711c620ec5518cb106a22d545dd833d05fa0d2465048e388aa0d3c41d8aa30c5a1a8c1a683249077281c22a8359107611541a788e3152d20ee5518455069e188c31685a710763c1c13e872f28b520ee65886a30d2a0b941708aa308aa0d3c311862d1076012497b828116920cb41a5483b99621a8c34a82e505c22a8c22a834f0c4618b413e8285008a20ea551ca0708aa0d3c65886a30b4a169ca378b5d28d650bc1a18a17176e2b741ad835915462c845858c2f289e3132617c62d0b4e30bc97b8c4f2566329c6528f47194530be311862d185e0a02585d46f16ba51ac22a8a0707162c2c62c4b5d940e11541a78cb10c5a1a8c2d285ab064a2edc56e835916422d740e98c7b16a92d76311862d0d461a545ae82e1289e09f2a37c45528cb0d44503483b969220ec1a5445588aa281aa2dccb1289b16942d38695289a1baa97bc5a70b56083c0f84fd9a5ee0124311862d06ea3f6497b53998d564cfa617d13b185d115622a872f18e94bde3519464a22f517c377502998a63256624817718653136316862320521a8435185a70b5616a478382db04fe09f41c080bf0332064c88b4b49806a16ac2d4808901ee00a23fac319069111565a4946b068611541bf8ac928dd11565a4946b16160d0c31685a50b4e2a0c4dd945b150e287453e86d30ca608a47ff82930c7a1bdc3dc8c95193a204c4059399070231342e986790fea11545214b0b86860cbc65886a30d2a513c1728c4f050e32c42d286950dde517c97b91b928c22c2a97bc5a528c22eda628c61b0d2a1c1a627d45525ed31362d385ab042607c25a4cc5f28e22d222e8cc4d18a21744627547380ba073aa38c6a30d2a32c4170944f23f1477e62e91df18ad51be14c8c9498f70bf40df8c7aa5af1b4c32f836525ad51b60388073061151ae50385a528b626ec4f7900314f9519ea338c68a8d318ac30d844ca8cf315c2e88c72991f323c65e4cb58b4e16ac8d74c8f991e174465a54659eea4b7aa2dd45b150d518e10d92f099632a1ca2d8cb089b3136461e523f85aa476a658d23f18e5320e65e8cb10b5e320aa30d1ed18e53dd60b281671ef52a5e58f835b152d238e31686a30b5616a44708b1f11c60d445908f75065948fe3718c7499570394654d23f014530c66188ca9086a32aa648cc2b18b208f462a429780ca018414b4b15962a0ccc5dd4c2f992231ec11e8c2e994b32142e88ca4888311041e24c878b4e16a428883e898ef31dc2d78c86a8bf1394a295007a00e40428f6d1ed18a9517620b8450a417066c905545b8b4a169c54185e914f92fa6329865717d1516606f8074a8af084c40f54558b4a169c3c0c06d0f01514e2079270993f19cc64f54518e5e1baaa27c5a50b564ae2903cc73240e3162a26c6ed082e3ed2904c0fd2411512e3768caf882e180a61dcc3b195e095c64e5449882612d2597c6bd271e2cba7ebc4131fad37666ec8ce3047a37daa23c34d064d511636f8f3ca53b186494e54439116226c2a38886a8830a2414988dc9d9b)))) (q (q (q (ReplayFast.packedGroup 6 0x14b63138284895312a42bc857f128112a645485751159015e1ce8057246a1f5c266877507a9102e109840b0bb6180a202c4052799092e071824a8883059415992de8497101c8a841c18382453412543ff8df21bf41a443f589be139c35343c98abe2842141c547142107e615e8d68809b0134624419b80320462096d26b14c501360cd80d12056066c026804f01a216942d58c5301e607e40ef8c33192a035462c92b918aa4adc14c82a1049a083c62b91df025a1e1493041f98336034492c41df806616ac2d48c4c833730ac0cd80d918b1066e0cd946303bd066e0ef812f03360f62089c6a1022614720efc1df1855066e615819b03bf036c63541dd80da0eb42d78c7719460bbc625419b882630ac06c80d301a230cc62c819b08ee12d20cdc19b025e207ca338c7318d2312403683ad0d4216942d38c6f0a4213f4606944f23d9044e20391e880a301340288112833711cc0a7c5a70b520a0a097c415189d044e089812e829b077409641138eda1f541ea410f8b4a169c301410b8d662032076c04300823222059c2ed220d0276350869509dd01b66338c7500da30cc05985a50b52027492b86a10d2a1b8427740b38b4a16a404e8411078a495c02280390c56186c2d5945f18da02cc635844d07fe037c040802901da03d4089811518923ec48f2814703ee087c109821d18aa317462b8c59005e0bbc0d680dd1a9102ce2d485a5013a517c6368411078a10ac2d3844101661b8c6278c2b0c0631a462e8c590a7e07dc02183f5029a14b204ec04502161034071809d021e4ec4364410f829e042c04e8c73081a49c435086a30d2a13bc9fa91c305ca475204ec40d24e2038c220814f18aa1a8434a8c91013a155c277409d888230ac62c80d9029e324463985a7016631a41fb80430b4a16a420683c50856038c62a82050072517c5a48c6d013a314c62e807b02aa211c04c8f23028e1d2c62b946718921e0c0d681df15fe093429e927718dd042e639814f18aa081401780450072169c2d58c6b0802042ca2f8c6d021e3164903875101ba066c3bc929f189203d47bd8081192246bc62b8bb703f1066e06e87e528be31b42cd84a9085610dc87f8c2a821f042ca2f86950dde042c02285a90b5600e4635810f01b630ac040802901ea3124a2f8c6d0b36207c07086a10b4e086c79b840518d2519c28e84fb180d043e0a78c55103e315c0d680e10216517c6368c7318d61004102802f008a00e42d585a9021e30ac040802901da03d462481471a920bcc1778c6318ba09bc489410f98ae0104a2f8c6d18e631ac2008c55040a00bc2d285a9021e1d043f7819b18ba14bc1e484cd0b364a5a297c09528d1066e639840118aa081462b8041005e043c3a18787035a086c79b840518d22b74793410fa8be31b40a6814718ba312410d8f37080a519c08783bd1889043e2d384371455042e6398c6b080230f40858c2b01b6066c0878149029631749fa8c6c821f053c62a881f18ae06b40208c73040a00bc01c85a50b521cf43a4875d0a5e314c929810f0b7114be40f8c5701c201142d585a9011248240148c4901da35241798b0b18c5066e085814f240e32444db410f899a10ac1e4410b987a042c0a4814b18ba1b94636410b808a16a42d58039010200a40768c3d18d631cc0a78c550d42169434a810f01ba316440f8c57035a066c126852f0bda042c3ad877f1e4e167c63445eda56e470a297c6a10d4614ba0cdc0450b5216ac01c80810052037c35086a323e2031c0cd852fa52a041a0cdc6230c56169c0cd813522d5043e639814f18aa08140178c6b080217b43a087ef0e7a1d7402285a90b5600e4040802901da30f42979453099a043c37291c28a5f30f42008c6d0b36135c29745ed8d42169434a8043007e31a4624859f880a46c464384ee829f31cc022862b0c36167c2f68c5d04161d1c61e944f029e00b40a4844d01be1d446369453081e31ac62c80dd240e31cc20080390b4e14c429c8bdf00ea31a4106804328ce17d23a8c6950a461bba3a3c5ed0d931a5488b45ed98e6167c10b91f30bda31b461e8c730d421a5427784d7149517b602280390c56169430d85a9081e05641e294590899167e02280390d4216942d4840d01c649c41e2859f042e471403a81590d91167e2d380b318d20fdc2208c2b0056103493884cd0b4a16ac62e859f289e074c79a8c59056e315c06c823f18be0b6c61e814902221d7454b459f98ba082c2d380b318d20fdc02185a50b5210341e2842b088230ac04e945f187a513c0a48c590a5b0364423409d8b4a16a420683c5085649c4266844118561a842d3869518da13bc201814d1692314c03d809d0e961fb494b852d0b2a13dc6378bdf08ee31a42c784fb033631222abd45f187a16942d483c5085649c42668c2b0072155c3b0874d0ef6027c04e80d9000e31640e093f518b9155e61e85a721ee4a4c6248c5d190e054c7919467136914fe2d285ab286e3242059c4731e8d01b663380b300d914ae17791068a2f050c89e44a588a615a42bb40b38b4e114c7a380390b4a16a4634845908c231ac637840d088249c41e28c2b099a10ac932874b0ebe1fb4059945f18da0fd42528c4909f6051c29644a58156011c07a902f0322430a059c4cd0c461a8434a8c3d09de43dc624850f2456314c2dc858d0b1e05240ce8c5d0dca) (ReplayFast.packedGroup 6 0x18426782c300ca00cc0338449096a1084227829b0c32114c01b8eeb099a018c008875f111e17bc2f485f112c6177c78c847319d239446ab8e651a4e036401e927f021a05d409c8d968ebf133c37f871100c2223c2f485af12c6177c78c80390e5e3b1a267c7fd099d1d467c988ba899f23343a882c3006a00dc3af86bd12a6237449c8eeb12e61aac3d9892d1dea0aac197942f05120d84267475f8ea20b0c01b895311ba24e447f82251dd60cf477482890f2625ca3a8c54b110d184e23091448c1b25cc29f8938899f0bec80342c390c6133c16187510c1a1ac435685ed0c261d7c2fa86c9055625f4a1787a385f620723afc4cf0c261d442f6835d27564b2c32a88250fce25ca309c32f066625b42fa460d90c6133c3a8860d0556403c309833310f1184e431860d0546133c155875f0a5e0b0c3a8861310e61b3c9d58f6b1252214c2d092e91249184e26787510caa1e8c30989188f470aac49646138ea21b3c32a82a305861e8c309475f8ebe1d4448d892f06664eac32a897c8c1b1d4443184cf285e0bec35e938f065e1d7c439881d0c1a25f240ec35d05263f5497045cd806e00e432685cc8c1b133c35e938f065e21cc364875106ba2214306881c910b0b0c4928543124d20763a886cf058608a49d58eff0caa1e8e25e89648ebf1d7c19f8751121e0d7494889648ebf152c16144d39faa1c62267c4d3099e1d4445c88cd08d2210c76b92e1117519de32a8676899f018c030806500ce21c43af84cf12fa246c16186b10b421d44367835d054a3db442992e912cd133e3d184d3119a134c161875f0d6216843a886f300c600d401c8065061222ec367835d054a0bf47b68d6310aa1b8426788348f471adc3d184d30ebe0b0c266806300c200cc01c806500ce0c24377853b21ba12d422488cd117622fc46382fd075e127c75747a38ebe16b403280670c06224426988b909a61d7c1618063006a00e40328309119a22ec2f482fd261e3aca269c81d06761d7c0df888505861ac42d087510de6018c01a80370072019418489190d9e0bf43d18d5509a6395a442c2c300c200d401b803900ca0a4c1508e4d09b6354a40ec2c311e6150c47a475f85861d4401b80390ebe23dc29786b90b96240447f85e711721ab432a91928ebf1d7c46482c3006e00e429786b90b9a193445f8555119d1d7e3a8875f103a14bc4be92c912352076031806700ca01844af82c30a8625aa3f3c751006e00e429786b90b9625f42f385568ebf00dc01c8ee91096202c3f386b90b9a19343af47e78ea225cc96489148ebf1bfc1618751006e00e432886b90b9615542f389390aaf19547bf42c380c6018403280670586155c40e87e70a5e257c3af89370a8a25aa40ec037122a17b477589070a9a243a3f3c55705861f9c4be888f006e3bac49c87fd8a9a25923f3c7fd119e018c030806500ce1f9c4b5854712bd1ff63a887fd25c21d4442d87c506ba203619f93208ffb18f432a86cf006e00e44ba92a306ba45623f3c0371dd622fc2a688c48fcb00fc086455785861d4401b80391212253c35c89530b96179c46186551efe3dc497042c38fce0b0c2ab8911121e1514483875f0a8e246a2abc88b0ea21b3c35d86f30aae214c3f2889b0ebe221c3f6c54510f91f962d0803500721aac8088547065e13cc25c86a510664e3c15288f28aaf1d4401c803509e21fbc3f642c38ea2242416185570fd90b0e48487e710aa214c3cf87b511860b0ca06895485873ffc3f281bf054a1acc19d82c28fdb508c3a847e78fce1d443f686cf007200d427888431dae1ff432a87ef0e251ff63a886cf10863b5c4ad896f0aca1ff23f7c7ef12b2157c4ab47fd86ba1c5a3f7c5650ae225723f6c039006a13c44218ed70ea2243448c86552012243a3f3c8431dae1d4448486cf12a60d747b647e591da24844b688ed068624823afc061006600e403387ec8ea31d443af896900c200cc01c80670fca24f43f389810fdb193c22487498e92113a3f3c7510ebe151c4b847e58ea21d7c4b4854512e11f8e11f8e508ebf19bc3af837b250e4db49a9872d1136018403384b50fc6257449f8965093a1f9c47987e5121e24941a88e1a8fcf127432b86af2262231231fc6350c7e18e49ac89728fcb08c4030806505564b7c150819505011f8e0308067096a00cc01c854d08923faa3afc75f115622bc2a388b30e5a46a42a288a68fc305fc0bb8d908faf34840bd8d0e8f8f373415f8df88f7700d401c86bd0efe50ba3c2c335279d1d7e3af86bb007200d40ba8011001e05ac878877f8d4a13ca3afc75f0e5a1dfc493892f0a8e24923bfc75f02ea00e401a84f10022003c0b9888b06aa1dfc0af85610f0736c438f8db48eff004403181750272255c487812b0eb61c7c6c347799b6243f46c3475f8cde411c392834f00c605d40088039006a13c409c87750ebe248c8af89048eeb018c0ba80110272255c8af890e8ebf15643af8775118e151445f4775a352231c2a388ce8ebf057c19982290ebe46a4a21475f8d7600e401a84f309721eec20e887c8eb7159c8b147538e5a4a223a8c885110e150c4454749884212d23a3c33326451b261a1896c8beb24a4297892e8bdb2454297891a8bb718fc32388c88b7301e4069809727ed167e2d0881d0f1640922abc94b0abe253229fc64d0d724d62297c6bf27b9)) (q (ReplayFast.packedGroup 6 0x22d446084691096202ca0e88c68583005435782c304b20b0446e88d70cae44c424e88da85830a6c2f384cf002a0b0432c86af04b244c41a08945093a25aa160c29b0bce133c161806100ca0a7c00a82f5006e25cca20834d24d90a6e0f7801505360b04466878f0c190b0614d81ef002a0bd415f893b119e1e3c29f8974857f4b64234429b8586096400a82f511be237446b86af0cae464c45a4251925617a449441ef84b20b0c0f788d7128e196417a89490c8a0054234828d1096202c33d849f128507be0f782c311ba195c00a82f511be1abc24d9131116907be0f7846500c20b0c032829b00ce096421584b1001e032c00a8033057e094411e85f119810afe324822500c20b0c032829b0cca106c0338259085612c400a82f5006a00dc64c8d5d1c9e325c16082bf1dc63ac4413884b0cf61c044be41ef85ea23340f788ce88cb126c23245f1858600d40198013006e331c6738cf3057a09546764465893225ba128c06100ce096421584b1006600dc01c8e630872339a0f7c49b0c7601840338259085612c400a8035006e00e437886af03de1c0412884391cc60afc6b74251806a00cc01b8cc7057e339a0f7c49b0c76199420d806100ce096421584b1085e003c16180cb0026019442588430fb6202c33d86750bce09442328c39079a4e7c9b0824f03de34a2128c49b0c760b0c009806504a209549cf81ed1915125e14592c484b30964217c10d12fe0bd44c082c311c20054234884b10161c5431c935b12e2179c086897f05ea0b0c470828d00c2019414f80370072127c397893d2852133c4bb42598586096400a82f511be10bc45185f108d221343e28ef711a5096612c828d0be110be2f8825905ea0b0c217828d11bd10be2c585f10cda005431c872b069e125c21745f185860964a2088cc88bb060c6c04259802a0bd4161806300c2019414f825911be25f422e830912360bf41ac8e7706f24abc497445d84b20bd416188df11660d7c0078061018e019414f8015006a00dc6a18de91a2a3c446e58185057a36044118de4885f19b4161858b053a234c86b890484b3005412c8469109a1f1419e82c300c2019414f8035006e350c6e582bd0731096600a833d058623744b7842f10720964496835f232e22c2217c01505fa246212cd0070aa6183200ac2c311a210bc0868903002a2394032801303da19b447f828d05ea24048cb88e9066a507c28988f7260623ea00ac8ff05862344146806100ca0a7c32c82f5120218e4378810d120600d400780150072019c06588eb11ea12d424e935b1a5e3a8464b88270aa223b427888f107ca158c74d8e9f08ba1c7c77182591d1110be0868903085e229400782c300c2031c47f88d1051a019414f8063002234547888185026e3602217c2c311a222941af806111fe0a34032829f1bd10bd6161806100ca0a7c1618863288210bc17a8033006e14be7428cf704823952217c72d0bd90bd62f6842f0e5a0bd2217c42f068621e217ac42f068617b41618013002a019c17a866721123f3c2f891a485eb0bd4297806500ce180a17ac42f05861af419785ed0eea1bac17d87b3123223744bc835105e91ece19785ed0eea0b0c14b87930f6600cc01b8dd88f670b0c45a88bb0a26232a3bac2c3002601943afc1ed1ac917c61be94070b120f92289c22b04b910be2f686f90586018400980670d6e1cb42f887b30f86169c33390891f9e0c548d2875f1e32144c23d842f0eea1fb444547c38d6e17b4396852f00ca019c8e447b38bda1cb435b852f00ca019c1bc8fcf23911d7e161806100ca0a7c45188b10d930a346fb45f58d66433a2f8c5ed0e5a1adc29782c300ca019c80e85f106fa49ca2f8c5ed0e5a1adc032806306121bb480e801300220ad42978067280e180c2f6872d0d6e1be41618013002a019c2d386672112469479e83e483f307e475482bf1acd17b6086889e8b3f076c7aa4555a26a0e52217c0330072193c225410d8b3e0c2c2aa842f051a0d84161806100ca0a7c3af852f0cc60434388803700720dfc7258e870be220942fa88c90f6617b22fac6370b5e4c122f8c59f0aaa198c76b85830be1167e2aa842f051a0d84161806100ca0a7c3af8663021a1c4401b80390b3e1b242fa88bd06fe24147258e871f2616bc8ca459f90c60184032806300ce167c19d88708b3f1d7c297886f111e10bc2aa828d06c24b1c3c887c3072910be161806100ca0a7c3af852f0aaa198c3798033006e00e44b987e7125a1b2447f88cd06760894321878f037e5104a148ce51c9a39242cf8705085e106422789388fcf155433188cd12321ece19993aa8f270a342aa475f821a226a3a8c03700724d642e5863525a9172621b8e948aab0b0c031806100ca019c43541f9857207e2267c03700721722086c10d0aaa1ecc26787510f2622ec146875e8f671aa435686ab0b9a253a3c9c4cf0ea20a2c11285550c72195401980390ebe0d84843833f22623e3c4258495122e406c85c475f8aaa133c31c8655006600e47c9885710164be433d4751899e043432a82c311b2234c45a86ad0d9e0d749be45f185861d4445a455590fa04342aa8fe8821b04342a6855312b9043649980350072043427887ee821b00e40198449092a133c31c803509e217c49e285e7021917c626788251dae20844ac854712ad043601c803509e2) (ReplayFast.packedGroup 6 0x156c557491f8aca157c555460f8bf2183a488cbdd1221246e0128027056924662af857515d91296252855f0ada2a9248bc55f15d52456039806f0a7524465e78bd51831243e13a90270c65042e2f3810a921b1af4155834324e924262b69420920f0ab40e74905819e033400f806b03d9240e15383310619240635384eb075a01b247fc6b70e5a40f247dd46d0ede12d4034830891ef0acc0b2832691eb29dc543849f146123ce0f6821104261baa478cf8703d910b632a822905260d5c199858311a244cc412842c91db3f3ca2586ea91d701c485448e98432087c17248e58c923da2470c5650abe300a46fd3bf09dd0b4e16981cc91bb0b8415681ec829b03bc90140af85260a24593400b8b4a1ae4353400583f6002c3ab80af000a001c0a648db82ae13943ff443191ae1fac7e583d30861235e2af885911ae1c5a46cc6b90dd5235e2af885928421b3c50148d58bf23d9a469c691061d2346114865505264e5c97648cb86a6232a467c22b066a1964146863921721ee442593d1119b1a1ca1c48cb866a3e82464c35b0729231e37a93e8918b029c054801d21bd230e015802f0526090a460c21706111e2e2c1878b048920f641e8f7d1ef122fe7838a9485e30bc428247d985de442232ec6d107a619742b7841f097e1f64231400f801e3f5a45ec00f241122ee0078fd89173003c7ba480f801e203a45ac00f274d0ee600783b89167003c95d48b1801e4a12457c00f251505be007816e915b003c67548ab801e3c0a454c00f2129229e00790928c03003c30048a5801e4412451c00f2191227e00790309137003c8194897801e40d2448c00f205d0ea600783a8911f003c7c4488b801e3e42443c00f1f0522160078f949107003c7bd4881801e3c8a43ec00f1e2d00a6007802880eb003c03a45c990fa10e42e4487d99e610cc678487993820a244d3487399fa08f472f486f8d424eec03648338b421acc152883290d71a8434e869722e121a600784131f91218e37a90848b87055c2e1485d85562cba321c6a51e7d042e321810a8537161c14d48518dfa426a087c415021d129638884a4907310848f3482f82ce4dfa23ec67108f90046008920e904703c49014033885200ca408c4c7275d1ff6263943e8fdf034c9fb47ed8d7a429a3f3c6bd21310b8635e82e085c71af417147d5a51a21423e1c62727651eee35e92cc8f6749c46ef47938d7a456a3c7c6f52679091631e82448eeb0d6480940918c5602423afc03124691d6619991b880231a5c8bd4001886a000c3a580990002002400840b1830a050c07784fd016247ba3a8ca93066a0cfc54647158c9e3ca222cc4591111199635b870e88b3223422c854510fd17c626085f088b311642108045009618fc2268059002e028a322c4c10a621fc231fc6190c3e1232306c1831b1917c602580470a621472254cff50dc2413222cc593114212a4441804b008a38dc69084591c6117b62cd8e36838306b40e04487890e11fc31945db86960d3418e82e58d7a0b922e6c50f216514fe36c9140899f05449ea44b19f9620ba232c44f089a103407184b4886319842b484bf083e13fc2cd8462885f114c25285770aba2aca1fcc53d086e28921fac15707ea170a1eac33d067e2682058c7590faa02c400483d4868300ac06d874285eb13047f742e79022118a161c00f1da23c0a160c0c50ce20dd4834429b801e19c41f185e527b24f6c0f58f91206204d429042978db2454a128c41318c908ce016802b198507be32b880b0fb6126c83e410d81122102061c4c502d5019e35d8ecc80cb003c34f8f891f59018e114833326e10186010802502e10156711838b1c0d00e61fd83b0806f02240b840358d7a0abc17340338466030c0494015893e126c5cc4013801e01d40b7821d0dd50046018843507f241aa007c2c310d2003c008835303de0cd411580150d7a18fc01b90110e021a1c35693d10f723be440587bf07220bec3dd8953129e19643a8400f8026003c45e4013801e004c1a983591209004e01982c303de17b4007801300ca00d449486ab03da24b432c91930bce359412840358066089414481ef067e00d401b901112e500de00a8843109a3be43e2830d07220a8c17d942e806b08940f7833f0c8e005401a8f9d0e020bec421942f1df20a8c1864035806607bc19f80150d0e1ab43559001129e0bec3dd4033806a0d4c0194035806e00e400a86bd0b96179c2e68225051207bc19f8647001e1bc4496891f0cb21d448c988270d061e342188f5e806707bc19f8033006a4cfc48c4035806e00e400a86bd0b96179c34393d10f7217e44098919109e25e2019c0370072005435e85cb0bce0a240f7833f0cb21d448c988270d0e4f4a007c10d001e227a008c2c328821e4c466400f801e0b0c008944111690046007828d05122332007c06300220a6c09b8061006a003c16180c7052e07bc019806500ce21cc42e888b199e350c68a8d8100f2034c43583591bd2154478880ad00a90a6e0308067232e0de425a806505860a5c031886b10e62204445889704b70d649b142599a2a096c6ed41ef85ea226a00ac2f50586004c032842f03de0a6c2f3801512fa24ec26789750bd21d7c4bd401583de0b0412c893112720b0c46a8639002a11a4425880b26b6127449a42c18536179c1618259002a133c2ed82c1119a))) (q (q (ReplayFast.packedGroup 6 0x3a147508e7f1d32358467b8dc11046036c21a87610e9a494a3ecc7d91ab900060a28000927b011449e4a99809201d2548ca9115722a7c55a93991531301e35593e691bf13cc46f928f00e930169b5872e98070bbc18147d99cf236743ec8e6a97c7100410587e497bb085410d82de97ab333c06d8dee979f222c77d4bb79a2a034c6674b9b976e2e6a306c60d1a392ede06d80d7197d2e6e66d80d31a392e666dc8d2502ee36525c9cdef1bea360420087e48ecf00f40168cc91b26360c93381490ecd18363068e1a971b499c200803f028a082c5f14b7da43a203c99284b4969313f490d4b41808a037c03a4b2f9a7e3574686807d1abd2cb6890911f1a5d19fe10a821b05c9061668a8d81030a37ca309cd5f198a34343098d5a8cfb4f8455f858e8c0b19fc302867c95870a4c1468ac2964f19549e2893f28311046208839f080a17e41f347498e9212da592c61d0c5e113255fc66d280e438a057c0af051a2afa58dc0bd01d52c2e70a838d1c0d24c6591893116492bfe06a8d1c89eb1bec8a14007800e13d2576c0dd1c71027e11e809e8263338406c813095d7035406c8cbe812f025c92741319bae364c6708201047a04c43f24add84ae16e2560c3f70fc90e9e83d83e5074e13ca065d35301952aee14989b2916f0a4c14688b6956716ac30d86a3218e0b92558c6fb24b604ea557cdfd1b060ff43f241c78bde071a556c86f0e5e1bbc29c86450df6493209cd25b02712aae07384b682f7054c09d41638dde14e4298813a81e703cc0bd8162954b353c3f28d929497221c30045c58d72171241bc5650ab629b23b3ca4b0e951cee01f802d0fca1cec26687670a7613dc41b45bd8b7a1d5a549c6fb0df21cba546c2cf07e9126606d873b0e7e3f843a5924f093202620fdca8d152608240fd8e7095272a3473381ff1cf92a360fe820b040e39b2525c20b268d14660c88518938b42ec0144981934e282439c89f292ff261c68c8daf02ee3612230d11113b20ccc4d042558ef205f40bc8d0e800b095400240b188c202c2495c993013626623f0c3431e3d1f5e49587e10fad24ae6888d77030a36d2494c1431a8521ce26d84391441116e22d84370866340a22dcec50872341a22bcd3908b6115c69a45b5a50e05d44d685b5136a268c4d287ab133d1cc60dd889e84bb25cc12e89748a5f14bc398887284bb24b4490892f045628b4515828d04b91e2e55b853a8d3f19b42c294248b6729cc2d991d92352174e516854514d116d64c19407135116ce1e483670e5a280c4db8a73150e3ffc773897e824f0f241b38929024e280c4db8fff1f8e216c4bf8a72824f24a40de83c90f16260442c873510aa1fa43d388571016204c7f689290caa1a7c35186a505b206f41e48367055a0a8c34c86cf277a2714a1b8f35039e1bbc039806f03ee148c39c8861136626c431b85b3135248c409389b48b6715a424e859c824f17a42e993c522ca16cc2da892b2436128c250868500ae15940938500938b0b348dd4981925206f41e4919d0f1719544d1822906661e2a4bfc8990d9e3f3486c91811f1a15942b4899913a229fc52e829b147d25be2af8a54925324a450181bd07920d9c15189a304520ccc9a849298d3e1a8c35282d9059a06f41e4896f0e5a3c14494496f950e26ec39cc22906663ffc39c824487930aac50983c9141a150c50843c992fe0aac509896f14361cb450e8a1914220aac1b389f10792216c3e2896f1436151450492b5065e4c844d2497f8556284450982ab12de286c2a18a0d235225f62a28a0892f3285c32e8a0e92ef0edc01443c98d9e460440290d9138215944c583c9141d25be1558a1305560a0a1b3c2ab06ce27c49a682ab06ce27c44b7835d143a4a1c5088a130a8e1cb450d43c9a6ba0f2450e436786ce25e41a889fd0a8e27ea1b3c96f06ce25dc4bdc72d250d25e61a88a0492ef0d441a989be92eb27d44fe8a0313f227ec500849d0cb925ce4e58971939a15144e1436786a20d5c503436586ca0dac1b389be86cb26141b2898892df25bc1aa8351131125be155898b06b627c219cc87b067222724b6c15f0fe63be48578edc92d70a4c56048338abe508c367883310a525a645d885092cf42247e7819706f90196351806492cb153451449638d7a4e4a4afc229067246324aec0f72205003e022800e92b7103c0ac944500ee14ea0dcc1b90d4d10362068c6492b31a6435284ea8b7b082c01681490b79255e315862309191bc6044808f050112be20684ae89f713ec0778764866f1bc419b49558d7a427a4a9c66b2605253e7e98392929b19c482449378ce224da4a5c6b70bf2183c2f185c50cd241ea0f8c1b703e125264f98a3106d228224a3ce270872336a48dd03712360fa24a2c1491a75250e038811911bd250652b857114c524fe36786cb0d9a2df249ec0e100e924ee4c987e39426057c53142b5923e1f8c55d8c0b0ae6306211cc1b90472007415a49398092084c03a4937818a416a49ac1b303a524ce30f8619008a012c24947e38fc64e1455847e38af22ab211dccfb0fc608ec1208cf48fc71f8c67449319682126c596492f893e126451f492d94e6289c24d8a3892571ac42d94929855a50dc7ed4927848224962d789b2924712744ee4921802a2e6c5d84015802a2e4c24e8b8c923f247c2b685670ac2301248fc91f1566) (ReplayFast.packedGroup 6 0xb7c491914305be4dbc9bd8ca3959625d2650c6e1092a327482185390dca1aec26686fb01ba07e416f890715623cd40fb809e83f31d8423081f91247248c4f24907920e0b7a64fc319069532763968b5d945e2d745314c99958617245124bd386962f4c316934e97a70d2c1a682ab046a4d3c3f3807717a61884454904f28e530e637d915318724da2083c6a30d42041a64bc02d07361d2c01f88e2992b055c3b8429587360a5426d8e2b1bd619cc7134c93881e0e8c93141eda0f207b49b04c91931e264c2a8899a97c709a41378d65155d2ad655a84488387070c5f18e47040a39f23c2c72d178914ae3eb87850a5531de63b89849917322c1fa474d8b5218ac3a64c8b859e2e9a63cc21d12791e163c2898a87d316a42d3862b07d231e2644ce0d0b2e38424e1c9c3093e27324dec9d713ce26f44ec92bf13d914ae6a38d851bf214ac6ee4c798cda31e2643c99b130e4ab44c44c79a292504a63bc99b132e261c4ca85e9057d319e4c689910a8a264a4abd1e312ad317e4c6849f1325060e14681828cbb26444c985471335094e12982571a250cf63c2865d067a2762627ca1f076931366ff8e1b070e38322f7c4cd139e0a342f74c4b943e463a5e9c2e517a52f9610781f0977748ac5dd889097a7511c1a44a8d951a3d021f2d15306324e820f6cd6507ca009c0f64bbd977a2f945de849b17a50b460ab80f905a20fd261cc37902d5309e04180f702e1029693780a49837379c3398e0c98170de40d44c038df64da250fc92d125e127450f440988120faa5f4c07708912f560a984f4974f055c8294965a8ce5184613896518352e76041922e96cf37cc1c58e1e96c308749724b2f8caa2fa20fcc1f9057b392473a82bd1ab12af6149828d15792b6e92e8d9a95970bf49608b2f15960cec56d4b2f9b423a941798e6e87631bec48d83b1264a487215dcac51586151c5a3407d965e2e7403e8acb05762d8424e8b6680fb3a0c6de807d1a5924c6146893083f319cc0fc4b9d9cf636ec03e8d2a8f8f00a444283aa85731f1c6a08d450572351a5cdc15324912d5e1af8de8829305248ff41f983f239725a4c6af2871197650b8ba7173a19745d64b2da25a085483f86a696470854973829895ff192c971492781ba027a411ce091ba233544938e16800738ac6708d931c0a38940a2800285db208c69d81451a89060e6f28de91b0234546a182ed0306441a560cb59093a2d5a3b3c76f25e11d361f4941284071d343b341c397c6080a06ecbd501ba036466d41318ef604c433981c31bfd24765cd8ac10e9a38e46ff820b12392b063b38d4a8263375c7028df51a9e0af409841c79bd237cc0c38d80800313347958ac1000219cc7138cdb1b1a03640e34aed851a2c8a000cf3b17aa00046f24ac19e5637d47158ce11b262bb40e34ab588261d22557c48b08120ec2552d461192226ca545c06d185a324c64e892718f12516044848e926b38843398e1a8ef73cec1cd8def0ef6333a423c50d0bc91f2e34a886e8f7b47f42c591f08eff1a643bf47798c4250aa083c1071105032e06f8081019644da3a5cd810ce6364a2f7cde51b02376c2958d42852b0a541cd447b851a2a2a14acf2b1e760a5448e43b59bde37fc1c68e0c876319b4247848b084e0fa2020c03f008109563bc82551a22060c6bb439b88f6352a174d20d053103ce04f805380a62cb204fcab5013302647178d8d1a962b0471c40998ce61ef2029c0dd15fd0026821842b099a2d2437d80091bfa31746688e05155e351426f86a700a624d46e6405387fa16bc605809e8013410c21584cd16921bec2f7800907fa364c670829307164cac02983471e2a0c640798db6801313340048c491992000c4a284df0d4e02643e5874b013e24d46be40999b260ed41d885af07360e746be8d8b05d249a2001c003154a2e4a004c031007e05143af906b00061cf41cd80090e961f2404c83b519c233642d7926905d2332a2f7c42b1b1238ac42385ef1575211e0a2803f19ae0a4c4234be38412080410385dd1cb1071e79d8be3028a071c6ff921d095a038c2298d1724fe4c5c0c1871f1bf52f8e266803f172700c439f874b087248ec004906a9693034406e80d501b232fc66b8cc919b6487425a842b08a611dc2398cdf16923362000cccf1bd6360479580011bdd2a963a58e18952f2a5c74b83f11d392a5e1fe83f71d25080e2ee82028f7b2a941f98e328ef7125406d8b928ec324d40e985ab0d4d17760fb91ab03f5080e101820b1ca511ee6a186731a9d0a5624a8aa50ce62e4a0e3cde50ce638120e1cdef1e7636346a58e391ba60af49498761052a0a4c3bd81c70385098e37d82990ca209a413185dd08f62ca2017c02f0b5e0ff43de473b87ee1cea48ecf2b0fca3632206c0e90df6103425a843b1239010602180411b311d8e024820f00e90446411802d02221d8c3ae87b117c6036c54b4be3999233446018ccc971b1254795840107e648cc71947c78f8e0aec15e8dce952f1f945528a971afd1d9e3b382331a1634ec6618d45171a353a3b3c0d71a151d3624a8b9b0ece43dc3b0874d18722f8c66892671a2d30e6691926719c11d9e24a8b9b0ece343a605cc0b0e95146628c851c981b0544033813a98171f2c1da4ab9805a47d255acd431bb637d40ff8b92953f02240c98172904705240a18d82886b)) (q (ReplayFast.packedGroup 6 0x14e429b80030b1619b437d823911b6137c92281a3008a11cc23680c122920eac03e83f5115e3d0211cc76b0006162ca04866d053a0d2c9a982990dca14e429b86bb0dc21bec43784f5034611cc236800f018245240fb823900131dfc79984610012379a11cc045076e01dc21f88af0472487a3b5c0030cda162c14e9353281214e429b86bb0dc21bec3b588db248a03cc22481a307d2194402280c107ea3d0445882ad27151dae001858b26a60a6437285390a6e1aec37084cd10de13d40d18045017601d43b58d65041b0834098476b8006162c3368a910ed61122548c0030b1619b435d853910de13d40d1804528120a749a982990dca1b8437d800106960a645ef8077091222c423081f482f740ac051801d02f526f61a6834b05560ddc5a282e492471124a29840f22a610940b848dda8a60102411c05305290e6e64b839a884b1124010842521411c7621280928007000c3a943eb85564fc20bdc17b03450ed649c827701d50b46a2782d081e713942d282d1254500de1a68fa5139e0a342958de680071bec35d86e10a6e14e43968c9d208600dc2728003166e44ec0208a8d07ea2e9c07c82ad05562ac41f583b500d640ac9b780f2876b0aac89d8ca9101202840b8936f07690fae29b8b370ef244ec29c86e10e3e1c741f5806b20564dbca0743eba27632a4404805901420a0444387c703da0faa020c61b0c56111a001c03709ca1b8464e90430e5a14e437286bb0df6148c224876728921dbc007805900fa2a341fa8ba701f20a8c1568887089e186402082ab1562056c001872b02da0d3c1bd921703da25d41e4931d061e3b4c7e38b4728762aea001cc9d006e1394224876f0a72003ca24805900fa1bec35d8ba7156203e41fa82ad110e113c54682d101a21d9c370904308561b9438f91b711ba07b420484cd03f60d9c411800287170e2c6f3404189ca1aec37d807d174e14e454684df0e5a010492285efa21a07560d187d70ea236bc70892431a3101f630d862b089d010638f858f034203d45dd8ab0806f01040ea9295010644ec29b8b370dca1cb464e803700fa1b8435d86fb0bde248c0b891f922a5248e5cd8c0a8bdf05ac903915283e7241c79941d58d761b84372872d193a410c01b804100fa07540f9876f02da4d4c14c86fb10de454c0b8801f039e07e616f846105be0ae455e8de683e700dc64e804103aa1b84372872d00fa05b49a9829900c2492c82185390d76133437d8cbd03f2492448382df03ee3cd449341d5993a00dc02086e50e5a1b8403e8fa505322e6c3f685370d76148c1d39361139e25d40ea876f03e60a34769852b87aa11164dc833b13d9075635d86fb0b7632f4191872a82c716ec395407d8a6e1bec1a58c9f063a1cac30c86270c4601dc2278b37088d010601b86e10e5a1b9429b804103aa2cdc89d807d0fda0b7c0b192a103460ed63eb82bd8ea207d660d8e1280fb075489d8537166e010401b86e1193a410c3968cb1034601f414c8fa501e71f5c3a88c89152101f601b81d5227632c429b8b37008203cc39686e50e22068c3eb83b5120a01f2079c6e10d7614dc1d3936110de075489d8b37008200dc37284cd1f4a3cbc0fa8bd501e507560208c9d0dc2410c37284cd03aa0b7c79981631e6a241c6b281f717ba1dbc204892683ab1b84372872d193a00dc02084450bde14e435d84cd0df621bc5ea81d5053209a4137837b0a550756230904303f21dbc00781d5034625fc3eb82bd120b0a4c4c141f9a08611240fc83b48bdf410c39585ef1e66241c309c06b0f8517be395866f1652410c31386190a461f0c232806b034e26f44ba90b303e62b2a222c041006e1cb437285370dc213347d287ed1e5e0a64222834f06f242cc4e78c870bde0fac6b289050fad17be9b081f503f6249c81f87d6888b41843954041806e1b8464e90430e5a1b9429b86bb099a1bec1a5834d17a63e9418a837905320b948598f3505da35940fd84090082111459b913b01e70a640fd80f2888b102414c82b70856133465e9449207e0164068889709ba273c1468a970fae2ae430940378dc2327439686e50a6e1aec37d871f0e3a32942f78037205601644918b9d10de13cc2228c029247020c8d3886f074e454c4bb40378dc21b943968c9d0e3e1c7465285ef208600dc79989070ede31343708c9d20861b94396871f0e3a32942f780371e66241c5ee87ed0d4a328201bc5ef0d76248c65c86bb0a6e17bc491922b0df6148c65f86fb0d76410c43783a722a6300c9b08037236e31343b789bd03e6328a65fd1a710de0e9c8a98c4d289201644bb81670b1d25de44389770f8d248e8218cbf1fca0ae44914cbf892a410c37d8cbf089207e626e81f8997f48ac82191a703a6125426681308bdf410c1a585db063e3cd497e8b230bdd027e0fd809e8bdf410c2ed8f35069648ac2c781750bdd32f64378be882c71aec79982af02c532e63b38c4c994b1b8435d886f0df61b94396871f17a6329429c871f0b1e1bec626944901c6450c9b749c5a34e23dc4e24ca58b1e329489d8cb126dd021604293f2996314e435d86fb10de450a650c6e1193a410c37285370d761bec0fc82df1e663cd43518ca11aca0faa652c6fb0dc21b94396871f17a6125464e858f0e3a410c29c85370d76148c437844916e60e9c26e8077269e4d84650829925fa) (ReplayFast.packedGroup 6 0x163a0c1cbdb11d2180a098c0012739022e00094070a7214dc35d832f011604343738939026206741bc8721068a0adc00092870a460e9c2f2825d250e0a64256817512e61f6414585b482f70a6404c413180021aec39286190c521c1c079408b800201ac045819f0e4a3f3c31481310f023fd407941318d761c9430c81310e0e0d2a098c7250c524d3c87d901c811701ac0009407095a4a1c29b86fb021a515404583790e420a641a580eb014e008400f922d2496485c3258450811714e435d86fb011504360009407250e0a64256809881e74d3c1a540999c8a37da047c6232285022e8a181a0810b1aec37586fb0e4a06843119141181900263e58be880070b3483f40018ea6023c0048157000619b427284e709be0004209872d010a03dc790816d02d60aac3f380831e1e186c03e810d0e92319438f80b5139e19741af8c62810b1bec004800109ce055c39684130006023c26f84e5259e19b4042872b01160264255809f221a03cc221913b2122028c794884081e7045425586fb09ca2ad403e893307ea0df4156803312ee11cc0ea409f82323d0400e80a300f9026696786fb096e0fa407185ef1e81022e209866d0df60d2c6458fa50c562d541f4807d23fa124a042c72d0e3e11dc04c40018012000400184df09ce055c047866d01ee3c840b69019257a3e040b582ab1116022478794110919000600484e50006021454884490dc2023c26f84e7259e19b437d85370dca1cac04f83e9174e0aac1be8be30001021637d800902ae1b84273871f011e137c27292cf000619b429b872d011603cc224913b0262021414c413184aa1d441a581f481e71cb437d800909ce1c7c372853702ae1b840798003011e13949678651026211fc241936102f6060c168876312ca0ba20c1c08f00121c7c370872d026244ec37284e5259e00020bdd13b01c20002098d2cf0133095432e408ba69e18b43f38ba68013023c004816d0116104c047800921d20264001866d02f61cb477e853b0dca3b443958fa5069e0c6483387ed026105ee396808f00061f2c3368099001243a437d86e50d761cac7d29153069e0c6414c816b0fda0224098c9cf190e0aec0c2408b81163bf4001808f0132002433686e10dae1cac0988aa102f6488413b8d6528220244244417b8122123a098c66d1f4a419c247861f0c5610a461c408b811e002404c80030d76022a04fc6fb0d4e3c3c3a6408b8cda1bec3e59153257a40640b5888b128900263a9872d0132000c336800905323e941a5808b08264bc407486e1041e2f746b286bb0e5609bc1d8408b85324864134826f155e1b846b24009800619b404c872b0a7214dc35d86e50dc2023c26686fb0f962ab40bd913b01160d2c04f800f01c607dc25b837d121e10fc004409fa27619b439580dd06fa09dc0fd892724660a52045c17b011e000c3e5866d01321cac1a785370df63e9404f849501c612dc063808d011618d421f877f06560cbc7e289ce813f0264001866d0e5605ec89d86bb0dc21b940478aad0a6e133437d809f08423ea42248cbd09ba0aac3b08130813f3e944e7834f013e1fb46439319145e2b0a04fc0dd1f4a26f40c1809e83f342445954183869a0c5427a417b8d761b84372808f155a02643eb865c81331d4c047809921d2000c0bd84770e3e1b9435d866d0df61f2c8a9914f03060a649f992f0830713340b6866d1ec20c2c0c189c082f71cb437d800301321aec0fc817b0cda1c7c047895722a6453c14c82851f024af480c888b253650440b5928d252a14dc37286e102da13348748203041a098c62685db0b822472106ccbd063a3132101c6fb01321aec0fc817b011e43a437286e1099a4a5410141f9a20221bc8a9417b800614e429b86bb0132023c87486e50dc2406495e8f81099a19b437d895722a605ac4458083091a03ac407820d24d105e60bd8e1b1b1a05e46d9417b8e9604e4339893502f236da09ccde902f236aa04cc7530f960264209800308ee11bc047871f0df61b8429c86e50e5a04e45e9936104aa05ec63292f120862f744ca89871306201c4cb417b84aa05ea088c4211f51026637d871f0dca1cb43708bd30006023c0fc93130a7214dc35d866d155a026404284cd0cba095449e92fb04d607dc5ee8c4d08c20ae45c681111a8d021689d903b010a32aa04cc72d0dc21aec3728003011e2ab437d871f17a607e498985390a6e2f4c26682bd04aa0114241913b017a01d40fb80dd013107e637d871f0dca1cb43708bd30d762ab40fc8299099a0954241913b01ba3cec04cc0990ef507e614c817b930626244cd833f05262b6a047c75302f6056c001858b0cda1bec11c8495082607e40ab84df01ee3c84a04872b26a60a741a7819302e2007c00b8841011e2294064863505460f248b683130f723f1c405884d26b61ad48c389d283f31cb400187cb0472104c336858b02f61bec60286e10dca327c0c9837906f61aec8a9829902e221046b28b4503f108e60bd80030472108454b4239800605ec396858b047214dc1f44a978b1619b424781930e5508e62c5866d0df6301435d819306f2454c247861f274105ee11c80030b1644ec54880e702f52a4689d866d091e242c21480a68ed717a44da44f58df60b949ef9036847308e43a9439f88922dcc210840f0f660e7c24443ab8842193c22642398ed6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446210929a8117132c00540138116004c00080a19fee4a22047c6950d461a8444b40138116004c2c784210cda000437d808f014211bc23b84ab022231d429b81f88223139429c85370d762ad403e86210c9a3d0427a80f907ea1c7437582ad0f8e24e402e945c8143139429c85370d76108433686fb089201043bc811122763d0427a80f907ea123437582ad00963c6c21a84f304fe0282047c08f0116004c2c78001067a11bc23b82bf2166120c25584210cda46a437d832103e60abc15682ab157e00cc4bb886710be0ce40bb43218a7214dc35d84510e3a0c84375830500ea2e6442f4321927223a419085e51e5a18ca15fc0130116163c19e847708de0afc0474321a39e041a15fc539095600048d490b3069a120c15f86e720ba0c24821936100ba085c19087fb08c205dc2978982864346a435d834d0df619f463b9299114e0c8444b4483895619b437d84430f9611ee91680a2857f000435d86eb0bce46a41a682bf0ff617ba15fd0b3000246a437d867d057e4a64190832b08a31884316807715690c86159832108a21c740ea88b712ed10d603585fd0906028a050c87d0c0602841ef88b2857f261c4cd82bf13090cf623d85390a6e1aec04580130b1e108433680012276123402584f308f644ec000808b2352004c21a847b21660cf43fd8b990ea2385219ec013216600043de8b99067911ee21a85390a6e1aec047808b0026163c210866d00021bec00486a5216611ec88683c9157e16d4143826f173226243ac89828b6b2c6c2da87398dce02622dac6eb05be086467c8fdd00e911ee29c800108f61b9c82e809888f7004c35d808f011642cc21a85390a6e0d3c2c7800123521bac23d8c790bb511ee210866d091a11ec18587fb13822e64643447b8dd63c6c37d8abf1236254c8bf874a88a31fec14c4435811e022c0098001235207cc1a686fb0012000485984350dce4adc04c44358df6002429c85370d7646a437582e511d24a845a0834b17321fec19ec47b1bed07ce18a834a811f004c0984085a6121c9201ac619278d004e00085370d76162c04591a90df600d425a80850026139426f8041011e1a9a009c085006a000494385390a6e1aec2c5808b00260de40f993110dce14dc25a853900020cf416f8f330432241c03a8ca9078222dc21a433d800217ba0f9c4b50dd6244c04c401380024eb487c801300ea07cc373821905be17ba0f9c4b5013107b62da846123050216000808b23521f643928629235203ca01ac5390d761bec01a9455228600d4042800101162104943858b03420de414c94550d7600048d486fb03da0fd4047cba7011e38520f6c6e700d600040f681f30142016400084090f023bac2f78f33039211420f6c6e700d6000429180eb092a07b40f9d04103e617ba0f6d1a91c2a0cf4799808fa63a0f2201ac5390d76000437d808f0df6022c00086bb0dd607b40428841250e162c14c803488a30abc4bb41ed8a72139427a804101ce01f201ac06b00024a1c0d081ed08121aec80e83790dd6016429c87391e1600d47dc89770142114239cc06b00024a1c0f681bd0e72039c04c473983420de4000852301d625d424a85b50e7228444bc8a0a810b14e435d800101161bec042945522860004045884123521f640d0408590820212047c19d011e1c92420c06b0a72003c0cf80df102b16ec3924085a35202143ecc379069500167508e731d6a369c69b80d5028a00120bbcd311b4a05dc6e3477b81ca3d4c02e8012881749e45e2408b8116000493c840b17891d861378eda8e9b1a8c43782e102311d2e2308d6b12fd17be2308e148bb72c2c6fb45c1895a313a23fc47f001513d67a082cb07e913ce072801289070084a08447fa5460b2410b907e88a314bc2da440b8002022c1f4c6bb0e162d721dac4e719150ec667b8d090ce6341a189c3131ac10e9e23f8814862735d43398d72823b055c1e183cb2116009400582cf02390b4635e82d50dd5022e04580010df6055c54682bd8c3609de7ab8b5c84c704345cc913719c635444398e2c821b26444c785491319022e04589151dfa0a84045810d1dfa487400082bd273a24545e286b71fea42cc77680a904c608e212ec29304b9098e0548ff5243a19b4168848304c609dca2e809884c741949dc826285a32e6462f42bd821a163a15dc6a70dd60b1c80e42399a96336c4398e26821b022c0009287122a3bf414f808b1dfa0004a0384ad250e04345e28ff522fa02a411c8ac515da38ea11cc4ad0b9232645108543144d07566d58d1502ee3602057cac515861514057408b8a7214dc35d80010472011404580bd81c2004a045c00118ea075411c84770116156435d913b008a00049ce85390a6e0aec3fd80bd04ee0d1403a83050dd608647038db91bb2378c78981c11aa10aee15d834b20ca0d1215dc6fb062a01dc89d830b04c737dc22d88788473022c00081d5273a14dc1318c6526160a6411c87fb04d200cc13286bb0e0e3fd431f804b080a13cc3bf8885037606f422d898084c700040ea86bb16ba19b43838ff50c42098c13f8f3505764a9431f840b01310aee6ec825c84c700040458b5d273a41941a289cf04ba0a2c6fb425d935e26c42a289a684730a64106c7fb0695080e6c68d1d02ee36ca0c1c34d06961b1c3f382ab0b4e060a0fac0eb076a220437541d58116) (ReplayFast.packedGroup 6 0x4040bd92cf208e422420480c9208e138c39180770c461c9c37d84e509ce137c01a86a7237a02143eb843503a20c8c00a8e3a82f700dc009800102f60404967908908120bbc1a481ec85df1c8c37d86230196139c29b80f9166e02148818b9883db00dc0ab80010a76105c04c417b806e004c00087230c461bec2e1801300021c8c01b84e5006a12b404c86e7002600043918623006e055c37d8a8d0b810406009800112c200dc0008013235a1c9c1bc81010196309c0d14101802600043918037235a055c080817b03da1df401a41ed895a04020bdc1a30ede003a080c01300021c8c30c8f570e4e0de4311803702ae1bec2dd8099082e1b9c36d853b09be1a9c2e082cf068d00de0bd803702a6000400986fb1dca1c8c09d8623004a040407f914100161aec9838349261105ee01b81530002004c37d8723027618643118f572282056635d8bc4810b04c404d8aa6806f004c00087230c463b9401b80cb010a1bec0ac8083067a1aec97a4159973224aa098c4571d9634e2042c00100261da401b8ee523e2068c39186230c321c9c1bc86fb1eae4a2404186bb26510016177800480ef1d848228eda806f00dc0ac801300021c8c03b8ee5010a1ffc19840858026000477284ad000200dc3738013208e05ea01bc00100263b9403b80850e4600dc35e82df0dd6422420b82190c0616fc198904705321702045c9630746022a042c0850002004c8238ee50e4601dc3938623006e1af45ea8efd019a1f8464f8b990641021600080130e4e00dc04283790d860d2a067c6391ee650e201bc00100263b9401b808500ee1c8c198840f208e1e2a045d3070b02236201bc013000200dc9f08037002600040459047211207b201bc0850026022c47f8036811700040098ee50e4601dc042833102621c9c7729047068a1bec18a8379019e008400e808b260d0cc631386190692112a098c00100261c8c03b86190e4e04c47ab87f50fae0cc21e3caeb176d02c605883f71bd90d2677e94488663068c64841318df6054c09d8025020203fc09843218026068c000892a816337cc6f68d151a8602c46c040c9922a3bf414f40919ff6445203bc00100263b943919089010a1bec35d807706620aac06486130d4a46a429b86230c4e18a430c9047089e16ec19083c1081a02441e343318002004c7728723010a184c29c83090002004c35d80850e463b9484486eb0643189c30c844f07d21f0a064c6fb0026000439186bb010a01dc772908901920b1c16686eb1dd61e043e140c98026000439386fb0e46021403b831523520d2203bc62300ee00d200ac01515820cc470a408580260004190872280270004009808502ae03dc06484330ee204643be84df010614dc21b8b37280e05aa21bc04126121f9c392819716c910ce064808502ae10cc46d853b08261122219c6fb0002004c04280c909ca139c26f807d006a1a9c392832323c10ce64d985e9161d07463f3816c8193004c96e80850026055c064877082e710dc2198cd681931bec0008013010a0ce40b9865103a21c8407b80c90b4e1f5219ccf5724f2186c21a40c9810a004c0e880c902e614dc30182190e421b9c27380f702ae1bec32883390e9a1f5219cc013193e07420b9c01303a2065c04284df0df605cc00542ef9b4e39cc1778eb483a3000419c40c98a6e021426f84e709ca004c0ab80010df61bac78e847f08a2118416584f5196a032481b81d118ca116c6418c8f17b107460e88a8a88c3021472d801288a30b5c8cd443582ae2a32205c40f080a48e424641f599c610dc71d417791ba4bd2098c00b260d0216009813125fe0212098c001010a04c477e94490cda501c90e801302da1c9418c817682630004009813103ea1fec0b641f58262004c0b68001053207d21f4c3c10f0104c609886e70d76021400980010b16065c256876f0e4a23b41e080348263000435d86eb00260214098816d0ff6518c0fac6c9139d07466418aba8263021400086bb0dd6518c29c801308261bec2c58197250e12b425a876f1f9e1c948d4904300b213a4311915302623ee40fa81d112ee059c1e3c52f136626944dc941f133d07d618e81f48263188c4ad803481231bac16c901c810b04c40488013010a1b6c37d8417078e14ec8df915322050f1e04286db00261bec3e591530122440c098c091002604c419ecefd205504c600980850122065c00092dd0e4a189c7e78fa90f0240aa048c3c700024e7404286db00261bec20b80910a7646fc8a9816d064643bc8a3409181220f1c00986fb026200240b9c32302d904c604883c7002600040b6831907d102461e38130810b021477e80912056004a042c013010a024404187cb0d761bec97a409181223bf448a800105420262048c001002602140b9939d0df6002435186a5012107d6163834682e705cc0fa8001081507d60b9800107d1024635d86fb22a61a9c191809082e70cf404290a50025024635d8539202e1c842c78a9f01222a840b9848d003e49a4a088f4503ea259a19ec131010b0cf40098197078e020c00080851dfa028a042c08501061c9431186290df61aec29c807722a61bac081817120563d0c0358308878f0cf40098001032e205219ec0010026065c19cc7250643186413b42bf8ce63b120fcc4490c9e3fd42268423078d07ce98e89a5067e286a0bbc8ff2511)) (q (ReplayFast.packedGroup 6 0x9f406280c10e5a011408387050df214cc370853504fe449418b8485062a037419084f484ff487c18b837e84fb018439681f987ce1b841d141a1829e16242c3819f00c21b5c022872f15261c142998c4b08ca112421288dd07423cf4457888f0689053e0028175006a4a240a781a3067a142c28881350e5a1be436b88910d4e0c54382837f0dc20cc41f380b3068a125415692eb143d053e9448705000a00d436b85590b12161c283850d0a661b840a78a1f095a06840d8c6f90b4a02cc00541a1879608e20a7c5590a66143c28685070df2053c46e8449089a3cf41d0831524c60b341a2414f8df2125425a8059011e225c059c3150df20d3c197834512c60f241bf85c700aa420400a8b2f0cf619d4149801280ab209c41287b51dae1a343498229137500d60d0850f034d0016002913b029e06c42668005031a00d40c9817500aa02ca0d8c005006a022402281f901764a2437c85330a6a3d5c35b8fdb00ea24e430d9153043206c40b841f9800a00d40c9806125120ec422485330a6a3d5c7ed86190c4202bc99a893904f9022e04582e50d4a44e445740058a6200d400285890e4618649bb8f57193d06c637e8167063e0c7445c8731228d001601a80050263161c94481059fb63fd47ab8ff70c32187c247849309220f8c3c04005806a06c40028191202a144423981750262120a075c42b178902be0578a1f1d41001601a84f303520c64002810301060d2c0b88105078500160d880eb09e614d42998c95006a05d415f8fdb1eae07e449c86190c42001413f89311bed0afe0d4831909ee0afa279c1b1006a141c1a3847382064a241e1c6f91fb63d5c30d9146868f03ac23042bf82ea0d1c15b82bf078613cc72143c39b3e145c6b042bf832e0afa0d8c0350197028425640358a6200d2030c0e3289100d601a8193032a01849b5872b0196186431384650f09018601a86d70e5e1b843828533031a064c0ca81b12276138c1cf8c9501ba063402280610a5e422c14a4061992a01841e1829483631be4044804501c6512425b92ff08e62ad429092711926227c0d8921e831f122c2ae9004806b00d40a7c531192900d6298814f0dae00d4549819709fa122c284855d0d4e040c0cb848b07ba063a2aec62b0c46123a0c7c1970dc2063c1cf83c3104513f627e92dd09fa00d40a7831900c2287c1e18238838717740e144fd806a053c549831911ba454c9988035029e2a4c18c8922829f00d45fa814f0b0e122a0a7c6d7006a14cc27e80fd0a16312c46e80512662053a27ec0350a6606a4625850711ba01440a7810315263cf20a7c425164a4ca201ac5310069014637e90ca806b053c18c80350b0e104c36b805100d613f4238855d0e5a327a2aec3190e5e1be438292ff0e9249c49b444fd882601ac25b93250ab9014601a86e10dae053c18c80510b0e13f42c0847124aa163c1bd80ae8b1f0c6439786f90e0a4da455983448b0300d42c3814f0632063c290869d0d4213242c0866d27b605c22c0c6d70e5e1c1418c93a306fd13f629a8413095610845be880f09f9053e02880350b0e104c97991f703522fd436b81330a161b8486e814f096e01ac2c0452f8dfa14ba2c0c93709d21032028c75300a11576209806b096e108427ecefb06fd014601a84fd0e5e1c1437c86d7031e0c642c3817500a211c462c936880a31b84229805089fb161c229841325e606a45fa86d70266142c37090dd029e2aac0ba84fc8a5f0c7445c86a689fb0f1c6a18d15199e37d46f28ded0b7a493a0a7c0fd0956108403a84931df6189431186a7063a3d9411082cd248100d620981750ede512459b84ad00d20344370814f2452143401a84f585da3cec6fa8d811a861cec6f640358dae065c28686e1006a137a279c4f3052613d42b4891689eb2c142a18af889e70a4c584891915f913a65628ac90abe2b0a01ac27b2102416c7a58f49006a009c931414f8dc21b5c944872d09c651240688069082605d40c7814f05da3cec1f38e311c82353439d8d90829f0c6403084ad2512193c37c814e89c710341f3c3e709c6290c2af8a3689c715742b48a6c87cf29dc51c857514c5053e1f3814f07ca19ac1bf44df851a461215fc0551bed02c676482bf1d3101466fa8d431b0203bc6f98ded016213f41e3805105ba0e746f5448d891a150c2a88b3e891b2cec2a58b42873f4c6c2dd861d073d120e0fa847e816739fc6b08e910166367a23fcd25228a338a230d2891fea3d5c327935f0152116c5108a270a86289222bc47528a6205c8659368886f150c4e344358fce0d2a219c8e11841103e31881bb11150ec67fa840f03f24d7a189c31310e60ec220bc6c5219910365b38e02881332dc64d867319750fde7b68f710ced0fa630c862104f90e8e7208df30ce638da0b9c173128d0b7e69082df19bd0cf602381a310bd0cc6338874f179e06dc13f43218616241414692df13810b7e16f80790fde1d5491d92671d850bbe1778a77106e2982177c941106e25ba16fc0d701a634120f6d2b521fd049e16f81271e65074602c921d08b105ee61d828b0025040647a92ab138503265d4854d1765021632a893f00ef455433d40158c6e18f44d940138ed626ca000c00100263b9400a403781c6419a00ac0370002004c37d90470e46188c0bd80150b86055c27385370ef500560008013006e) (ReplayFast.packedGroup 6 0x23c847878108c1023e00280551eae00d4007850d0c7e1be462886b71e7a484c22c85310762187c40880b705660ac40478028816f001490984590a620d14457808f816e118201ac055001e024c0478f570c321c8c01a408f80aa3d5c30c86b7001e14c41d88c510df2024c002850f0b263cf4392831502da098a02ac0930a622f1429886e1011e003c54986d7012614cc00280dd00aa02bc29a8511020a4f5202ac0050a62024c080872d0dc2023c007810d08b21c1454986d70a0e143c0c1831900a2015422a4183830605e418b9207090d060e44b831504a90406080834a82f7122c0c7848f009622c2080c72d0a621b84047800f0dae024c299800501ba043408080af0a2205ec082c62b0c461222080c00502da143c002838102f102c62528576815f040414a408f8a621b84049800f000a2f14396808e8127003c2248b73164a16ec2988533012610841cf931b0f661a7c283864f0e5e060a049c081001e00147fb872d0dc2023e2c983e70745003e2989289001e001429885330df23fd46288ff71eae3f6c35b935f155612dc25686190c3e18843c0881100b2038c08283e30bca3cf404781b7062a0a04479408f868a05b404988ae80ab0d8c631400f801e4bfc02a86230a6214cc0078b37155610f4002913b015e124c288808e815f14c4002850f011f40a405040558a66003c5558443166e039c02a872f0df619b423d405580aa003c89d80b080ab14cc0078b371556110c07383ff08f611d436b800507fe44ec057400f801e023c0028081068605b2007c6d70a6214cc007861b0d361a8c350945300fa1d24256805901c601542878896801f023c2988533001e12dc07192890163001436b853106861cb40bd80b0801f14c494480050dae14d429886e10df21c141a1872d017205ec0579027001e113c08381cb1ecd05ee37c81638a6a4f5205cc5310a1e164c23b80b1870203ea047c0050a621b8429983ff011e02c425b84ad00d6016407190dd02da4af418c91f7039a1cbc7b380b90c4601b47b089cf02f630b44398c40817300140b6831923ee1cbc382831d257a14c436b91531e7a222c4288162816314c494485310172023c1ff80050dae1c1439680b1084205b4227831910a2115c0b1c1b1034102c638285310172023c36b86e10a66001425a876f00b205b495e805107520734649844e811f02041ff8531000a1c14047902700c2038c23c921d017202344288344811f1cb4382800507fe1b5c05881d1095a058c05780558c56188c02a808e82c712b41ff86d70a0e143c2358475112e023c0b140b18e5a1c141ff80050dae14c405c80b1033202ba0d8d18509be2d5a0d0c991132626742af840c833310841ff84751e7a058e319831b068904c61c180fb84aa0282058c593015f14d429880a127aa1f5a050c98f1322150c4c94005800a028416a853123b5028629880fb015e02c405090fe8163001407d80af026202c209acff70a92289a098c0e302c503ee3728004815f14c405780050dca1ce2058c6e50dce4a241d88ff7016103d62468b3116062cd2057c00525121b7c37386e508261be462887071fee186430f84b7095a01ac2c384930a120aea002c531000a4a22045c6191ead00d650f83e71d9d00160028035011614cc7fb8aab21fe02bc043ca1f1c7500d601a80818a624a2202ac511092500d6298872d011644ec0408005006a02bc0fc40358116020401a80f511ba231201ac08b00aa43fc02a8081011600142c486e10a1a141c2c385590e061c1401a80870152287c053806b0362007c9af81cf156602cc17240878a66143c283808b10461be476f83cb0d4e171c911907e80ab020404586e10e0a01542238087011643cc287882280ab022c89d80050102022c2c486e10a0e1be438188dd0d4e143c17685330a1a161c2ac8705065e00d4029834f062a030415b8963079202cc9318a9500aa0dfc0109081014601ac0f881fb01f612841cd40fb94ee26c4621855681830c541a2408181160b742098aab087a2cdc40885870e061c1437c800501f6011c2858511026a1cb406080350102077c01481b9243d030602381990182124c31186a681f7022c2098b370b0e001489d81a28177055c617408b8a6202ec0458bc48197314407a408b8df2022c0658c510b8503d637c85c28197032c04586e10df2481c2e140cb8116001405d921d095a01640718587034603d42888891188a139c64586250c5e124a060c31506624f0205dc531011602ec05c81572216046c07d8434804b1b5c0ab910b02360b6c012926300fa170c30e862f089d02ee29886f90b8602e6a29807c811714c404540af8b0e122c28881a28117022c09880bb01960304230408b815e2f140658533084a2c9446e8b73089202bc09880c1000a0114079834d033e066404540af8196030409883b10892118405c80ae82630304065834681630c4c05840cb8182032c09880bb02c7028490e414f86ce258c15782ad0b8e4bac9af8a1f1d7233fc4398d6c820f4c1c8d884c70a41040684592550a4103060d08005020e069409986e1026a142c0a78045065e1b5c0b180c5018202ec8fb8c0521ba220c37c87050d4e14cc7b2807504420b3492081b3139e0c6c445921f089a463c08088f509d20d846df83f919dd058e0308c4b02c6138a083d289029e06640d0800502ea))) (q (q (ReplayFast.packedGroup 6 0x27040e5c28d036f0a646fb41a991c206dc609417b8352072c0bd41d18b2a383a0e5d31d036106e6707859b1c1906de2ad84328367165471f41b18e5e38520d4c72f15b238520ccc335142500be036802f0ebe31fa0c7c9db0a8a278a0bdc283143505ce4978a2c82df15144d7416390aa1e7c42b8fed037e16dc9f782c4829f151c5e6410d80da0ff41f88cb2820f0114025848a81f70d8c70f40e18e5a1fea05ecb3317f24afc5bd40bb8e4a186438340b98a86154460f40b386f24dda002c00517f9024e0d483190345021e1a993d081030c1403a4055800629cc298800323b100162a38bee8007000c30d800501260154040872d27010156002800300aa14cc043930b053216942d38fb500da0eb4a27845501660404137946102e6318c1ae8b78816701b41d685a518d651845de4093800601545ae808780da0eb402040819da21cb482e944c80ab001420991bd00aa505400280e90826000c35091bd00aa16147a7816f00da0eb4a2786a30c3614c429a8749185e0b941a64055800a104c00180e9092a01b41d6944f0c4618b435185a50c36169c14384550caa3b44a318299002a1d8c33d85310e92209494a80bb207644ec76b82e5003a0a141a2834f11763db47c68fe70d9e40a454d40038a62000c04094150006001404086f90a6614d435b80870a0e143c2c38f3d00aa41d414c867101f6038405e8705074d021e04086b70a6a14cc00186f901720014043867101260114070826704d602f406292a90e0a4a0c0b184850a421a94264840e812719c40c7848b02f6123c1f18be5068a0c5423e408785320012001c53101021be404980b9000a14cc35b8f3d010e1c1437080031ece041c9858081000a02e404986f90a66021c37086b71e7a000c7b38705020e0f2c2e181b08007085400140879fee021a049c53101020014049872d12c1024e05c8081000a1be4049930b03321b843828533053209340d983430166085497d89630a16132484590c7003e05c477987d7021902ce04081b3000a02e437c8535151a024c98581990dca1b8438286b70a660b943528f4f01661a940a740b38d4a0a6437c81b704d24edc1d28a1f07ce02ca0d9c0b90102001437c80932616066437086b70a6606cc7f28b2d211641320d9c0810172001437c8535151a024c98581990dc214cc7b383cb0363287c11c419987620662049c0811fee1b8432785330df202e400281071ece085495092a90006109402c80930392227c0054093817200140408ff70dc21be4299864f020e3d9c95085bb25f60a6435b83450462489c5968b230a160f941ba8092820f041c81d943500424c1c9844107820e1132086c10d05bd02f602280bc8333116c2f58a2680a70664029849d177d041e211932e817300142098c65237a108404086f90c9e0ba40028413237a319421081b10102193c0dc91f70d6e1be40e581070a0e11d479e80550c660c6c05c4107800a104c8de8c65084206c4040864f1da21be407481d1115621a410a8f670a62041c227943508e206ca0e8c05d00963bec14f41cb8b0e06a20dcc6f9053206de13282710c6506c6002841318ca46f4285850f0a22020437c86b70d4e45040d8864283670a641748efa83631084287851127b20a620d0c17f1a35066624f80528307038c90e417985460f241b3830e82ef01b41d68b3700fa12b201ac11d006904c623b8060823b047453b857914c504762b0856d14d904362178577094a2aa2082c4dd1925040e31d842c8203255c2ae40df842e0b4a065c045117903062138810816f196485c40b18d7e42c2057c5871ae1028601690a281330d643cb408f8dfa22b2029cbe709362f5a01ac991133a157c4c9400f9bd2117468a40058102001437286e70132001436f86e51fee3d5c30f861918a21be43738533096e01ac15d85070a124522002c531000a003c0659288801f14c4002800f1526170c3709206801f003c2988533000a1b8455584b700d62f1437c85c30e0a04742d585a5004b431c552400f800a14c400780e70175003e00285310dc214cc0124005806a003c002805325b90016298808f178a023c0078005006a14d437c86b718a243fc05093d51731028629880050141023e00780539fee0202007c035001e001436b8a9300a6020c96e853102ed014e2988053178a014c397800f011e00d4057913b121502be298800f11ba014c54986d70a6a023c002803527aa44dc3eb8c9080a7023c01a800f000a014c28480b1000a00d4029850b0a62023c05b4053811e00d4007800500a6144405780b18916037c8fd90fe815f014c39686e1000a003c04786d7015e10240588454815f2a4c0b14053801e14c43708035011e14cc06090ff00a602ba060c005006a023c29087050e5a14c4370800f15261b5c29988dd0d4e02dc21083dd088e498c4b180c10fae05e48fe82750909030606081a0816f44dc049c7d70141023e0478507006a14c423980050a62003c01a850d0a1e023c9448ff70d6e3d5c7fa90ff1dda18fc131408f8a624a24396800f15261b5c298850f0a1a141c01a80050b26023c081913b12ae3cf2047c72d011e43fc0498c5f04ba0752049d0ff04060432047ca930dae2374353808f062a44ec07d408f8b2644ec0888130806b024c298803517890156028816c806b015400785311eae3f6c7fa861f006a) (ReplayFast.packedGroup 6 0xc7c5248b1314de168431b8830863f28e420f8a73051a08ac32b86f70d8246a4513892d0c761ba42f385f90cf22004537431d8e5a0692182c30514e90c3e0d28fcf0e5a298c5098a5714ea152c5248b5d208227f46038a6e860b0d4c467408b8e5a022c392428b90524c1212ec64d061d08e613f86bd0d4e13bc27582cf20f63ada0d2c25d034a29dc52b86cd14e6195418b8343260227341778a630e26215c4d8879b101618f4145867b06c23d640558239149215241828a26847312541a192b512aa08e494e892c862f29dc0cac195136109765098a5714ee29cc177825d1361069653a8a7714ae29cc32a82ef14c620842a5854d10ae214c5248a2710161ccc4d893831efe40440d2431385fa20fa187c3c10d8a4b8a182c64f12a90bb6210896883df18ec0f742e3868a49e216fc1d71ea90b7680887010c8e26ca16cc4950c090b56357833685a71ae48bb41a5a2d229ba096c58b180a1ca2030c1a514ae04b453b80610ab229cc4d8825d05a6284a12ec2930d9a1954389885b0f8a0972169c239032909761ab9367072904b609680610a7229d453b8a57111a1564539882110a61ccc2c68b5d08420974537938320210b3636a82a910690b161a58e14857f0d5c8e8871884bb0f04300406180c206960008a7280c3018452b82ef14c606942918a770d9a29cc32a900910aa1fa442281231de60a620d2c061058a068e77e89150541018615f80610a4629dc52b8a4914e60bbc53186550d9a152c2a4871314ea215c42a879b0fd2211409181a503460d3c72180ab144e193c37c8a730dc244ec12e83a30692487c0628223139a0a3412f42bf80c2056c15f8a7714ae292453986cd059a284c1778a630a92289c3278ff70cca1b9418c840c859b0d5c7b688530f6a42744d842bfa512018603082ef14e63a8c14fc2931361018616282bf0a461b8453b8a5705de29cc53186550d9a402442a87e9108a048c0d182cd256a0cbc03080c5053d0186539806107450b36539818307450b1615f8a7714ae1b340ad852314e619541778a630e2612fc42a88530fd23e1427f8541079a106420f841d1472289c9ec92b5139a0cbc95542bf8e5e0bbc72142bb8d4a0a5205acf4b01690abe3608708853f29dc53992ab1399081e2ca8df28173081c06a8148800b02e4002429591520cb213fc6950d461a8448041cd842e0732038c071227d098e9789463043a1bba12ec06d075a01f20fdc1fb1c7d08ee36e86a683f7390c2cc8e3a83f307e4704838b1bf1025e03c809683c3039c952909103c105ce50f817283db166c66d417b82f637ba0e8c6cd039f1b3c4fc418f8c7218f44dc417b8b3637c2061ce1d0b36386a042c0150109009e319922d2859008e01186950c361c3c35086a30d362404944402382f6030c0f686650c9e07440c786650c9e46ec0e78195121a0b8c013802309961f9a0f6c0c314ee05ec061818f136207b4486819483db030c0bd92b502b629cc5318a570caa12fc804857110a63e142a0841d144d063e332864f031d074660c8bf70a922f5a0e7cafd15e61524572419f8caa12cc2a04197852617220caca7313ca064e96489fc831f284c53b8a73144e040c4d840c382f646ec37c81fb01861994327818f03a206c40cb88eb032624343c982e30ee2009c01187ed09960b620c9c26304b9063e332864f0b2208e40c7826304de294a0c7ce0f031e097419d854f134d030e8dd8ed5256a1b0430c861f0c42030c0ba81950362065c0f684ad04fe114c2758959114e0c940c985951a42337c93f8e28832b3b5431086c1256a46ec2c68195121a3bc4453832b033e13ac27782b3080a0464475863e832f0bbc71e419582ce059476a86c1256a16340cb81952246469c01488851fa213bc31f88eb1e41030e76a861f0c321b0495a91bb123e164494c81b103da12b413f84eb114e030c0ad8089052a124c20384b718ca01ac0e7823a852b164448f8ed50c3e186495a91bb036209fc714829503da10e466f4295951e2b845749161159d09fe202940084fb13e43b2426f935627dc4ef92c9149d098e29293e284bb4b0c4ef4239921a065c89141ed9daa4ad4256861f0c3207b48e38aaa83f705ec0fd826304722ebc5d1854904ca2e5a11cc2630472097435e870f0c9e150c2a28b8e84bb098c332864f04b908e65d28b9f0a4a09bc35e870f0c9e08e2137cb4f15ae0cec707426384c609bc13ac54314a509be5f9854f04ca2f42131c26304cb193c332426384c60994137854915de040c5f5426f8a862f02132c3570abe1b342a2871710a61ed41328fff0a862dd2132c54315bd098e131854f15e2040c5f7426395c62f3419984d116ed07ee0bd92b503f628744be823884bb08e42a28ad5172a2d349648b6a84732eac5d28b9115ae1954a01849f1ee223920fdc17b256a07ec101ca6d0a8a28c20fdc35703f6080c2a28ae1179208861998215845219541498554840730045e3810315f507ee1ab86cd0aca1c5c42987b503f615144d38fff13e507ee5128a69020626ba0eac23d1b9d02061838080836306c40ea41d183a238420fcc1f907120e1c6f241f99bf60e346f441f19c7e166c71d41df8d7642aa0eac5ed1c7906ce0d98e42836316542cb8e3483532adc82e417b83624e0c0d8817b0a8e0cfc4d7417b82f606a43978e430b222a14222830b2602)) (q (ReplayFast.packedGroup 6 0x2762b680fa812f0d648604085a76a1eea03ec0d3012d01b626181de80af0ccc468404d8d2e0412024c66b03d1010601e849880771bd441940318da210c2017c9b10666284a012c6a3004a010402b807d004a010402b809d18ea1b840178049010a012c086806d006200ec023804d028a1cf43ae809f00b6066a04fc04b0092011c35185a50b4e513c1728c3f11ce23e447e81dd0ba2329c656814d188d00be02080570d460094017807da89e0b82017c09d00fa055c020809f04a221a421581f7008244b404e8c750dc2015c88591b3028a00ba04fc041004a186c332809d00fa055c896806d075a0464195801d01ca0292042c085041607fc6424085994e07f4646407d80ae010401286a30c36513c1728c3f0cca1f2c4f68b1913bd015e04e86e518e900be026806d0b4e16a426685310ebe504465991eb005d0106012809d18ea1b948fc4025813a01b401883ad0c4618ac316869b0b4a186c2d385a900aa50440128287289e0284065815701da10ac020807d23421254209812f0ec604346178cab2276027c64084cd04360b44a24829908a6124c1428559069e1c7c1e58455009a05140428a7f00ae00bc88c40ed8b4e16a404e80552822009431582bd04a22d743968299129a043a065c7cb013a01540d1802581da01b41d68025019602742098177095610ac229805502ae14ec2668c750dc212542d385a92822148c34d85a518e6310c078872d013e115417782db18d2518490d8a790d9a200a078c72f00022a142a38a68804b0274065841318ea1b8403683ad0b4a186c2d5921d155601ac01240ed813a015406584130f9614ec0a98141122a3bf463a86e10dca169c2d49411243a10ac8f5804d00da0eb42d285ab18e62acc0e981c3005e136c61e40cb81da01b41d685a50b56032c0788aa505b6074a078c09d01e201b41d6804100aa43fc5ae81010e5a043e2c683f8819703b404e861b00da0eb402a85a50b561f2c48a8025013a01543e5891501da03c4372861b00da0eb402085ab21fe431c08080ca81e3186c03683ad07e103b603683ad0082027430d86e104ed032e35182e506410276076809d0196046c1ec40ed8812032c1ec91dd021e0864089409d81960f64078810f00da0eb430d806b082a1d24037869b04fe30bc06583d901e2043c10c821303ee04bc03686a305ca31b461e8c5318ba470c62a8c5918ae0fec0e0829101390286203881f01d9027604e8c6d187a314c1ff88ef01410c8663591c30641044e35182e5013a0ffc8e940cb87da032a078c06d075a1a6c13f804123ba1032065c06d240a103c0788c750dc631b461e83ff18e60fec0898c7b196a032c6158c57186630d40ff80d31725044e0368c6d07f6044c6248b5509f631a2078c09d0c360f9463a86e3081e481404e806d075a16942d580df28c631b461e8c5307fe31cc62c946107f603c4792895113660a448ff440fa3ba01b41d68041013a103603685a5272a2922204c09d07fe2922195c62d0d463c84204832b03e5102603683ad0c56186c22585a5186231f451489db037e269a203c043007a30da1ffc06d075a13621fcc91118dd0fc67ab804116b9046e07b869b04fe46fc08d43ed8d36186c13f923f07cb199494443db80be016425b414598ba051462443cb833a4b3a1e1cd011cc208f474843bf88ee12b21d8c4e124790ea644284ee827304e46c043a7a3521b047fa9072874b000c00043a387c614721d0c89b065905964e281670051023e0b2808f09e10e7e35b870d00aa1bb21cdc59b1c010e3628e838b880a13aa1c3d1b30c890e0e5b9844d111e0cb21a4c4c10a390d1e0998308867b16646f84337968a3d247b0433186ba1b3c7f1918a8297351c0a58e0e83ab101428e412199a607546f3411fa3b6048488591cd023d06ee1ab81ba811f14c4260851902ce023a190c32116b10c9620384b486432b045af42df8da6197c16f42ed8c9e0bb218fc58d1c3d058e3598162863b16bc2f9431b8d761bf42d3866926763ca418d88a90d4d0c3e35c85ff077d067e25f819e860b0d8455142f186c246047a68ff085bf076c1ac82a505fa1ea216ac3590cbe430214ec66b05010a568bc867b012a10649f242398cd20f6c2fd85de83d307a42fe85e083770d8441d41a58f72021a045c5e70b8901860d280610b1619b4045829d1425022e2c5940914e627f40458a7126d60dec4e6828d26f2144a045c66d26da0c144e6406194ae06940308379011629cc51c823914e229d431c8a630ade107c25f86f506f222349c1854b149227f416a86af0d56279453782ab0d8e0a54454815b02ce150444287f70392204c16f81ba85ab0f4c36887011096212440987e9264e0bc47aa42399472298c53a8a730a9629244fe938304721aac537904116b908e636a856f0c72152c524841f097e1bd42a68a27208229bc2d087010472212442189cd106a1fcc151854102b643c211cc359051a18e47cf870080c3284c51c8a57034a0c3c53882390116018211cc37b06390186539830f142629d452b806114921ab49b94061834a4de453a86391472295c53883d30da2168c37d806114c612fc5ae82d513ca27f41a893e704721aac2618a6f07da457475b431d939a1eac4fe430f947229cc32b8a130dee295c0d280610cce0c3c1bd89fd139a1b54154822b060a0c7453184bf083e) (ReplayFast.packedGroup 6 0x130405280a9005203041ee86452186139428e40ad8d821be413f40a98d82017402c805b020a237a052c2b105661b0432592e30776109c0144035806a10b452b80610152284c1aa80a513ca27f487687a50f6a24ec87a40a58152029401789b1006a10b4509835500c2295c4fe812b05521b547ff87b71f8e1e9c3f4885b05ee0bec1fc80ad14ee4b8453940ad8d7a1be49f086ed0ab2148c1d285010b660f62054c0a5136202b453b80e10152047614481b6815b00d453180610e2216444d880a5006a018452b842d0ae627f4095819313ca0d0c0428da8806b04d4056811d006a13044c980a520460bec539819514ee0d8c32a829f09a502b6056811d823a2922056c0a5242646a409a8a631472264c0528a73125a12b432b80ad015205b449d8dc8815b0d7c05690b50fbe1cdc7ac89b0826b05d405980a5023a29248d484c10d8229dc37c853106fa408c03382a305f6043427881350b0e28e420886610a3a0ba44fe4135a046019c10f86f906fa14c48d484c10a360bd41a382bd080904765318135014b0474052843c832b26c4017833b03162792052ca63014a048e2a48a48814b047495a8a27014a28e420d872d14ee048c0ca836514260db45318f5110ae19048dd8a6e814b1be436080a500c21cb453b812306fa0a8c0ca83650982161c1568a7105f227f2156c0af1f16437415690708247029403084c1032a0d943968a7713fa1b3c1b88f9310aa1e9c1b7858727f6062c09190e713c90dbe51c8a730e5a29dc0ca836513fa3e4c42b880b023a4ad47d78a26832b02943968a77023a065453885a30cb61b2c539843b14720dbc980837520ae279453183e70546107ca0d885710aa1f6c405886314924ad449691bb07da29ba1b7ca730e5a29dc0ca8a710d96284c1ab836f1ed910ee53980a500c21cb453b811d111a27f40f78a13233a0dbe42d87c5085e26c20f7c0c50b0e0dd422091a7021e0f745e7419594e60294446806105361cb41f38a77147219843358195144e07bc42b918b13f90656132811d823a1cb453b411d823a0d0c0ca4193a59229ca08eca13136208a40528175065e29cc0598a770caa46344fe40a58876298c4c9872d14e629dc052832f06de284c4868192814b09944c9811d14ee298c052893b221e064a052c99306c6289c2a48a49083a50844298f850d6e02942a08a570972191429884eb2376075686181d48877298c37c899302b605b47c086b70e5a29cc53b811d06c650844298f850876029452b815704ca289c20e85490a82292425c853109d6062c8dd894307890296052841d087b0994513443b82da0d0c0c9c9e5032626c221cced1033d10de1a1910e82ff1f5c861817e886b371c38f8dc4886714c400044319f861c02217c357079510b60308992884f016402f84b708b1034e0698d20884b0cec1ea89ec80ab0154377440f8cde1c9210ec0551e0a3f6c14c821d195e09a420744238cbe076c7ae414d829a3f9a207d0890cce211a206c16d1731086e80f821a880f053409f425989821b040e740b38e5a1adc0598993250e284c20382590e464224539861913fa29c41468709065e144a048c3530122021a059c72d132602cc030440986764b1c75585f4880f162403043ff8512153419f933687f7141c000439f8c320e7a1fcc0851b490fd639682b706160b8a1f8cef902be0d54469896c834b0cd411588cb0d061a1c3c781a487db18dc23193c5079a179c84091ca87cb1aaca1c43d989720502058c63d05261e4440580b087970ccc99043b592123b6499043b18f6a1ccc466808686fb1aec260814086cb272c4e8825913aa27342af89c106ae508442987b5137e3ffc4cf427f898214c432281410a3a0b3c8d9425984b20d944e689cb04fe25c48d4843684b309641b2858922ea27321b2d191139509664e08365139e0df44e5816d04b236c21d0c72d27390cc61ab8bd0837715ac0dd432b94ee151453642458d9a40242b884bf1dc102c612281bd01610b9619f908705263e7a12cc15f130906ee0dd82e484a7094c12c417f9a9a342c0bf8d3c864310fc21d8144863b519450e42f18d5a1aac5fc42e982460cc2172cb1f06a22c8216dcac316790b4631d8649136d0b1e146896a857b0b1c7824297934e276c96489f284ff274c4e489c10d6a26fc9f389ca84f340fc13c81f6804b00941d84277804a40120f0c02503c1009e012802684a300941da423b804a11ea028c02500a1086e012924c842700948a14205804a0ba20fec025174d07de012890e83d3009426741df804a0a5a0eec0250a7d07660128850839f009478641c3804a0fd20e0c0250b8506860129434833f00949ea419b804a4a320c5c0250fcd0626012922c8303009490f4177804a48320b2c0251e81055e012915282a70094870414d804a4502046c025011903e601280f8828b00943194141804a1a9a097c6bd05560e8208dc1d10e2504663898fbb0d9a296a089c36122cd043e8d38164821b00940aa906d0475041601286fd0fce414a080c1d90ba902a63fd89ce814f0d6c0c5406b81524c2c03580a681f70d5c4f840f19eda1c6c0e740b5a462296a053d0ff014e02a413d801f016903b607680f10302062468840f181da36d40be8d2081db387c0d08db081cb1ab43ce40cb9ed63e343678a00814b15c40cf40a1840a0c7204fc66305e1)))) (q (q (q (ReplayFast.packedGroup 6 0x56607580c90e5a2eca064c5530dfe0322075d287057a0aec9098a0f057610ac0758b6d0256056490992870df6101c6ca40eb8576484c94386fb01d6101c2a28b6f025605b449d8d7a8247151409141598d6e056215ec9930a8a2a7215dc42b1242505a075c6bb0d6e03aa156c58902da00820dbc2c7036d02de1af80b6853f127402240198caa0062045c3cd24aa022c416429b8e5a49e214ac33506a60a3414a87c107290a5619a83b085170d541e5425585b606da071cdf301b2337a046c6290c42038c04640578cba260c083899d00ae261c4c492c9133104368a2939a80af319c4c1864f1332041c4ce89551316015c081898c80cf04340334107820e1972086c4c10d76408c0868644820f26644c9872d020e19bc13041078e5a0954083826183960d9212ac6b70e5a04cc4c7916f0c9e192c4c18c5f131a3bb44ca8293075e37dca318ec4820f1bec35b8255028219bc0998433020e04347d342558e5a2624070898b01361adc1fd81070bce1c1c327898318be0a4c7ff93ed0c09079e396839f0265005e00b81e683df005c0f7410f802e043a097c017025d08e600b83a8846f005c1c1422b802e0aea011c0170045087600b92ea840f005c3e341fd802e292a032c01700c907b600b829a83d3005c16141db802e22d20e1c017077106d600b88ae833b005c42e4197802e22920cac017114505a600b888a80ef005c4434075802e2212014c0170051017e00b807480bb166c68e405b83da337202ccdf3067a37ba023c1c31e65011632a8076803720949e440198b0620942ab40178032065444e889900b2005c00d805d00be19948dd864f10ce028c150887f078a12dc0cb401990ce21dc00c804510f606747ff87b91f8e1e6c42d804724be0dec44982d506c9011e43b88a125c22262022c19d032a227402d805900ba017c1bc8343114221dc43388712592226200cc19d0032005c0b4885f036a016402f805b00ba21c4022804710ee0c246d641b590be06740ca889d06860e040ca889d008e01143968b98833b067400c801702e201140238255275a217a0cec19d10be4bcc0ca889d00b2017c44c81b5114216242c5888d000212d439681f0836b016402f805b00ba065444e912310e2219c9648876833b0114023825502ea40620cac88d0a8e22220c9c19d03d1053e32b93ca82671cb4096872500020e9410e85da825b1cb486841078e5a43aa07ac289136d02f653f8365136e0b4404c4081851a0d92025c2071be1009ea058005820e009c0028f39000a04b49ae8027020e465c040804b0b5a152c05e8ba081032fbc2a88c14809700140138bc3025a4d7401380f50cda162c41c8421000a465c0968f3123ee0d3c9ae8027020e1bec099804b01020bc45da8bf9184a0aa411584bd029d020641c813308421ae4326830f0532051411181b50102285c5fd93a91619020657b833f0512064c289808105be2d4a0c9c1db0da60cfc14484231cd2179c02a4005804e041c0028c22829f197c36981db246e42fc1e6879904c104b60138107232e04b41bd81931626053c5dc8b8b18222ff461484bb0b421ac499c8b10829f009c0839197029e009c096837b03262c4c08380bd032a2ce45bf92bf181d0656013812d06f6064c5898107170612ec17886068327041c542812d06f6009c0839197029e06540c985511811065619a8b7b17f62ccc289828915e9064e35684bb0c0e2e0a0a7cba10aa22ec2013c58b0cda3c040838a85232e041c0138bab232e041c01385471761009e08391970cda1bec0c98a73032a4afc0a784210a8e009c60e414f8aa6053a0cac1071702041c2a38a728327041c4e840278c9a0f047758027089d041e2c5866d0326041c043936d139a162c336936d0326041c8a58087851a021a048c9031f820c0a043c3350c721bdc32c822b06a6065438086830d0e024404380ab0f72202c30b935b08323dda0cac22b0cb21bdc42588430f36202c77c927d26b61a3c0558495263d041e0c9866d020e00040fe812d069e1ae411b865904560a3450282a9032a2a0452f930305a61b540eb82fb0f5106561468195261a4b5a11bc12d06f6064c5a3823683fb162c336872b069e4d4c0c989d3140a29ec115828d0c6e1dd454080b70f723ffc4dc4107a6ba162c3368107107204cc0fe91f7069e064c8cb8299168e08e41a583331bcd08e65638b0f15a60ce40ca41e78d7a22bc0a04133a7123e2c1f1823903ce2a64099851e820f2f142c581fd0d7610cc260838b05e9012e022804b020e4c941ed41fda6ba07f40c9421f893e23920fecb4703fa08dc10f8b890eb22c3a11bcb1d0eb22b1a10fd31d0a2628120fec3e30bc507562a28bac832b1b4c146884f08463d6c305828a8327465c50d8193232e0a0a0c9d197142504d632b841b0936119a02bc6550c7a0a4c11485830666015c4128294818300d494440ada18607f428d4033831200ca010c6c10a6242b405680210df20df41678344815b14c436091bb256a130483b81d5215902a61448df680431b04010825901520c5405d872d004102a6778871f0e15029637c837c80431be41be890d0d821be401092b52376191486181fd09820e32010c0a5046e164c21480210566243426086c10df202b44a184810a1a051438283a6814b0ac41598593014a1ff42f88028814b0ac4159890d0b26) (ReplayFast.packedGroup 6 0x3d8c0f785e9041e2f9415092f1012627fc005851525a105667c686550e3204bc1b292e100aa13dc12789fc825f195400c85e700aa0d8497080cb21ba27d2047ca4121ba2a0202ac05506ca023c8b98711006a1cba087d08d1e9a4392047c63d052615a40a78f7121a9015602a8057211a215c405885310b61f1404786fd052618f40a78f850afe00642f3865513fa1b3c9648035021e0bec40e832f067e109435e82ab02a60654528931514d5043e388810f28a21af4212410f8e22514435486bd233227b2047c08f085e27c202ac63d00aa023c4f88333045245e420f89fa811f18f414986552316215c429880b0f6a053c7ff8a1280ab0dd400c85e7005202fc365863d05261c4402a810f069a415c34c945106ea0154149863d0032179c01480bf0d96043c1a68231269e109422082fb20b2207404789fb140a152c0ac410f88a61c4401a83e7053d015637e80190bce1af415592d302a6076c197805505f620744fd89f70a96281205fc0190bce280496489e90d7a4b4c19787a300a900a61ba8441046242049db83e103d6043c0148167017e04bc96f829d0d323b4482e8054803318f41498677003220a441388250f9e3e143998ed725c208d412889f113f6506c2ba841f0d161a043658541210e28040ad8a050cd6243430789d721b627fa128c2350c7a0a4c33b88251dae4b844148f5b00321954128836300ae096c12ec9f9274a27ea12dc9f503da27c450082c10d964cca128c2350c7a0a4c33b88251dae4b84413873307ee50847c686810d9a421c11b824f8ada04d402b89f503da280211bc03514e908d631e82930cee08dc4128ed706ca0d849c3860903ae1e5432a822504be4354379868925b6117c9708235019508de4128ed706ca4e1c3668134846b3e2c4fa422f94ae08bc115c22b14bd08be1178a61141e1cb435b8a5d00021bb417d826112f6015c4fc9355135908be0cb8a5c8457151c52a421f86ae08a4199938c837f06fc511420391ee043a0e9cb5700ad06fe2a68a54832f283c09a885313f21ed47ff89ac82c7215c09ad2e113f1037e4d6871105de037c4fc8f9910b61f1421792c9141e278408dc3432601046608d811881bf26b409a81971446037c42d87c500ae27e41b98163256a29142a18a54832f037c42b880b0caa087a0b1c32f264104d602b856d0e221cbc096c5911c850466530865500ae15b408c885b0f8a215c4058a5b135a3ef41459189093e12745078a59144628d432580ea8237298406f88571016015c2b686550b2202744d6866b1efe0a4c2f38df304d2178206fc0570ada195408d40bd8a8600d2058c7bf0515017602e8d1e80cb1314159814080a706dc0208053256a01941bc8079865628c2032c053256a0ca431082af006a1cb4101405380a629a454386f506f2009c51f841f14061cb407091a91f9e02f451640538686014c1bc8375062a2b244f789bb140e273c15282fd0812089453e82df1506192c37c837d1295014e11a806500f24b7c0708293088208c41a186c113de014c3598a7d0c962bfc1e083bb00d600a405f882f0c4e183c415828480a70d0c4f782a3088208c436080531506201c53e864b15fe0f041dd882b00d600a405f852d105d014e1a18a0713de0bf422082310c7a0cbc36086f9009219ac3078a7d200606fc2fa85e720161e8480e861110161c147de822f032e014a03cc0650686273c0408299046a1b04058807901be23ec219812c81bf08944f78a07054a0bf41ac82df081239dc5418a7d01be2352058c225004e27bc50382a505fa0b7c2048a8314fa17e4918864b11e101e601a8079074a05ea03cca0704b6290a032c9bb134603844e783590e5a388a020c1b7121a074c197816300820dd403289af1342268c127835d0d9e4b84143885710aa3d8c3ed87a713523ff42ba841f03ae0fa413d80ab227604d43ee8297092a08da032c90d02c60a4c03291a91bee0a5c01a8fbf093e38ea032c16305262434020844106ea08ac96f82350caa1b0437c870500f202c403283ad0efe094427540b1865e0d7477792e080cb08c44eb89ff100e16dc50087cf0cd6065c4148065143e3ef203cc03506ea08d422082310caa1c443608aff07820eec035829700524f244179021104a189c1f38ed70c1e3eec8c58a008083058c4868175139e0cbc040824f0c7a19541b09173016221b44eb86cf25c220741fb885705fe0c043c8879b10164ffc7ac935b006a01e420080408163089432a832f259227ec01a855f21aa215c3c880b1092e27fa127c655134248444d14163921a29a44db89eb065e1b04501835d054a0bf415e89d106ea11041158235049e09bc6e1853d100a058c53c825d145a151401a426f8dca41647cb424fa3523ab403580df20be0f0a0e9c90d268609bc18281b72376274479792b51daa18d414c81d3049e2d2c5688b87051249b2127c6630de61b3c7c9885710aa216c3d387c505862c045668ae713660bf47fe841d0b42185c127839685873e4c42b8663044a0af45b18b6916b6168446342bd8d9e0c4a137d34306ca243432a81b7256a00d414682972792151441293fd13f506de527826f01c21cb40db426f94a609bc52383430cca193c0918a208577157c24f8044845f08c422083750cd608bc0eac07702890566980826e81d710840ec40c982b203240ea872d01d5)) (q (ReplayFast.packedGroup 6 0x2d451380df01821aec260837d0a621914032907703160a8c0849059078227949ba86ef021629ba05fc4c1017d037e01a806101be21ac85991ad0fe24a2206fca73020a28e432b8237006a03c45f686ad01be29dc539800113fa10b452b812b136200d411b938305260d6c8c980e51f3a179c1a682fb2692062a078c10500c229cc05a8a2701be03c453b4105936229cc01a8b5d251204340058a7680df1aec37e84c106fa14c4322907700ca062c08291b320b20f041de806f0746180c9a0410da32e03c426086450b0a062c8d993fa81e327f4083835b136229cc1498035270610cc35d86fd046e295c203812b01ca0d348ae8a6f0d560b92072cda31f46366a06fc9b1001629ca065c54b17d902fe0c58386816f0f0425440b5812a10ac5ae40ab801626aa053d0771e8e0d2204fc9bb0ad2025e32b89bb0032215c3ed880b08c64f141e685e70bbe004a04ac6ff085612b411b80550a8a023e4d7808b801629b202ac72d05360e940f84045a6ba015a014c55b146d006697089a30017002c4298054801700a4022800b04ba00a439990870d0a0cfc3c688c3202211a400c808b0d9a011431e82930caa215c42a885b10161fa43e28fbd10ea023c1cc8fd30ae227ea047c08f04160e62047c40107320c0c3d687af0f621ddc3a08341284e090c11381c4808b0cfc1498044811700a419f800b052627e4022c35d01560e52014c00b008a00a44128ed7026900a6005802900ae0184005804514be00642f3863d0526037c0b1814f06ca07444fc879b146a0d8404f881b03ae02d2022c08b012e01142178a1a808b002c014842d0c7a0a4c3668565008a127ca0188570f22029c24e808f092a02dc32786f9084218f419783ab012a09249ff822306ca02f63388144816f002c014842d0c7a0a4c3668565008a127c13280a7885e282204bc00b005210b4a0188570f361e4431e82930d9a1594022849f093a00642f386550e220c2c37e809706ca0a648b98361044a3d6439791450d6e0924123832f067606f47b3826513b628a41e482e11e120fac2d78307004a33c204bc00b005210b431e82930d9a1594022849f093a015c3888097018a0b047b1820f1012029c397847e814f0bb408d8296812f00a4005842d0c7a0a4c3668565008a127450f8a410c9e25544ee92c913e9023e2178a0a80ab002c02a408b80161efc76b8055a5c20972014c00b0caa0d8c01487bf1dae03c2014c363001600a402a8a5f067e00642f381d10f3a022c3558a4514b2410c0df405580aa0d8c32a871b10a61ed40478fff259221643b9857d005205d438889ed14360f2404b832f182e056c0534097812e08da047c02900aa2812045c33f01c901561b1880c805300a41b19321065e46ea014c029012e00d2014c17505261c44014836505320e140e9402986660cec01483c9065e1bfc1b18175001600642f382930caa1c4402a91d7086e032c0ad88590ee608dc2b68119014e28042f489fe80ab19ac2f08f3501160b82014c363001600642f3865513c2279c366857d0e3617a442a89e90f4e1fa401483650cd642044eb85e1079a04ac0eb85050d223eda014c3630caa002c4f0871b10ae18f41498225021e02dc33489dc80171c4414980190bce002c02b8363005217a47c6885b0f8a015404786f90d6e4c841cb832f06760bec37785310382049c8dd89e6811f29ec35c945101170bec1cb40558016015c1b180291f1a216c3e280190bce18f414987110dfe0cfc80683910d520beca2840298016015c02a80190bce00a486e808b011e0cfc04b8a70815719543e087bf0e663b5ca1e9086812f0d8c1da408b8032179c01490dd0016015c1b182930caa00d4484885710b6202c3e293c9264228ac19792b5149a150c5334029811601540148a0a8117002c02b8363044100a602a8a3d0032179c00580570526195437e802906ca42044fa918b2592216c4ee87c50d7a0aac13b86ef05f64d5a014c24d0dfa00642f3805500161954388838513ea462c964885313ba1ccc1558153033a076c519832f2236023a005c0550032179c31e82930caa05d4005885710b61e443cd87c5025e022c04b90dd085e282c4fa86fd259200a44ee83650556054c112825f146602ac51b40978032179c02a808b025e002c42d87c510ae1e6c3c881750c7a0a4c32a842f142e1bf450092c913d20aac0a98a4d14ce025c1b2822504be02ae1ff80bd011d025e045800b10b61f142178a1706ea02fa045c08b0016216c3e28857101610bc00c85e90caa3ef43cd80550bce161c51b8a1f141627d451d90432592025c51989dd06ca152c98083431481022e005885b0f8a215c4058813085e00642f486551f7a12543cd805501564b2404b83650116282c4ee86fd05564c040a98343146e28cc2a58a40811703147d5934509164a7431783cd0bae075c1608a1513b2022c1e481528157002c42d87c510ae202c21780190bd2173c09786551f7a12543cd80550bce0a4c4fa815906ca089412f80ab253a002c42b87910d9600642f4817500aa179c31e829313fe27f454a89fb057604320acc0c513e227fc94e88bf058104be32a800b10ae202c7de849500aa18f4149835d06c20d944fa80c50b0e07b49a28a0113f627f44f986cb0575002e02a801925c204bc1b2815906ae27d4062858703da27c450086fd0582) (ReplayFast.packedGroup 6 0xd9201cc039009e44ec049404f809e378401c8c7101a6348406a8df3041e03b47a9404f81a6348406a8df3053203c470180e3049a034c69080d51be600e402780d101b619c413884af1c3e38a417581e30f12206401c80d71c8202849508dd481e3034c69080d51be64adc01c40e381ae034492380db08e20c9206dc03918e20782069d13b0073337c069803901b638dc236876701c500e6071829919be036c71b80d301c631c4126826b04e6099c0bb8de11f7e337c06980db1c6e092c71880e301ae3904638842b06421934714839d01e2104c71e84d500721f343c38f27035606b495c8dd481e3337c06980db1c6e092c718839d01ae038c72091bd08a60f5c3e887c907664bec6ea40d781ae37cc07180d52276348206bc1e901ad03b613681e081af024c71b80db2276337a049ce3701ae3482041c083227605ac0498170808f1b940234003800626aa072c173000900d651280b514d1005600a80351f5100a62b1802881bf050c01640cb8712383a05ec11509ca081a053c3571349027e1ae8a02812f0c741ae80fa81170d940898359140d00b601f802d11c502260b481d880ff03bc13e406f9c3a015c8318d8e8077387c2cb8e1a805f03b40d380568033440404492bd01ee08e200ad043078219347d4844f082a2cda001c0050116000c2a389b88007000c4dd872d2351004e3fd806a8007022c001855f0009000e0028003137200362a3808a800726dc32a87110df2193c95a832f005e26cc00186810d0e1acc38980a310ae214c4aa880b0f6a26940028357225e0c341b282230c2a00344d484210179003600a93d7093a004c33580968007022c4db864f23524ad40178003136616844db92b50c9e1b0437c808b000a006442a800d12aa033c4d28197097e01fa006c9b7002a1c4404580a3068a00344d6806f0c8a0df413f89a9014e03e482c93410bb2107c24e809e801b26cc04584bf0075000e4d9832f0caa148c0018005135a500c25f82450dc2215400680cb014600ee01d89a2819726cc2d08955134a01fe06f89a2801b26b4a01885b0f8a214c3da88550fd2215c40983cd0d9a12fc00a89b30caa218443286870d66028c4aa89a506ae0afc897830d129e01fc0b08365045a42044d189b500262c9c06583cf07a2128c006402f805e41044da402fa086179c1e091a90d8200bc37089a920ee20f44d640cf86fa0b3c322408b94d226bc04580cf235226bc0788e15041a01aa053c6bb017e029a067c9af14d2039451b808f0cae10cc396800514d603c4149849d019e1abc35580a314ca0f0477581c909da444c08b81fc81cb26bc534863d005e299407a8a6d0e5a29ac07886ab05ba212c426880b0f8a039400240f594d2002c4d740f1865e0cfc95a8a6a81cb27ec4d78293029e232451b80bb804e015a022c04506c9028e4f580a313de002c4d040a393c602ec39680a28177275c00280e500ae02ec4f0812b13d6000437d8e3f1b2a149410d86bb13bd0396072940713b9039600289d7250e0d9405d89e10ac627ac24e865701e227a4072841f13c503c61b289eb0cce3f3c1bc89d9051a0a546fb89ed035204ca072c3d305ce167a05dc9eb01e227b400280bb01ca02d44ed91a913c6150c4ef40f1800a151c4f140e5a42602ee39689e3014727b42a38004812b150c002401180221af4383861927860d0c36186f9000a01ac04a872312f6041c05183a500aa1bb40c980ba81471b0c2e9409580d6001400893c3065e0d0c3618381012a280c5168a87143226dc7ff821f27563f1c51f865b10b629fc7e681ed014502569e186c30d7a1c1c30c8011068600141978ff501ca025489280f113760a4c6fb8fbf261607c4205845a81e3002c0b740e593e6269c51884d1141102ee1df840c80d70a640408df6802302ec35e87070c4218649e183430d86039407880111bee01ac04085eb03060a02008c6c327860d0c35e80bb1fea1be47df930b1c4625241b3845b00220502035c6c327860d0c35e87070c32188405d80e501e237dc040806b050204c471181f5129102061b2808101e903c60f881b31f7e0efc14081bb1c4502ee35e80ba81bf1bdc1664033833600ca065c6d3020102861fe80a080cb1bf403240c18df21c5205cc03d0171017e29b853900bd028e2b2822e811b04dc09e84c901fe073a043c47903ee02340c040858b962492030c2d720dd00d620a84ab00bd00be32686c50782468c8218421089e3ecc07380a3082a32a400f85392696045c2764005846e00d453986390182284c072808506ca00bc0028a39034a298a017c0c1005e015c078808506ca030450983110f7226c43cd80c1142602141b2836b00c2039411b8a73216e28e43368585010d021603080df0d7a03045098237006a26c456c808510861d148088bed14de130429884eb07822d72042c0e500c24d7407886fb01be00d411b8ef902f2054c0658a6280c30304030803506950186216806101ca0304509823701e205b4042819906aa10d2042c42d14ae298c2b980c100c205b407880df13fa02146bc40f1818224ea072c9fd14e629dc32a80c1142608dc4af89b081bf030450980df06ca279415382370d5e00d45a88a730c720d4c21840df818200d45a889e5142629cc11b831701be2d244218ef906aa1f8c87a40df93264d7421640c193621bf45398035020a))) (q (q (ReplayFast.packedGroup 6 0x2f8417d841b0cae4e443e0838e8053008c01480e10e5a0952014c0310047008c26681228047001404380551459007e199856107e202c2004c80b05b216c2001c01f000613dc0048023006600e40358df700523d8c2c68e42805300a4149802e807313dc001801f004600cc4bd806a80670d3c72183a10b21008e004801f00060d3c00284f70e5a008c2c8805701fe02744dd8293150d008e39680030046025a017ca8706ae2862014c0a71375008e396800301161cb40048003069e1be41188f630882008c335902d007602d432781d4804700247b1872d003e000c00284f70076023c5978029083e127401189bb01e23ef42588462804715ec011402981b6290a011ca7f001626d200fc00509ee0bbc01485670175005e0658df08013000c0198023012e0a6401c870500121d9c0758fbe80131be401980231da2000c27b809700720d0c0b2905d01461c1435b82130076023c14c834f000a03ec017801f25de0ac481d81750082002400b40418d6e0a6412680050dde035c5b082fd00c6016a017c065005e022405a402f81d608742c6913b010600ba01cc0971da20a641a786f925a6469c051905d02ca4a9c15c40338e5a008e001834f00461c9414c800309ee00cc01c8fbf0c9e03ac04b4039853213dc019800305de390c2c880c5007218fc7ab403b813e2a1a01cc2ef0066390c2c88ed105320d3c04b90d30582417478d8fda80670bbc002858d0ece3b3c0fd80e52352068a011c299000a13dc33786710b1a1d9c2f540038046000c018c0f514d9008e39680408007013c39680050006005e2a28086800700142ad80170d9a1c5c42d87c50062149405592b5065e0e5400b80050062149405592b5065e12fc46b86cd0ab61c5c02180030016149c294885b0f8a214c3da87eb0072008c27b808105220a3c3a187b10c9e1be41c9831f084219c407581451432088c0484031802e1b3402780050ab61c5c42d87c5097e235c3f580390e6a10ac01184f709fe0f3404a80030156002c95a8043065e253c019808105220a3c2ce83f3094e114c018858d14fe3af4370908080673bbc38b4017809e00142ad802309ee2a1c4dd829300ba09d4543864f0df24ad40198e8d1d16163437080b71d1e29f42f48a830cd248c418d85df01823cd41a2846f07be2dcc3bc804d0312005a019c64f000a1be414c80330076163433881a1263500ce14c92b5150e193c37c92f10ece03540f480e900e60124210867101d629f411d8749150608140198345076e2f7c2f481e5036a19fc05e8ebe80bb26ec54382930d6e001401185231bd2098c061404f800a0104027852500ba46a40558a5280bb010404385450009013e011804100d613dc002855b1d8216342c880c51a6605d402e804f13760a4c6fb807d01a23efc24f8eba80fb19c422986f90856193c8a280332865013e02e8023008201ac27b80050ab63b042c68591018a34cc0ba867108a61be432a800b048a01f42a283cd1a02013c068405d8046010403584f7000a156c760858d0b22031469981750ce2114c25f86f9150e1b3446b87eb0a8a13fc8a28a2d079a3404027c1e102210106011840f00d5008e002805d0a8a008c2a1809a804701740028543009e001402e8545001628b43278665065e1b342b287170046214c3da80ad01520c6402040a98c2a002c0548a18815b013c002805d11ae1fe42a2800b145a193c332832f00461b342b2871710a61ed48cf815b00a6286411480a99f82280a04dc003134d010e430800b112900e6021803f0a09008e02786cd000a159438b885b0f8a017446b85450fd61cd438884f70072148c29385250045021e0688a2c804716447218057000a1be40d88023065e1c148528395072636d40ae80871a4202e40bf4087810e09e201cc711000a159436684f70b22390c01c8057097e211427f85030a8638f42ce812502520fcc37286e11c06390410581490ebe353446d8e2880bb03d4027c00500ba29b4027872d013629a2027c05d14da02a4027829881531c7c4d7804f01520d92027c9af06ee0dec508805713f60aa40278a6880bb017405680f706fe13dc002855b13760d94144815b053203fc2a1805281ff16446f940f780ba02b44dd84f7150e03fc2c8837501ed03fe35b805d015a26ec5438293000a156c37c80ff06ea015c5038df308721d6a07fc05d015a26ec07bca1d0e8e281a056c72d015a03dc1bd806a81ef13dc02b80f702be457c4f840ad800a156c056405d80ba00142ad8011015b0ddc14c80811e21017600285430a8a156c27b8a3114a64ad402e8a1d0632014c2c88db480bb00142a28a310a86294c95a832f1376427477c87bf26422a1a02dc05b0b720172010c6f9015a008408f40f98df203e207dc543036d03e635b814081ef1adc37c821a81e3290c54183d314c103b61998657093a0a4c1f78fbc81a72974064c0d314c1018e0058a06809f018c7f9828a8037194c93d801a80270fd4a02801301922e54396804e81931cb415b80ec809f013c064811c80271cb400940ed852645cc6fb866f1da2417409940558e5a01541498fbf1bed038e1b492b11dce201206dc35d13e9035e1cd8dfe81ab03a40f492a91ecd034e00589ac816b02d406840ab8156293a068ca310016269a008c72d002102860f982c48023004417140939d4e1c7c752404f8192) (ReplayFast.packedGroup 6 0xa47d285590462005c00380210026018c020803500ca056c149841f029e3fe48cf4017800e006c2608054801f09ac78d929a800f003400f80291f4a15643fd92d3001e00840518007004600c4149835b05fa3a0482f8092800f007c0149365046219bc00b800f02ea1bf40108055086625647d3895d0372001c1908fbe803f00a4969801e8053000c1b2401780064c4c14c90bd0102379c01c802906760122007c05d00420154219806d0406015a001c003049a0a62001c021051a00ac37e8033002e000c38f800f027244040ab86bb00a9000e00b803302ea00ac12686fd2632061482a803724320c641918de7003e000c0238058802f00cc0ba802b0dfa005c01d804b000900ee36b814c802f00ac38f803302ea09342e68017010e3e6c7b791f7000a01c40bd4017802e47dc03c80cd0d3201a40464017827a04fc03480168067003402b837900760d646f4402b80560082016c3d5011100ae12681ca804b00e41f24021801a00ca00aceeb0392410c10c83c10c9a005420b84ed098a01dc7d4844f01ce017a00aceeb0392410c10c8115022e01dc00a401da76a3e6c8784017803a031a003c1f9009e0094003803d0056005c1c48d811a8624a4026802100a600fc016405380a6013c0fc8025000e005c1c48df70dc637d479281ff244e376a029c02b009e001c0fc8025002e0134010838918b637dc0ef86e31bea36044948d43007a0adc0168f2503fe004488083371bb501360458367003d00fe02781f9004a001c00b80390676010200bc03d19a6379c6c28d4701b2385437186e51c26005c10484d70fc900ae0fc804f007a00ac01f8de7041238543718e12807f07e4027803d0056001c01283891bee36046a18df3038e1b8c3728df5002e3c940ff84f91bb6145c0d782b7039900f601f83891bee1b8c372803d1be900fe70a86e30dca384c01ec403002d00ae0038233004a013c0fc802b06b600f46698de71b0a351c70880d9007e03bc0a190511c2a13e43728e0e807b0e246fb8d811a8637cc372801709ae01fa015c007004a013c015823319a6379c6c28d471c22036401f8143030e1d043b69200805700e401d402181ba412c1e34007804a013c0fc8021000e00e41c4807b199d001e0108cd31bce36140908dcf1346080470a82f30dc61b946ee8e13002e051c20180068043085c0304007807e0364015873d0eee0554108925100c20adc01e8dcf000e008201ec2b701b208f41478dcf01be0b5c6a34025807a03f402780250712333c01c81f902a2021409b813b02ea06340c8819d1a2a014c048805b0b720d641a9804c80b7090402d8dcb1e921caa048c27b04a60d92042c01f004901ee6e58241008100f60128085003d00960fc804f1bce024470a8cd318c2054437186e503ba384c00b82090806025401e8d19031a36bc03d80971b9e08f404c802520b10266015814b10ca008204bc15101160b24460403d84120364015803d15ba095c3f78293047a1d5c6e787d30e7e17dc0a585ad08a102560fc805701233854630815102ea1b640cf408b864e0042042d0bd0021009670986bd1bce334c63082d70596373c012823d010a382a027ce091bd2335411f80390081006e027818b0035022600d8e14808b152c04d4039867e0222008c01100a200140068039012208bc022808b001a010c00280570ac20252045c033004e022c01a4095807202441178045001a010c008809500ad01161a98355008902460068011000a00e4048805706aa159c021809582be05b43c140918076009c01a800500660d44045c0ed008100e60028283007102264d780410a96153404d40879b5637a40be8d14801b003402e407980f2415419640838036007c70a407d856a04b203cc231212d0036002800d00a901ce00580408007000c9c140658006063a031c00301e501760018b5c80b7000c58a405580064a22029c0031fbd0146001872e809f000c1a5404d80062dc2024c003162d010e0018a6a8083000c4dc403b8006281201cc003143500d60018a408067000c542403180062e12017c003151100a60018ac68047000c583402181b22fc200fc0030a55006e001834c8027000c11540118142000e0018005135e150c0028003135e151404d40038052008c00181b70022294a001c003005e004c0514003805e00a4011800314c2006c50e80210052000c530801b143a281c260802f014603e415882b30a6229b4518841d0c922a1c05a8169003e2a0c05f83a2803f00a453686f5100e026453e83650c96076200dc029000629842608a6d0dea00bc36080050df20c2c1148345256a28c4543801f083a192414980b500ae006c0578a82805f00a400186f9005e298401880cf256900c6017802900f100be0028003006600142608259031616cc15693f8805300a40178031068a4ad4002800b0ba500c63888031006a00a401780050e22008c2a2808700434ad426086c10c8a01440298020806b1c4400180d2805f00a40028003005e00ce1178a5506864ad42a28a22805f002c2d980a5005300140118a47036e157c506912b01c627da011c0231fee1cb400285430061007e50e801f150d008e0118a69004600a401780030066153c5118b91282a0ccc5e88331042900ce0118034805f000c5ff8bcb1752305432486f704520ccc0818293183202cca0a81e706aa)) (q (ReplayFast.packedGroup 3 0x4400080050106023c2a680d1001626ec2a58a530006005453e4007800a01ac00380110012004c96f81670882003c2f38001000a0324041808f0d7a12fc2a680d105de070c0058a7d004a17a44248a83140e1fa433586d52105002e00580448027004400282ab005a003e0088001001b01cc0174009800e0044000800500f9001e008800500aa1bf40334005802200040284003852600e4808884b0d560024308919280030174001802700ae000c0138029242a19b400e802100020ddc0038fa50462108402a92ef00c6006c35d807500321bc41428263001e183437780050b3601ba001c00306ca0ddc00680050086) (ReplayFast.packedGroup 0 0x420044000800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29503 : (runProg 6 (evenMask 217) (s29503,get4 s29503 0) p29503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h80 h86 h91 h96 h109 h112 h120 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29503 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R (R Z5792 u109 109) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2707 124),(R (R Z7439 u16 16) u80 80),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4006 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z4896 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2020,Z6394,Z2020,Z2020⟩,⟨(R u57 Z2914 57),Z7643,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1400 32),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2212,(R Z6855 u64 64),Z2212,Z2212⟩,(R Z3180 u64 64)⟩,⟨⟨Z721,Z4730,Z721,Z721⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2423,(R (R Z7190 u16 16) u80 80),Z2423,Z2423⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R Z4839 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u117 Z1900 117),(R Z5837 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2741 117),(R (R Z7459 u16 16) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z258,(R (R Z4048 u14 14) u78 78),Z258,Z258⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z4977,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2047,Z6494,Z2047,Z2047⟩,⟨(R u121 Z2942 121),(R Z7677 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4382,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1484,Z5234,Z1484,Z1484⟩,⟨(R Z2241 u123 123),(R (R Z6943 u16 16) u80 80),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3257⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4752 u14 14) u78 78) u86 86),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5547 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7238,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R Z4857 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R (R Z7486 u16 16) u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z322,(R Z4146 u86 86),Z322,Z322⟩,⟨Z1308,(R Z5063 u86 86),Z1308,Z1308⟩,⟨(R u121 Z2112 121),Z6725,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2978 121),(R Z7795 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z546,(R Z4524 u109 109),Z546,Z546⟩,⟨Z1518,(R (R Z5294 u112 112) u120 120),Z1518,Z1518⟩,⟨Z2321,(R (R Z7068 u16 16) u80 80),Z2321,Z2321⟩,Z3355⟩,⟨⟨Z885,(R (R Z4770 u14 14) u78 78),Z885,Z885⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨Z2605,(R Z7342 u64 64),Z2605,Z2605⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3977 u14 14) u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R (R Z4875 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1995,(R (R Z6312 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u53 Z2820 53),(R Z7538 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R Z5129 u86 86),Z1336,Z1336⟩,⟨Z2171,(R (R Z6791 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3095 124)⟩,⟨⟨Z618,(R Z4628 u109 109),Z618,Z618⟩,⟨(R u32 Z1562 32),Z5371,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2405,(R Z7117 u64 64),Z2405,Z2405⟩,Z3417⟩,⟨⟨Z941,(R (R Z4790 u14 14) u78 78),Z941,Z941⟩,⟨Z1805,(R (R Z5725 u109 109) u112 112),Z1805,Z1805⟩,⟨(R Z2661 u123 123),(R (R Z7420 u16 16) u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z4814 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),(R (R Z7444 u16 16) u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1184 32),(R (R Z4903 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2024,Z6422,Z2024,Z2024⟩,⟨(R u57 Z2920 57),Z7654,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,(R Z4330 u91 91),Z440,Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5177 u86 86) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2217,(R Z6883 u64 64),Z2217,Z2217⟩,Z3206⟩,⟨⟨Z725,(R (R (R Z4736 u14 14) u78 78) u91 91),Z725,Z725⟩,⟨(R u32 Z1608 32),(R Z5501 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2446,(R (R Z7194 u16 16) u80 80),Z2446,Z2446⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z4843 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),(R Z5858 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),(R (R Z7465 u16 16) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4080,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),Z5011,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,Z6538,Z2056,Z2056⟩,⟨Z2946,Z7695,Z2946,Z2946⟩⟩,⟨⟨Z506,Z4398,Z506,Z506⟩,⟨Z1497,Z5259,Z1497,Z1497⟩,⟨Z2249,Z6965,Z2249,Z2249⟩,Z3261⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4757 u14 14) u78 78) u86 86),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5559 u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7291 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1100,Z1100⟩,⟨(R Z1972 u110 110),(R (R Z6174 u16 16) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2763 53),Z7502,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z329,(R Z4166 u86 86),Z329,Z329⟩,⟨Z1316,(R Z5072 u86 86),Z1316,Z1316⟩,⟨(R u121 Z2125 121),(R (R Z6749 u16 16) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2982 121),(R Z7817 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4546,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5309 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2353 46),(R (R Z7073 u16 16) u80 80),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3373⟩,⟨⟨Z899,(R (R Z4775 u14 14) u78 78),Z899,Z899⟩,⟨Z1763,(R Z5676 u120 120),Z1763,Z1763⟩,⟨Z2609,(R Z7387 u64 64),Z2609,Z2609⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3982 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1160,Z1160⟩,⟨Z2004,(R (R Z6322 u16 16) u80 80),Z2004,Z2004⟩,⟨(R u117 Z2844 117),Z7568,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1340,(R Z5137 u86 86),Z1340,Z1340⟩,⟨Z2182,Z6803,Z2182,Z2182⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R Z646 u78 78),(R Z4646 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1566,(R Z5404 u120 120),Z1566,Z1566⟩,⟨Z2409,Z7135,Z2409,Z2409⟩,Z3424⟩,⟨⟨Z950,(R (R Z4794 u14 14) u78 78),Z950,Z950⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨Z2667,(R (R Z7425 u16 16) u80 80),Z2667,Z2667⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R Z5812 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),(R (R Z7450 u16 16) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4030 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R (R Z4914 u86 86) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,Z6450,Z2028,Z2028⟩,⟨(R u57 Z2928 57),(R Z7659 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4342 u91 91) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1471,(R (R Z5188 u86 86) u120 120),Z1471,Z1471⟩,⟨Z2224,(R (R Z6917 u16 16) u80 80),Z2224,Z2224⟩,Z3211⟩,⟨⟨Z744,(R (R (R Z4743 u14 14) u78 78) u109 109),Z744,Z744⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5524 u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2450 u109 109) u112 112),(R (R Z7199 u16 16) u80 80),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4848 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1933 46),Z5990,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2751 117),(R (R Z7471 u16 16) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,(R Z4106 u120 120),Z303,Z303⟩,⟨(R u121 Z1279 121),(R (R Z5029 u109 109) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z6626 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2954 57),Z7707,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z518,Z4470,Z518,Z518⟩,⟨(R u32 Z1501 32),(R Z5270 u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2271 124),(R Z7000 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3317⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4761 u14 14) u78 78) u86 86) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z5568 u112 112) u120 120),Z1734,Z1734⟩,⟨Z2581,(R (R Z7298 u16 16) u80 80),Z2581,Z2581⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R (R Z4866 u14 14) u78 78),Z1132,Z1132⟩,⟨(R Z1976 u110 110),Z6226,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7509,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z334,Z4190,Z334,Z334⟩,⟨Z1322,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1322,Z1322⟩,⟨(R u46 Z2143 46),(R (R Z6782 u16 16) u80 80),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z580 68),Z4567,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1554 32),(R Z5333 u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2360 46),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3380⟩,⟨⟨Z914,(R (R (R Z4780 u14 14) u78 78) u120 120),Z914,Z914⟩,⟨Z1779,(R Z5686 u109 109),Z1779,Z1779⟩,⟨Z2623,(R (R Z7402 u16 16) u80 80),Z2623,Z2623⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3988 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1164,Z1164⟩,⟨Z2009,(R (R Z6340 u16 16) u80 80),Z2009,Z2009⟩,⟨(R u117 Z2848 117),Z7586,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R (R Z5149 u86 86) u109 109),Z1355,Z1355⟩,⟨Z2186,Z6821,Z2186,Z2186⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4670 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1571,(R Z5429 u91 91),Z1571,Z1571⟩,⟨Z2413,(R Z7151 u64 64),Z2413,Z2413⟩,Z3441⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4799 u14 14) u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5766 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,(R (R Z7429 u16 16) u80 80),Z2679,Z2679⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,(R (R Z5822 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R (R Z7454 u16 16) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4036 u14 14) u78 78) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4959 u91 91) u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2032,Z6471,Z2032,Z2032⟩,⟨(R u121 Z2934 121),(R Z7666 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4354 u91 91) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1476,(R Z5208 u91 91),Z1476,Z1476⟩,⟨(R Z2236 u123 123),(R (R Z6936 u16 16) u80 80),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R Z3235 u64 64)⟩,⟨⟨Z748,(R (R (R Z4747 u14 14) u78 78) u120 120),Z748,Z748⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5535 u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2459,Z7220,Z2459,Z2459⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z4852 u14 14) u78 78) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u46 Z1942 46),Z6077,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2755 53),(R (R Z7477 u16 16) u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z315,(R Z4126 u86 86),Z315,Z315⟩,⟨Z1299,(R Z5040 u112 112),Z1299,Z1299⟩,⟨Z2083,(R Z6670 u64 64),Z2083,Z2083⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7770,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z541,(R Z4498 u120 120),Z541,Z541⟩,⟨Z1509,(R Z5281 u120 120),Z1509,Z1509⟩,⟨(R u124 Z2284 124),(R Z7035 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3341⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5582 u120 120),Z1744,Z1744⟩,⟨Z2598,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2598,Z2598⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1143,(R (R Z4870 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1984,(R (R Z6302 u16 16) u80 80),Z1984,Z1984⟩,⟨(R u53 Z2810 53),Z7520,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4214,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1329,(R (R Z5108 u86 86) u112 112),Z1329,Z1329⟩,⟨Z2151,(R (R Z6786 u16 16) u80 80),Z2151,Z2151⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z592 68),(R Z4594 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1558 32),(R Z5356 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2401,Z7108,Z2401,Z2401⟩,Z3386⟩,⟨⟨Z926,(R (R Z4785 u14 14) u78 78),Z926,Z926⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨Z2645,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2645,Z2645⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z3994 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1175,Z1175⟩,⟨Z2013,Z6354,Z2013,Z2013⟩,⟨Z2882,Z7637,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z421 65),Z4292,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z5156 u86 86),Z1367,Z1367⟩,⟨Z2196,Z6833,Z2196,Z2196⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z717,(R Z4694 u120 120),Z717,Z717⟩,⟨Z1595,(R Z5448 u91 91),Z1595,Z1595⟩,⟨Z2417,Z7185,Z2417,Z2417⟩,Z3491⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5775 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2694 124),(R (R Z7434 u16 16) u80 80),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z5794 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2715 u120 120),(R (R Z7441 u16 16) u80 80),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4008 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R (R Z4897 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2021,(R Z6398 u64 64),Z2021,Z2021⟩,⟨(R u57 Z2916 57),Z7649,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4310,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),(R (R Z5170 u86 86) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2213,(R Z6862 u64 64),Z2213,Z2213⟩,Z3197⟩,⟨⟨Z722,(R (R (R Z4733 u14 14) u78 78) u86 86),Z722,Z722⟩,⟨(R Z1603 u96 96),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2425,(R (R Z7191 u16 16) u80 80),Z2425,Z2425⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4840 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R (R Z5848 u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4054,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1235,Z4978,Z1235,Z1235⟩,⟨Z2050,Z6502,Z2050,Z2050⟩,⟨(R u121 Z2943 121),(R Z7686 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,Z4386,Z493,Z493⟩,⟨Z1485,Z5247,Z1485,Z1485⟩,⟨Z2242,(R (R Z6944 u16 16) u80 80),Z2242,Z2242⟩,(R Z3258 u123 123)⟩,⟨⟨(R Z753 u80 80),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1694 65),Z5550,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7248,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1097,(R (R Z4858 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R u53 Z2760 53),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z323,(R Z4150 u86 86),Z323,Z323⟩,⟨Z1310,(R (R Z5065 u86 86) u109 109),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2979 121),Z7805,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4526 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1533,(R Z5296 u112 112),Z1533,Z1533⟩,⟨(R u46 Z2349 46),(R (R Z7070 u16 16) u80 80),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3357⟩,⟨⟨Z887,(R (R Z4772 u14 14) u78 78),Z887,Z887⟩,⟨Z1760,(R Z5665 u112 112),Z1760,Z1760⟩,⟨Z2606,Z7344,Z2606,Z2606⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1156,Z1156⟩,⟨Z1998,(R (R Z6314 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z7540,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4252,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z5130 u86 86) u109 109),Z1337,Z1337⟩,⟨Z2176,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2176,Z2176⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z621 u14 14),(R Z4630 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1563 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2406,Z7120,Z2406,Z2406⟩,Z3418⟩,⟨⟨Z942,(R (R (R Z4791 u14 14) u78 78) u109 109),Z942,Z942⟩,⟨Z1808,(R Z5731 u109 109),Z1808,Z1808⟩,⟨(R Z2663 u123 123),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4815 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5801 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),(R (R Z7445 u16 16) u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,(R Z4904 u86 86),Z1186,Z1186⟩,⟨Z2025,Z6425,Z2025,Z2025⟩,⟨(R u57 Z2921 57),Z7655,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4332 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,(R Z5182 u86 86),Z1447,Z1447⟩,⟨Z2219,(R (R Z6886 u16 16) u80 80),Z2219,Z2219⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z728 u16 16),(R (R Z4737 u14 14) u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 Z1611 32),(R (R Z5504 u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2447,(R (R Z7195 u16 16) u80 80),Z2447,Z2447⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z4844 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R (R Z5970 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R (R Z7466 u16 16) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z281,(R Z4090 u109 109),Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5021 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,Z6546,Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R Z7696 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨Z1498,(R Z5260 u109 109),Z1498,Z1498⟩,⟨Z2264,Z6971,Z2264,Z2264⟩,(R Z3263 u123 123)⟩,⟨⟨Z811,(R (R (R Z4758 u14 14) u78 78) u86 86),Z811,Z811⟩,⟨Z1706,(R (R Z5562 u109 109) u120 120),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7295 u16 16) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R (R Z4862 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1973,Z6178,Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z7503,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4170 u86 86),Z330,Z330⟩,⟨Z1317,(R Z5074 u86 86),Z1317,Z1317⟩,⟨(R Z2131 u109 109),(R (R Z6779 u16 16) u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3010 57),(R Z7822 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4558 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5323 u91 91) u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2354 46),(R (R Z7076 u16 16) u80 80),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3375⟩,⟨⟨Z905,(R (R (R Z4776 u14 14) u78 78) u109 109),Z905,Z905⟩,⟨Z1764,(R (R Z5680 u109 109) u112 112),Z1764,Z1764⟩,⟨Z2610,(R (R Z7399 u16 16) u80 80),Z2610,Z2610⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3984 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1161,Z1161⟩,⟨Z2005,(R (R Z6326 u16 16) u80 80),Z2005,Z2005⟩,⟨(R u117 Z2845 117),Z7572,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4270,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1346,(R (R Z5140 u86 86) u109 109),Z1346,Z1346⟩,⟨(R Z2183 u110 110),(R Z6805 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u124 (R Z3100 u123 123) 124)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4650 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1567,(R Z5419 u91 91),Z1567,Z1567⟩,⟨Z2410,(R Z7136 u64 64),Z2410,Z2410⟩,Z3425⟩,⟨⟨Z956,(R (R (R Z4795 u14 14) u78 78) u120 120),Z956,Z956⟩,⟨Z1816,(R Z5757 u120 120),Z1816,Z1816⟩,⟨Z2669,(R (R Z7426 u16 16) u80 80),Z2669,Z2669⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z5816,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R (R Z7451 u16 16) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,(R (R Z4032 u14 14) u78 78),Z225,Z225⟩,⟨(R u32 Z1197 32),(R Z4919 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2029,Z6454,Z2029,Z2029⟩,⟨(R u57 Z2929 57),Z7660,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z470,(R (R Z4344 u91 91) u112 112),Z470,Z470⟩,⟨Z1473,(R (R Z5189 u86 86) u120 120),Z1473,Z1473⟩,⟨Z2226,(R (R Z6933 u16 16) u80 80),Z2226,Z2226⟩,(R Z3232 u64 64)⟩,⟨⟨Z745,(R (R (R Z4744 u14 14) u78 78) u112 112),Z745,Z745⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5525 u112 112),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R Z2451 u109 109) u112 112),(R (R Z7200 u16 16) u80 80),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4849 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1935 46),(R (R Z6042 u16 16) u80 80),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2752 117),(R (R Z7472 u16 16) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z304,Z4114,Z304,Z304⟩,⟨(R u121 Z1280 121),(R Z5035 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6646,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2955 57),Z7710,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z526,(R Z4482 u109 109),Z526,Z526⟩,⟨(R u32 Z1502 32),(R Z5273 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2276 124),(R Z7008 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3331⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5570 u112 112),Z1735,Z1735⟩,⟨Z2582,(R (R Z7301 u16 16) u80 80),Z2582,Z2582⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3882,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,(R (R Z4867 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1977,(R (R Z6234 u16 16) u80 80),Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z7510,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4194 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R (R Z5100 u86 86) u91 91),Z1325,Z1325⟩,⟨Z2145,(R (R Z6783 u16 16) u80 80),Z2145,Z2145⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z581 68),(R Z4574 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),(R Z5336 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2362 46),Z7083,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3382⟩,⟨⟨(R Z915 u86 86),(R (R Z4782 u14 14) u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1782,(R Z5687 u112 112),Z1782,Z1782⟩,⟨Z2634,(R (R Z7405 u16 16) u80 80),Z2634,Z2634⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1165,Z1165⟩,⟨Z2010,(R (R Z6342 u16 16) u80 80),Z2010,Z2010⟩,⟨Z2878,(R Z7622 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4282 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5150 u86 86) u112 112),Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z6823,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z651 u109 109),(R Z4678 u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1572,(R Z5430 u91 91),Z1572,Z1572⟩,⟨Z2414,(R Z7162 u64 64),Z2414,Z2414⟩,Z3465⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5767 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2690 u60 60),(R (R Z7431 u16 16) u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),(R Z5823 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),(R (R Z7455 u16 16) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,(R (R Z4042 u14 14) u78 78),Z251,Z251⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4961 u91 91),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2033,Z6482,Z2033,Z2033⟩,⟨(R u121 Z2939 121),Z7667,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4362 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1478,(R (R Z5218 u91 91) u120 120),Z1478,Z1478⟩,⟨(R Z2238 u123 123),(R (R Z6937 u16 16) u80 80),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3237⟩,⟨⟨Z749,(R (R Z4749 u14 14) u78 78),Z749,Z749⟩,⟨Z1659,(R Z5538 u120 120),Z1659,Z1659⟩,⟨(R u46 Z2465 46),Z7228,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1087,(R (R Z4853 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1951,Z6094,Z1951,Z1951⟩,⟨(R u53 Z2756 53),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z316,(R (R Z4130 u86 86) u91 91),Z316,Z316⟩,⟨Z1300,(R Z5041 u112 112),Z1300,Z1300⟩,⟨(R u57 Z2086 57),Z6702,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7786 u64 64),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4506,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1511 32),(R (R Z5285 u109 109) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2290 u112 112),(R (R Z7038 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3351⟩,⟨⟨Z859,(R (R (R Z4767 u14 14) u78 78) u86 86),Z859,Z859⟩,⟨Z1746,Z5586,Z1746,Z1746⟩,⟨Z2600,Z7332,Z2600,Z2600⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,(R (R Z4871 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1986,(R (R Z6304 u16 16) u80 80),Z1986,Z1986⟩,⟨(R u53 Z2817 53),Z7528,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4226 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,(R Z5113 u86 86),Z1331,Z1331⟩,⟨(R u46 Z2154 46),(R (R Z6787 u16 16) u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u124 Z3092 124)⟩,⟨⟨Z599,(R Z4606 u120 120),Z599,Z599⟩,⟨(R u32 Z1559 32),(R Z5359 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2402,Z7111,Z2402,Z2402⟩,Z3412⟩,⟨⟨Z935,(R (R Z4787 u14 14) u78 78),Z935,Z935⟩,⟨Z1797,(R Z5717 u109 109),Z1797,Z1797⟩,⟨Z2649,(R (R Z7411 u16 16) u80 80),Z2649,Z2649⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z3996 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z4892 u14 14) u78 78),Z1176,Z1176⟩,⟨Z2014,Z6358,Z2014,Z2014⟩,⟨(R Z2883 u64 64),Z7640,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5157 u86 86) u109 109),Z1394,Z1394⟩,⟨Z2198,Z6845,Z2198,Z2198⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z718,Z4702,Z718,Z718⟩,⟨Z1599,(R (R Z5469 u91 91) u120 120),Z1599,Z1599⟩,⟨Z2418,(R Z7187 u64 64),Z2418,Z2418⟩,Z3493⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5779 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2700 124),(R (R Z7435 u16 16) u80 80),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5795 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R (R Z7442 u16 16) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4010 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1181,Z1181⟩,⟨Z2022,Z6406,Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R Z7651 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4314 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1435 124),(R (R Z5171 u86 86) u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2215,Z6871,Z2215,Z2215⟩,Z3199⟩,⟨⟨Z723,(R (R Z4734 u14 14) u78 78),Z723,Z723⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5492 u91 91) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2444,(R (R Z7192 u16 16) u80 80),Z2444,Z2444⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z5853 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R (R Z7461 u16 16) u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4058,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1239 57),(R Z5004 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z7688,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z500,(R Z4390 u109 109),Z500,Z500⟩,⟨Z1495,(R Z5251 u112 112),Z1495,Z1495⟩,⟨Z2243,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2243,Z2243⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4754 u14 14) u78 78) u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5551 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z4859 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1969,Z6130,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z327,(R (R Z4158 u86 86) u109 109),Z327,Z327⟩,⟨Z1313,(R (R Z5066 u86 86) u112 112),Z1313,Z1313⟩,⟨(R u121 Z2119 121),Z6736,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2980 121),(R Z7807 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4530,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5297 u112 112),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2350 46),(R (R Z7071 u16 16) u80 80),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3359⟩,⟨⟨Z888,(R (R Z4773 u14 14) u78 78),Z888,Z888⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨Z2607,Z7353,Z2607,Z2607⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z3979 u14 14) u78 78) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1157,Z1157⟩,⟨Z2000,(R (R Z6316 u16 16) u80 80),Z2000,Z2000⟩,⟨(R u53 Z2822 53),Z7543,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R (R Z5131 u86 86) u112 112),Z1338,Z1338⟩,⟨Z2177,Z6794,Z2177,Z2177⟩,(R u124 Z3097 124)⟩,⟨⟨Z637,(R (R Z4634 u109 109) u120 120),Z637,Z637⟩,⟨Z1564,(R (R Z5399 u112 112) u120 120),Z1564,Z1564⟩,⟨Z2407,Z7123,Z2407,Z2407⟩,Z3420⟩,⟨⟨Z944,(R (R (R Z4792 u14 14) u78 78) u112 112),Z944,Z944⟩,⟨Z1813,(R Z5732 u112 112),Z1813,Z1813⟩,⟨(R Z2665 u123 123),(R (R Z7423 u16 16) u80 80),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R Z4816 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z5802,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R (R Z7447 u16 16) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R Z4907 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,Z6442,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7657,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4334 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1469,(R (R Z5183 u86 86) u120 120),Z1469,Z1469⟩,⟨Z2220,Z6889,Z2220,Z2220⟩,(R Z3208 u110 110)⟩,⟨⟨Z742,(R (R Z4739 u14 14) u78 78),Z742,Z742⟩,⟨(R u32 Z1617 32),Z5521,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7196 u16 16) u80 80),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1928,Z5982,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z301,(R Z4092 u109 109),Z301,Z301⟩,⟨(R u121 Z1270 121),(R Z5022 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6562,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z7704 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z514,(R Z4406 u120 120),Z514,Z514⟩,⟨Z1499,(R Z5261 u112 112),Z1499,Z1499⟩,⟨(R Z2266 u60 60),Z6972,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5564 u109 109),Z1712,Z1712⟩,⟨Z2560,(R (R Z7296 u16 16) u80 80),Z2560,Z2560⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z4863 u14 14) u78 78),Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z6182,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),Z7504,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,(R (R Z4174 u86 86) u120 120),Z332,Z332⟩,⟨Z1319,(R (R Z5084 u86 86) u120 120),Z1319,Z1319⟩,⟨Z2136,(R (R Z6780 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u57 Z3011 57),(R Z7831 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4562 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5328,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u46 Z2356 46),(R (R Z7079 u16 16) u80 80),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3376⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4777 u14 14) u78 78) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1765,(R (R Z5683 u109 109) u120 120),Z1765,Z1765⟩,⟨Z2611,(R (R Z7400 u16 16) u80 80),Z2611,Z2611⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3985 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1162,Z1162⟩,⟨Z2007,(R (R Z6330 u16 16) u80 80),Z2007,Z2007⟩,⟨(R u117 Z2846 117),Z7576,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,Z4274,Z387,Z387⟩,⟨Z1347,(R (R Z5141 u86 86) u112 112),Z1347,Z1347⟩,⟨(R Z2184 u110 110),Z6812,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u124 (R Z3101 u123 123) 124)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4654 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1568,(R (R Z5423 u91 91) u109 109),Z1568,Z1568⟩,⟨Z2411,Z7139,Z2411,Z2411⟩,Z3427⟩,⟨⟨(R Z964 u91 91),(R (R Z4797 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,(R (R Z5761 u109 109) u112 112),Z1817,Z1817⟩,⟨Z2670,(R (R Z7427 u16 16) u80 80),Z2670,Z2670⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,(R (R (R Z4033 u14 14) u78 78) u120 120),Z228,Z228⟩,⟨(R u32 Z1202 32),(R Z4922 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,Z6458,Z2030,Z2030⟩,⟨(R u121 Z2932 121),Z7661,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z476,(R Z4346 u91 91),Z476,Z476⟩,⟨Z1474,(R Z5192 u86 86),Z1474,Z1474⟩,⟨Z2230,(R (R Z6934 u16 16) u80 80),Z2230,Z2230⟩,(R Z3233 u64 64)⟩,⟨⟨Z746,(R (R Z4745 u14 14) u78 78),Z746,Z746⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5528 u120 120),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u46 Z2455 46),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨Z2753,(R (R Z7474 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z310,(R Z4122 u86 86),Z310,Z310⟩,⟨(R Z1282 u91 91),(R Z5036 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6650 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R Z7722 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z532,(R Z4486 u112 112),Z532,Z532⟩,⟨(R u32 Z1504 32),Z5275,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2278 124),(R Z7021 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3337⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R Z5573 u120 120),Z1738,Z1738⟩,⟨Z2583,(R (R Z7304 u16 16) u80 80),Z2583,Z2583⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3883,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1135,Z1135⟩,⟨Z1978,(R (R Z6294 u16 16) u80 80),Z1978,Z1978⟩,⟨(R u53 Z2808 53),(R Z7511 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,(R Z5103 u86 86),Z1326,Z1326⟩,⟨(R u46 Z2147 46),(R (R Z6784 u16 16) u80 80),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z586 68),Z4582,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1556 32),Z5339,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2365 46),Z7084,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3384⟩,⟨⟨(R Z916 u86 86),(R (R Z4783 u14 14) u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1787,(R Z5691 u112 112),Z1787,Z1787⟩,⟨Z2635,(R (R Z7408 u16 16) u80 80),Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1169,Z1169⟩,⟨Z2011,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2011,Z2011⟩,⟨(R Z2880 u64 64),Z7633,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,(R (R Z5153 u86 86) u120 120),Z1363,Z1363⟩,⟨(R Z2188 u110 110),Z6826,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z705,Z4686,Z705,Z705⟩,⟨Z1593,(R Z5444 u91 91),Z1593,Z1593⟩,⟨Z2415,(R Z7172 u64 64),Z2415,Z2415⟩,Z3488⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5772 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2691 u60 60),(R (R Z7432 u16 16) u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R (R Z5824 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R (R Z7456 u16 16) u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4044 u14 14) u78 78),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4971 u109 109),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2038,Z6486,Z2038,Z2038⟩,⟨(R u121 Z2940 121),Z7671,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z490,(R Z4364 u91 91),Z490,Z490⟩,⟨Z1479,(R Z5220 u91 91),Z1479,Z1479⟩,⟨(R Z2239 u123 123),(R (R Z6940 u16 16) u80 80),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3245⟩,⟨⟨Z750,(R (R Z4750 u14 14) u78 78),Z750,Z750⟩,⟨(R u1 Z1663 1),Z5540,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7232,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z4854 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1954,(R (R Z6110 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R (R Z7480 u16 16) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,(R Z4134 u86 86),Z317,Z317⟩,⟨Z1302,(R Z5057 u86 86),Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R Z6710 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7788,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4510,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1513 32),(R (R Z5288 u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2299 46),(R (R Z7053 u16 16) u80 80),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3352⟩,⟨⟨Z864,(R (R Z4768 u14 14) u78 78),Z864,Z864⟩,⟨Z1749,Z5657,Z1749,Z1749⟩,⟨Z2601,Z7333,Z2601,Z2601⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3974 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1151,Z1151⟩,⟨Z1990,(R (R Z6306 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z7529,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4238 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1334,(R Z5114 u86 86),Z1334,Z1334⟩,⟨Z2164,(R (R Z6788 u16 16) u80 80),Z2164,Z2164⟩,(R u124 Z3093 124)⟩,⟨⟨Z612,(R (R Z4622 u109 109) u112 112),Z612,Z612⟩,⟨(R u32 Z1560 32),(R Z5366 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2403,Z7112,Z2403,Z2403⟩,Z3413⟩,⟨⟨Z938,(R (R Z4788 u14 14) u78 78),Z938,Z938⟩,⟨Z1802,(R Z5718 u112 112),Z1802,Z1802⟩,⟨Z2658,(R (R Z7413 u16 16) u80 80),Z2658,Z2658⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4002 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R (R Z4893 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2016,Z6362,Z2016,Z2016⟩,⟨(R Z2884 u64 64),Z7641,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4296,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R (R (R Z5165 u86 86) u109 109) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2207,(R Z6847 u64 64),Z2207,Z2207⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z719,(R Z4714 u120 120),Z719,Z719⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5476 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2420,(R (R Z7188 u16 16) u80 80),Z2420,Z2420⟩,Z3495⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z5784 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2701 124),(R (R Z7436 u16 16) u80 80),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5797 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1182,Z1182⟩,⟨Z2023,Z6418,Z2023,Z2023⟩,⟨(R u57 Z2918 57),Z7652,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,(R Z4322 u91 91),Z436,Z436⟩,⟨(R u124 Z1436 124),(R (R Z5176 u86 86) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2216,(R Z6873 u64 64),Z2216,Z2216⟩,(R Z3205 u110 110)⟩,⟨⟨Z724,(R (R Z4735 u14 14) u78 78),Z724,Z724⟩,⟨(R u32 Z1607 32),(R (R Z5495 u91 91) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2445,(R (R Z7193 u16 16) u80 80),Z2445,Z2445⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z5855,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R (R Z7462 u16 16) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4074,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R Z5005 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z6526,Z2053,Z2053⟩,⟨(R (R u121 Z2945 121) u123 123),Z7694,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z503,(R Z4394 u112 112),Z503,Z503⟩,⟨Z1496,(R Z5254 u120 120),Z1496,Z1496⟩,⟨Z2247,Z6956,Z2247,Z2247⟩,(R Z3260 u123 123)⟩,⟨⟨(R Z755 u80 80),(R (R (R Z4756 u14 14) u78 78) u86 86),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1099,Z1099⟩,⟨(R Z1971 u110 110),Z6162,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2762 53),Z7501,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z328,(R (R Z4162 u86 86) u112 112),Z328,Z328⟩,⟨Z1315,(R Z5071 u86 86),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z6742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z7816 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4538 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5308 u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u46 Z2351 46),(R (R Z7072 u16 16) u80 80),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3372⟩,⟨⟨Z890,(R (R Z4774 u14 14) u78 78),Z890,Z890⟩,⟨Z1762,(R Z5672 u109 109),Z1762,Z1762⟩,⟨Z2608,(R Z7361 u64 64),Z2608,Z2608⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1158,Z1158⟩,⟨Z2001,(R (R Z6318 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u117 Z2843 117),Z7567,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4256 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R (R Z5134 u86 86) u120 120),Z1339,Z1339⟩,⟨Z2178,Z6800,Z2178,Z2178⟩,(R u124 Z3098 124)⟩,⟨⟨Z639,(R Z4642 u109 109),Z639,Z639⟩,⟨Z1565,(R Z5401 u112 112),Z1565,Z1565⟩,⟨Z2408,Z7126,Z2408,Z2408⟩,Z3422⟩,⟨⟨Z947,(R (R Z4793 u14 14) u78 78),Z947,Z947⟩,⟨Z1814,(R Z5737 u112 112),Z1814,Z1814⟩,⟨Z2666,(R (R Z7424 u16 16) u80 80),Z2666,Z2666⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5803 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R (R Z7448 u16 16) u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4026 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),(R Z4909 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,(R Z6446 u64 64),Z2027,Z2027⟩,⟨(R u57 Z2927 57),Z7658,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,(R (R Z4338 u91 91) u109 109),Z464,Z464⟩,⟨Z1470,(R Z5185 u86 86),Z1470,Z1470⟩,⟨Z2222,(R (R Z6902 u16 16) u80 80),Z2222,Z2222⟩,(R Z3209 u110 110)⟩,⟨⟨Z743,(R (R Z4741 u14 14) u78 78),Z743,Z743⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5522,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7197 u16 16) u80 80),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3831,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u117 Z2749 117),(R (R Z7468 u16 16) u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z302,(R Z4094 u112 112),Z302,Z302⟩,⟨(R u121 Z1271 121),Z5028,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),Z6594,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2953 57),Z7706,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z515,Z4414,Z515,Z515⟩,⟨Z1500,(R Z5269 u109 109),Z1500,Z1500⟩,⟨(R Z2268 u60 60),Z6976,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4760 u14 14) u78 78) u86 86) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5565 u109 109),Z1729,Z1729⟩,⟨Z2576,(R (R Z7297 u16 16) u80 80),Z2576,Z2576⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1130,Z1130⟩,⟨(R Z1975 u110 110),Z6206,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2787 117),Z7506,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z333,(R Z4182 u86 86),Z333,Z333⟩,⟨Z1320,(R (R Z5090 u86 86) u91 91),Z1320,Z1320⟩,⟨(R u46 Z2141 46),(R (R Z6781 u16 16) u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3012 57),(R Z7841 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4566,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,(R Z5332 u109 109),Z1553,Z1553⟩,⟨(R u46 Z2359 46),(R (R Z7080 u16 16) u80 80),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3378⟩,⟨⟨(R Z913 u86 86),(R (R Z4778 u14 14) u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1773,(R Z5685 u109 109),Z1773,Z1773⟩,⟨Z2613,(R (R Z7401 u16 16) u80 80),Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z3986 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨Z2008,(R (R Z6338 u16 16) u80 80),Z2008,Z2008⟩,⟨(R u117 Z2847 117),Z7578,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4275,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5148 u86 86),Z1349,Z1349⟩,⟨(R Z2185 u110 110),Z6820,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4658 u112 112) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1569,(R (R Z5424 u91 91) u112 112),Z1569,Z1569⟩,⟨Z2412,Z7146,Z2412,Z2412⟩,Z3428⟩,⟨⟨Z966,(R (R Z4798 u14 14) u78 78),Z966,Z966⟩,⟨Z1818,(R (R Z5764 u109 109) u120 120),Z1818,Z1818⟩,⟨Z2678,(R (R Z7428 u16 16) u80 80),Z2678,Z2678⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R (R Z5821 u109 109) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R (R Z7453 u16 16) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4034 u14 14) u78 78) u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1229 u86 86) u96 96),Z4936,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2031,Z6469,Z2031,Z2031⟩,⟨(R u121 Z2933 121),Z7665,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z482,(R Z4350 u91 91),Z482,Z482⟩,⟨Z1475,Z5206,Z1475,Z1475⟩,⟨Z2233,(R (R Z6935 u16 16) u80 80),Z2233,Z2233⟩,(R Z3234 u64 64)⟩,⟨⟨Z747,(R (R Z4746 u14 14) u78 78),Z747,Z747⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5531,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u46 Z2456 46),Z7212,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1939 46),Z6074,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2754 53),(R (R Z7476 u16 16) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z311,(R Z4124 u86 86),Z311,Z311⟩,⟨Z1288,(R Z5037 u112 112),Z1288,Z1288⟩,⟨(R (R Z2082 u112 112) u120 120),Z6662,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7734,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z540 u91 91),Z4490,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1507,(R Z5277 u109 109),Z1507,Z1507⟩,⟨(R u124 Z2282 124),(R Z7026 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3339⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4764 u14 14) u78 78) u86 86) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5576,Z1743,Z1743⟩,⟨Z2585,(R (R Z7305 u16 16) u80 80),Z2585,Z2585⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1137,Z1137⟩,⟨Z1982,(R (R Z6298 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u53 Z2809 53),Z7514,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4210,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R (R Z5107 u86 86) u109 109),Z1328,Z1328⟩,⟨(R u46 Z2149 46),(R (R Z6785 u16 16) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z587 68),(R Z4590 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),Z5352,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z7092,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3385⟩,⟨⟨Z917,(R (R (R Z4784 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨Z1788,(R Z5692 u112 112),Z1788,Z1788⟩,⟨Z2639,(R (R Z7409 u16 16) u80 80),Z2639,Z2639⟩,Z3651⟩⟩,⟨⟨⟨Z175,(R (R (R Z3992 u14 14) u78 78) u91 91),Z175,Z175⟩,⟨Z1172,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1172,Z1172⟩,⟨Z2012,Z6350,Z2012,Z2012⟩,⟨(R Z2881 u64 64),Z7634,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4290,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1364,(R Z5155 u86 86),Z1364,Z1364⟩,⟨Z2189,(R Z6828 u64 64),Z2189,Z2189⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z716,Z4690,Z716,Z716⟩,⟨Z1594,(R (R Z5446 u91 91) u109 109),Z1594,Z1594⟩,⟨Z2416,(R (R Z7173 u16 16) u80 80),Z2416,Z2416⟩,Z3489⟩,⟨⟨Z970,(R (R (R Z4803 u14 14) u78 78) u91 91),Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z5773 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2692 u60 60),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),(R (R Z5833 u109 109) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R (R Z7458 u16 16) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4046 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4972 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2044,(R Z6490 u64 64),Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z7675,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4374,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1481,(R Z5221 u91 91),Z1481,Z1481⟩,⟨(R Z2240 u123 123),(R (R Z6941 u16 16) u80 80),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3247⟩,⟨⟨Z751,(R (R (R Z4751 u14 14) u78 78) u86 86),Z751,Z751⟩,⟨(R u65 Z1689 65),(R Z5543 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z7237 u64 64),Z2507,Z2507⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1090,Z1090⟩,⟨Z1962,Z6114,Z1962,Z1962⟩,⟨(R u53 Z2758 53),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z321,(R Z4142 u86 86),Z321,Z321⟩,⟨Z1305,(R Z5061 u86 86),Z1305,Z1305⟩,⟨(R u57 Z2095 57),(R (R Z6716 u16 16) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z7789,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4522 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1515 32),(R Z5290 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z2304 46),Z7056,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3353⟩,⟨⟨Z882,(R (R (R Z4769 u14 14) u78 78) u91 91),Z882,Z882⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨Z2602,Z7334,Z2602,Z2602⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z3976 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R (R Z4874 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1992,(R (R Z6310 u16 16) u80 80),Z1992,Z1992⟩,⟨(R u53 Z2819 53),(R Z7530 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4246,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,(R Z5128 u86 86),Z1335,Z1335⟩,⟨Z2166,(R (R Z6790 u16 16) u80 80),Z2166,Z2166⟩,(R u124 Z3094 124)⟩,⟨⟨Z615,(R Z4626 u109 109),Z615,Z615⟩,⟨(R u32 Z1561 32),(R Z5369 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2404,Z7115,Z2404,Z2404⟩,Z3415⟩,⟨⟨Z940,(R (R Z4789 u14 14) u78 78),Z940,Z940⟩,⟨Z1803,Z5724,Z1803,Z1803⟩,⟨(R Z2660 u123 123),(R (R Z7414 u16 16) u80 80),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4004 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1178,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1178,Z1178⟩,⟨Z2018,Z6374,Z2018,Z2018⟩,⟨(R Z2885 u64 64),(R Z7642 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1399 32),(R (R Z5167 u86 86) u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,Z3158⟩,⟨⟨Z720,(R Z4718 u120 120),Z720,Z720⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5477 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2421,(R (R Z7189 u16 16) u80 80),Z2421,Z2421⟩,Z3498⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),(R (R Z5789 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2706 124),(R (R Z7438 u16 16) u80 80),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29503 ok29503)
