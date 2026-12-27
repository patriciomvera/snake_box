import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s10989 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 113263322349706) (lf 1144001175831429150) (lf 91270471270436)) (node (lf 5435957261) (lf 130857387475110) (lf 963883575726948380) (lf 5435957261)) (node (lf 34636696870927) (lf 8523800679) (lf 113258019799092) (lf 34636696870927)) (node (lf 4228325399) (lf 3490135) (lf 7305631307199385174030) (lf 4228325399))) (node (node (lf 1155205) (lf 16174948497) (lf 6711508997) (lf 1507384)) (node (lf 10403111059) (lf 1958125) (lf 126452159528988) (lf 10403111059)) (node (lf 10805829777) (lf 210015244697710) (lf 117654455763020) (lf 10805829777)) (node (lf 1040447) (lf 3506535) (lf 96766955749396) (lf 1040447))) (node (node (lf 1384583) (lf 12691760790363645214744) (lf 126452763689062) (lf 1384583)) (node (lf 5972893719) (lf 7449927759) (lf 86869740716062) (lf 5972893719)) (node (lf 7046832169) (lf 3260687) (lf 8322318420) (lf 7046832169)) (node (lf 13356277955) (lf 3441021) (lf 101165136543766) (lf 13356277955))) (node (node (lf 13624254603) (lf 139652339712158) (lf 95665833492508) (lf 13624254603)) (node (lf 2080595979) (lf 13577312605488510795824) (lf 1035914784036143134) (lf 2080595979)) (node (lf 855780697969049742) (lf 3473719) (lf 1146892) (lf 855780697969049742)) (node (lf 7047028807) (lf 131948911755269) (lf 1261594) (lf 7047028807)))) (node (node (node (lf 1138823) (lf 12322920481182758551622) (lf 95666437914670) (lf 101166076067876)) (node (lf 11879456911) (lf 62129454227529) (lf 1144027563506122780) (lf 11879456911)) (node (lf 10551816850382935736334) (lf 974951) (lf 117656066375732) (lf 10551816850382935736334)) (node (lf 11437512784544570687510) (lf 3359067) (lf 96766553096206) (lf 11437512784544570687510))) (node (node (lf 122887) (lf 712787) (lf 8926494796) (lf 108864805060676)) (node (lf 83572884127876) (lf 7584194661) (lf 139646433460252) (lf 83572884127876)) (node (lf 10773348921001831055364) (lf 1720444884563640382) (lf 139646433263692) (lf 10773348921001831055364)) (node (lf 4228243487) (lf 3285391) (lf 5903651740395191353366) (lf 4228243487))) (node (node (lf 1384581) (lf 1777817) (lf 86866519113756) (lf 1384581)) (node (lf 5973155865) (lf 7449731119) (lf 8855364983772758523934) (lf 5973155865)) (node (lf 15637749927) (lf 3326231) (lf 8855473100950141190230) (lf 15637749927)) (node (lf 13222035588) (lf 3359103) (lf 108861718052886) (lf 13222035588))) (node (node (lf 79174300680324) (lf 14497218720) (lf 117653515960348) (lf 79174300680324)) (node (lf 15944730714125) (lf 132507057856721) (lf 95663149383726) (lf 15944730714125)) (node (lf 1071961176664227982) (lf 3473729) (lf 7010438366023221690382) (lf 1071961176664227982)) (node (lf 7047094345) (lf 9060712476) (lf 101165807632416) (lf 7047094345)))) (node (node (node (lf 1597579) (lf 14027448519) (lf 1144009971790233646) (lf 101166210285606)) (node (lf 11879587985) (lf 16175145129) (lf 8322187292) (lf 11879587985)) (node (lf 10671579279) (lf 15638143161) (lf 963883575726948428) (lf 10671579279)) (node (lf 466997) (lf 3490139) (lf 104463134605326) (lf 466997))) (node (node (lf 1171591) (lf 1531270608053633044) (lf 8926494804) (lf 1605700)) (node (lf 84023517438318590189256710) (lf 7315693645) (lf 783713204902936606) (lf 84023517438318590189256710)) (node (lf 88859811084653856798556166) (lf 3416479) (lf 113258019848270) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 3391859) (lf 84672461881366) (lf 17114325167))) (node (node (lf 1646737) (lf 190221015138330) (lf 1080950779503951900) (lf 1646737)) (node (lf 14563877015) (lf 16175194287) (lf 1080950779504394270) (lf 14563877015)) (node (lf 1450125) (lf 3178789) (lf 139646433460324) (lf 1450125)) (node (lf 56630687948871) (lf 3473791) (lf 7010483408616565243930) (lf 56630687948871))) (node (node (lf 6420178585566483398790) (lf 1892455) (lf 113254932774940) (lf 6420178585566483398790)) (node (lf 18144022454295) (lf 1085498367919587536) (lf 963865986091106350) (lf 18144022454295)) (node (lf 16174686353) (lf 3457357) (lf 5903651735997144842254) (lf 16174686353)) (node (lf 15638012103) (lf 86870478913566) (lf 8560145022098342395936) (lf 15638012103)))) (node (node (node (lf 106501) (lf 62127843434573) (lf 8321925125) (lf 114361021104176)) (node (lf 1812111379) (lf 909387) (lf 1144031961552699420) (lf 1812111379)) (node (lf 1318945) (lf 3113085) (lf 117653516222540) (lf 1318945)) (node (lf 1556634) (lf 3424613) (lf 7969669061156398088212) (lf 1556634))) (node (node (lf 79791760605869320014184452) (lf 12618104419007622332438) (lf 131950321729636) (lf 1704016)) (node (lf 963857191810515078) (lf 8523751535) (lf 927828389892030494) (lf 963857191810515078)) (node (lf 1035923583015338118) (lf 3178761) (lf 1080977168588996686) (lf 1035923583015338118)) (node (lf 4228259873) (lf 3219847) (lf 7969714098252183502870) (lf 4228259873))) (node (node (lf 7379454317793767374980) (lf 1761439) (lf 963865983540641820) (lf 7379454317793767374980)) (node (lf 12416458905) (lf 1974385) (lf 963857189998084126) (lf 12416458905)) (node (lf 91277957943849737030778894) (lf 3424565) (lf 96766418878476) (lf 91277957943849737030778894)) (node (lf 8486430125394151096454) (lf 113258757996572) (lf 87971265249306) (lf 8486430125394151096454))) (node (node (lf 7600842271574514024582) (lf 13208400242012120989734) (lf 131948912148508) (lf 7600842271574514024582)) (node (lf 34636831121431) (lf 1085497268139327664) (lf 6711509044) (lf 34636831121431)) (node (lf 31339638464533) (lf 3424597) (lf 84671925010446) (lf 31339638464533)) (node (lf 1663051) (lf 1035914784774340638) (lf 118757993938976) (lf 1663051))))) (node (node (node (node (lf 1138821) (lf 44535388872717) (lf 95666437718062) (lf 96768029491236)) (node (lf 3288604689) (lf 1908841) (lf 1035941170838618140) (lf 3288604689)) (node (lf 34636696838159) (lf 8523800663) (lf 1144027563506122804) (lf 34636696838159)) (node (lf 3825524759) (lf 3211609) (lf 7969714093854136991758) (lf 3825524759))) (node (node (lf 1220741) (lf 1080978823360086160) (lf 8926298188) (lf 127555697705016)) (node (lf 46732801155093) (lf 1941707) (lf 1144040757645852700) (lf 46732801155093)) (node (lf 88521290481808) (lf 1720444884563640382) (lf 1080981565829988428) (lf 88521290481808)) (node (lf 4228243487) (lf 3539303) (lf 101165002326036) (lf 4228243487))) (node (node (lf 1646727) (lf 1549287205854838808) (lf 1144040758115811430) (lf 1646727)) (node (lf 2214797333) (lf 7449927727) (lf 927828390294700062) (lf 2214797333)) (node (lf 11342766245) (lf 3195157) (lf 126452159529044) (lf 11342766245)) (node (lf 13624729795) (lf 3473789) (lf 101165136543766) (lf 13624729795))) (node (node (lf 10403045515) (lf 1777873) (lf 1144009971319816220) (lf 10403045515)) (node (lf 86871821664394) (lf 132507192074449) (lf 1080950780309930014) (lf 86871821664394)) (node (lf 1071961176731410598) (lf 3522871) (lf 127552744914956) (lf 1071961176731410598)) (node (lf 5973286981) (lf 131950321729564) (lf 7010501426313609642016) (lf 5973286981)))) (node (node (node (lf 1204359) (lf 12322920481182758551566) (lf 1035923580733145134) (lf 96768163708966)) (node (lf 14026940559) (lf 13282160193960348811304) (lf 117653516222492) (lf 14026940559)) (node (lf 88521357615255) (lf 974935) (lf 1144031961552699444) (lf 88521357615255)) (node (lf 11437512784544570589206) (lf 3391835) (lf 101164599672846) (lf 11437512784544570589206))) (node (node (lf 188423) (lf 46734814781461) (lf 1080977169192976462) (lf 114362363281476)) (node (lf 10201768068) (lf 8389533805) (lf 7600842271570151194654) (lf 10201768068)) (node (lf 92370051022980) (lf 17114718399) (lf 126452159529036) (lf 92370051022980)) (node (lf 8523341871) (lf 3457393) (lf 7010456384819777716246) (lf 8523341871))) (node (node (lf 1646725) (lf 23220338762) (lf 927828389891653660) (lf 1646725)) (node (lf 10268893333) (lf 16175194343) (lf 927828392979054622) (lf 10268893333)) (node (lf 12416524453) (lf 3375389) (lf 1080981566635507798) (lf 12416524453)) (node (lf 13423386756) (lf 3383707) (lf 114359276273686) (lf 13423386756))) (node (node (lf 1171471) (lf 57731139018789) (lf 131948911951900) (lf 1171471)) (node (lf 18143888187405) (lf 132507057856689) (lf 7896134300734210031662) (lf 18143888187405)) (node (lf 1450033) (lf 3522881) (lf 7305586271203111387150) (lf 1450033)) (node (lf 7047159881) (lf 139646903238684) (lf 7231979448788838760480) (lf 7047159881)))) (node (node (node (lf 1335443) (lf 14027448463) (lf 8926298164) (lf 104464745218086)) (node (lf 14027071633) (lf 1080992019110232232) (lf 139646433132572) (lf 14027071633)) (node (lf 10671546511) (lf 15571026104) (lf 1035941170838618188) (lf 10671546511)) (node (lf 466985) (lf 3539291) (lf 7305793436785970806798) (lf 466985))) (node (node (lf 1237127) (lf 1761367) (lf 139646903238740) (lf 127556503011396)) (node (lf 711652314142883974) (lf 8389501005) (lf 9371729702649489375262) (lf 711652314142883974)) (node (lf 783718705347707014) (lf 3514795) (lf 1144027563506171982) (lf 783718705347707014)) (node (lf 17114325151) (lf 3424627) (lf 6125039690877872898070) (lf 17114325151))) (node (node (lf 1384601) (lf 190221015138330) (lf 86869740339228) (lf 1384601)) (node (lf 10805780629) (lf 17114718439) (lf 86869740781598) (lf 10805780629)) (node (lf 129754184581260) (lf 3195173) (lf 1144046255204171888) (lf 129754184581260)) (node (lf 127008023044291) (lf 3506559) (lf 7305631313796454940698) (lf 127008023044291))) (node (node (lf 7600770206283894702214) (lf 57731273252903) (lf 5637767196) (lf 7600770206283894702214)) (node (lf 18144022454287) (lf 1085498367919587504) (lf 1080959576402952238) (lf 18144022454287)) (node (lf 1080961229026295952) (lf 3359055) (lf 7010456380421731205134) (lf 1080961229026295952)) (node (lf 14027399365) (lf 927828393717252126) (lf 104464342564896) (lf 14027399365)))) (node (node (node (lf 172037) (lf 44535523155985) (lf 8926494772) (lf 1441840)) (node (lf 1812127763) (lf 909355) (lf 8322318364) (lf 1812127763)) (node (lf 2214846493) (lf 25502392428) (lf 131948912214092) (lf 2214846493)) (node (lf 1564735) (lf 3457381) (lf 84672327663636) (lf 1564735))) (node (node (lf 1106053) (lf 14564384919) (lf 8322318341) (lf 127557308317776)) (node (lf 1677910037) (lf 7584211023) (lf 86867056361502) (lf 1677910037)) (node (lf 1384489) (lf 3211529) (lf 1144027563506499662) (lf 1384489)) (node (lf 3825606689) (lf 3375485) (lf 87970996813846) (lf 3825606689))) (node (node (lf 1812062219) (lf 2089167) (lf 95664222879772) (lf 1812062219)) (node (lf 1269787) (lf 62129454063665) (lf 1080950779504525342) (lf 1269787)) (node (lf 105015240155303) (lf 3473717) (lf 7231952416195958210572) (lf 105015240155303)) (node (lf 8486466157489772093574) (lf 117656804573212) (lf 101165404979226) (lf 8486466157489772093574))) (node (node (lf 2214731791) (lf 128108608413863) (lf 8322121756) (lf 2214731791)) (node (lf 34636831121423) (lf 974931) (lf 8322121780) (lf 34636831121423)) (node (lf 1387139475112869908) (lf 3490133) (lf 84671925010446) (lf 1387139475112869908)) (node (lf 5302231115) (lf 1080950781048127518) (lf 1310752) (lf 5302231115))))) (node (node (node (node (lf 1335429) (lf 12249124497688531386436) (lf 927837189676056622) (lf 96768029491236)) (node (lf 9731956877) (lf 62129454243941) (lf 1080977167783411740) (lf 9731956877)) (node (lf 10551816850933027127318) (lf 1040503) (lf 117653516222516) (lf 10551816850933027127318)) (node (lf 4228177943) (lf 3277145) (lf 87970459942926) (lf 4228177943))) (node (node (lf 1351813) (lf 5839167571) (lf 131950321729612) (lf 8560181067388035842110)) (node (lf 46732801187861) (lf 1958091) (lf 131949717749788) (lf 46732801187861)) (node (lf 2617548835) (lf 210015244697662) (lf 117656066375756) (lf 2617548835)) (node (lf 8523341871) (lf 3309929) (lf 114359142055956) (lf 8523341871))) (node (node (lf 1187973) (lf 1549287205720621080) (lf 131950321827952) (lf 1187973)) (node (lf 5972893717) (lf 8523735119) (lf 7896134291938117009438) (lf 5972893717)) (node (lf 11879653543) (lf 3326229) (lf 139646433460308) (lf 11879653543)) (node (lf 55531042086981) (lf 3506557) (lf 104463671476246) (lf 55531042086981))) (node (node (lf 13624270987) (lf 1777825) (lf 5100699676) (lf 13624270987)) (node (lf 18143888236565) (lf 132507192074417) (lf 9372026940224896368670) (lf 18143888236565)) (node (lf 1071953480082833550) (lf 3350935) (lf 5682272792713718054926) (lf 1071953480082833550)) (node (lf 7047028805) (lf 131948911755271) (lf 96767761055776) (lf 7047028805)))) (node (node (node (lf 1204363) (lf 12322920480632667160590) (lf 1080959577006932014) (lf 7231952430489609371686)) (node (lf 10805715085) (lf 16175145191) (lf 126450682986524) (lf 10805715085)) (node (lf 88521357615247) (lf 1908953) (lf 8322318388) (lf 88521357615247)) (node (lf 11437512784544167936022) (lf 3440987) (lf 7969849201842958352398) (lf 11437512784544167936022))) (node (node (lf 319495) (lf 48933972254741) (lf 8926298196) (lf 114362363281476)) (node (lf 1237015) (lf 7584194637) (lf 7895990176750040891422) (lf 1237015)) (node (lf 1368103) (lf 17114710206) (lf 1144046255204073548) (lf 1368103)) (node (lf 8523341855) (lf 3482023) (lf 7305604289999667413014) (lf 8523341855))) (node (node (lf 1253521) (lf 23220338714) (lf 86867055984668) (lf 1253521)) (node (lf 10805780631) (lf 17114734831) (lf 9371873817837565493278) (lf 10805780631)) (node (lf 12416589993) (lf 3522845) (lf 9372026971011221946454) (lf 12416589993)) (node (lf 1630279) (lf 3408255) (lf 1228822) (lf 1630279))) (node (node (lf 43433863667727) (lf 1603340847951945796) (lf 8321925148) (lf 43433863667727)) (node (lf 1279039888305635348) (lf 132507057660081) (lf 927837189072076846) (lf 1279039888305635348)) (node (lf 7583703087) (lf 3547567) (lf 82472901722126) (lf 7583703087)) (node (lf 13490512069) (lf 139647037456412) (lf 7969849211738563002400) (lf 13490512069)))) (node (node (node (lf 1597587) (lf 13893198023) (lf 126452763508788) (lf 107763280150566)) (node (lf 14027202705) (lf 909421) (lf 1080981565829988380) (lf 14027202705)) (node (lf 12819095703) (lf 25502392428) (lf 113258019799116) (lf 12819095703)) (node (lf 12416516248) (lf 3318163) (lf 1163278) (lf 12416516248))) (node (node (lf 1368199) (lf 48934106488855) (lf 1035945571099918422) (lf 114362497499206)) (node (lf 7895918115861830975622) (lf 1974509) (lf 927828389891833886) (lf 7895918115861830975622)) (node (lf 8486285992611741450374) (lf 3547567) (lf 8855401038958056620110) (lf 8486285992611741450374)) (node (lf 139650795946142) (lf 3449251) (lf 7010483406417541988374) (lf 139650795946142))) (node (node (lf 1646745) (lf 1761487) (lf 95662612267036) (lf 1646745)) (node (lf 12416393365) (lf 16040911023) (lf 1144001175227105310) (lf 12416393365)) (node (lf 1433647) (lf 3162407) (lf 81373255860236) (lf 1433647)) (node (lf 127008023109831) (lf 86870478536732) (lf 7969714100451206758426) (lf 127008023109831))) (node (node (lf 7600842263877932630150) (lf 13208400242012188368966) (lf 117653516156956) (lf 7600842263877932630150)) (node (lf 34636831121435) (lf 1085498367919390896) (lf 113254932774964) (lf 34636831121435)) (node (lf 434227) (lf 3457359) (lf 7305604285601620901902) (lf 434227)) (node (lf 15638012101) (lf 963857190736281630) (lf 107762877497376) (lf 15638012101)))) (node (node (node (lf 303109) (lf 16174948559) (lf 8321925127) (lf 104465953177656)) (node (lf 10134659219) (lf 614443) (lf 139646433263644) (lf 10134659219)) (node (lf 2214846481) (lf 25502392428) (lf 8322187340) (lf 2214846481)) (node (lf 516143) (lf 3408231) (lf 7969714097152671875092) (lf 516143))) (node (node (lf 1187975) (lf 118761685827734) (lf 8926494820) (lf 1769560)) (node (lf 2214797335) (lf 7584210991) (lf 963857187447865374) (lf 2214797335)) (node (lf 7046766631) (lf 3260681) (lf 117656066375764) (lf 7046766631)) (node (lf 175926021652528) (lf 3391869) (lf 87970996813846) (lf 175926021652528))) (node (node (lf 9597722763) (lf 1695903) (lf 1035923578652311580) (lf 9597722763)) (node (lf 2080612379) (lf 13577312605488510992464) (lf 86869740912670) (lf 2080612379)) (node (lf 105015240155279) (lf 3408183) (lf 101164465455116) (lf 105015240155279)) (node (lf 8486466157489704943750) (lf 126452763508764) (lf 7969849208440028119066) (lf 8486466157489704943750))) (node (node (lf 3288473615) (lf 130857454854342) (lf 139646433067036) (lf 3288473615)) (node (lf 17044242358287) (lf 679987) (lf 139646433067060) (lf 17044242358287)) (node (lf 11363446580124630417428) (lf 3424599) (lf 6125039686479826386958) (lf 11363446580124630417428)) (node (lf 630859) (lf 86870479306782) (lf 6789149506826970382372) (lf 630859))))) (node (node (node (node (lf 1597573) (lf 12249124496039062568972) (lf 963865986829303854) (lf 7231952429390097743908)) (node (lf 10805715087) (lf 62129454243913) (lf 113258019799068) (lf 10805715087)) (node (lf 10551816850933027127310) (lf 7986798679) (lf 8322187316) (lf 10551816850933027127310)) (node (lf 11437512784544570687526) (lf 3342681) (lf 87970459942926) (lf 11437512784544570687526))) (node (node (lf 1613957) (lf 696403) (lf 8322121733) (lf 1556542)) (node (lf 83418980732527781374738436) (lf 15973843146) (lf 1144046255204073500) (lf 83418980732527781374738436)) (node (lf 11208532131) (lf 210015244632126) (lf 1144031961552699468) (lf 11208532131)) (node (lf 8523341855) (lf 3457387) (lf 1212436) (lf 8523341855))) (node (node (lf 1253509) (lf 1777879) (lf 139646903238780) (lf 1253509)) (node (lf 5972959257) (lf 8523735087) (lf 927828391368441886) (lf 5972959257)) (node (lf 12416524455) (lf 3277079) (lf 1080981565830103126) (lf 12416524455)) (node (lf 109964384813188) (lf 3539325) (lf 104463671476246) (lf 109964384813188))) (node (node (lf 13624369291) (lf 1712289) (lf 5637570588) (lf 13624369291)) (node (lf 18143888236557) (lf 132507191877809) (lf 1144001175227432990) (lf 18143888236557)) (node (lf 1071961176731410574) (lf 3375425) (lf 5903633721598635327502) (lf 1071961176731410574)) (node (lf 5973352521) (lf 131950455947292) (lf 101165807632416) (lf 5973352521)))) (node (node (node (lf 1335435) (lf 114912858300615) (lf 95666438111278) (lf 8560118003799113007142)) (node (lf 14026940557) (lf 16175145161) (lf 131948912214044) (lf 14026940557)) (node (lf 10671579287) (lf 1908921) (lf 139646433460276) (lf 10671579287)) (node (lf 1515577) (lf 3473755) (lf 104463134605326) (lf 1515577))) (node (node (lf 581639) (lf 1531272257522516036) (lf 8322187269) (lf 118760409858116)) (node (lf 5838725143) (lf 8389501029) (lf 8855220868584682405918) (lf 5838725143)) (node (lf 6912598055) (lf 3162371) (lf 139646433460300) (lf 6912598055)) (node (lf 12819226783) (lf 3506545) (lf 84672461881366) (lf 12819226783))) (node (node (lf 1384593) (lf 23220273178) (lf 963857187447488540) (lf 1384593)) (node (lf 12416393367) (lf 16175194319) (lf 963857187447930910) (lf 12416393367)) (node (lf 15637815465) (lf 3522847) (lf 1144031961553010774) (lf 15637815465)) (node (lf 47834057990211) (lf 3441023) (lf 6125039693076896153626) (lf 47834057990211))) (node (node (lf 81604190059559036492267526) (lf 1603340847750348836) (lf 139646432870428) (lf 81604190059559036492267526)) (node (lf 1302559) (lf 132506789224625) (lf 8855401021365870575662) (lf 1302559)) (node (lf 16174686383) (lf 3375437) (lf 82472901722126) (lf 16174686383)) (node (lf 14027399367) (lf 783713205641134110) (lf 104464342564896) (lf 14027399367)))) (node (node (node (lf 1597603) (lf 1712209) (lf 131950321729588) (lf 107763951239216)) (node (lf 1543675923) (lf 893003) (lf 117656066375708) (lf 1543675923)) (node (lf 7010483411371519295630) (lf 25502392428) (lf 1144027563506122828) (lf 7010483411371519295630)) (node (lf 1564827) (lf 3514795) (lf 5903633724897170210836) (lf 1564827))) (node (node (lf 1630343) (lf 12618104419557713788950) (lf 1080981567239487574) (lf 118761215164496)) (node (lf 963857191877664902) (lf 7584211047) (lf 1144001175226843166) (lf 963857191877664902)) (node (lf 1035920284480454790) (lf 3383707) (lf 963883578277150798) (lf 1035920284480454790)) (node (lf 4228325425) (lf 3187075) (lf 7305631311597431685142) (lf 4228325425))) (node (node (lf 1646761) (lf 2089175) (lf 927837185984806940) (lf 1646761)) (node (lf 14563877013) (lf 17114718383) (lf 8855401012569777553438) (lf 14563877013)) (node (lf 34637770711055) (lf 3457327) (lf 84671790792716) (lf 34637770711055)) (node (lf 7896134315035445444742) (lf 9060319260) (lf 87971265249306) (lf 7896134315035445444742))) (node (node (lf 7600842271574581174406) (lf 13208400242012188368934) (lf 6711509020) (lf 7600842271574581174406)) (node (lf 18144022421519) (lf 1085498367650955440) (lf 5637767220) (lf 18144022421519)) (node (lf 417827) (lf 3490127) (lf 7969687072256372719630) (lf 417827)) (node (lf 8560262142083443769540) (lf 86870479110174) (lf 108862389141536) (lf 8560262142083443769540)))) (node (node (node (lf 565253) (lf 16174948553) (lf 139646903238708) (lf 107764488110136)) (node (lf 10403094675) (lf 1630363545496010794) (lf 1080990361923141660) (lf 10403094675)) (node (lf 10805829785) (lf 2089087) (lf 139646433132620) (lf 10805829785)) (node (lf 516127) (lf 3457383) (lf 87970862596116) (lf 516127))) (node (node (lf 1253511) (lf 1777753) (lf 139646903238756) (lf 1900648)) (node (lf 3825410071) (lf 8523735143) (lf 86868130103326) (lf 3825410071)) (node (lf 7046766629) (lf 3293449) (lf 1144031961552699476) (lf 7046766629)) (node (lf 175926021652512) (lf 3416479) (lf 91269531746326) (lf 175926021652512))) (node (node (lf 10403029131) (lf 2089119) (lf 1080959575597105180) (lf 10403029131)) (node (lf 2080595987) (lf 13577312605488510992432) (lf 8855473070163815612446) (lf 2080595987)) (node (lf 131403519221903) (lf 3424567) (lf 108861046964236) (lf 131403519221903)) (node (lf 5973286983) (lf 126452897726492) (lf 104463939911706) (lf 5973286983))) (node (node (lf 3288473613) (lf 130857454854310) (lf 113255335444508) (lf 3288473613)) (node (lf 34636696870935) (lf 203417570656306) (lf 963883575726948404) (lf 34636696870935)) (node (lf 4228325415) (lf 3473751) (lf 7010483402019495477262) (lf 4228325415)) (node (lf 647243) (lf 1144001175697211422) (lf 7674593222366639472676) (lf 647243))))))
set_option maxRecDepth 524288 in
private def p10989 : Prog := (q (q (ReplayFast.packedGroup 6 0xc2c082418b88f2069c33c866d077a121412a8494831310fc296400181de00020bbc0a1016904160c88175031103861e983c50c95037e0d6838a817f0714137400184ae096c0cf810501be038406e83e107ca11e424a8485015e0c2c11483dd071e0e341ba835f06fa08e41d38309039a077c0e782d305020e44096845f031a062c32b8177032602fc10d8000820b148c1c9834f072219dc22f839f0236041233bc677015e0414084806d0236121233bc4950a6a041e08d81068c4706b405786010c4604122a4c0dd094d0c261848495090a152424f438985660e222a4c0af03a208e2184c30906161522338c0cb01650cde06e83370649148e127824d03fa08a429141078352041a32bc1ff00da0b24105464781a202da083c1ff00da093c0838623869e0e4a117c0cd01650896112822e8c1f089c307461f834e0f2230ac64704960a5c14c8321863a196c190460f8aae191c12583cd05320c821bdc37b078905260a48132875707141d545e98142033c05943a1829a06521cec66900750e060ff8229073a0e8433483770702094c10680fd0471175e1c4824e80f3018c03c43a585620e921d5c3ab072915761e686690729155e33483310d01110e031807288830a0c11f8312887f0acc18e44158566104e1c483dc8823022c03b43dd84520ede0fe824a876b161c07c856e875b07fc12543ab845e0de41c643a981ba07f412743a5838a09b21cbc08900ed00060008338872b07f43224275860e09d218ac14d06290db606781948253007409440b1805602c2037c02900dd04c60168130814f006c053434187520d021a7c36d069d0d361b6834c87030e5c1c0437b872e0dea14fc3ad053d0e1e1d683aa86b30ed41ac4379876a0de21b2c365070d0d561ca83a480030edc000433f876e0d5201cc33f00710ce619c8038873700dc1cd420f806e083a1b3c03106cd0b560a182d4877f00cc33b43b18046195a054c023015104ce01a8132826b00d409a4139806a04e20eec03703b9076601b81d883af00dc0eb41db806e076a034c02100d101d6018807480f300c403c40b5806602d205cc033017102de01980b680ef00c403b4071806201c2039c03100e502ce01980b28257009409541c7804e071a0e4c02703910cbe15a844080030cbc000439f89de02bc257406580ca0a9a0f1c0c5003e078a107c20f0737070c0ec436780ca01ca167c031006a05920eac2cf051a07521b1c0e501d6155a13bc5d70b7603f42c241878012002c0714119855e0c5a001c441000500ee0ff864480070ec408c80030076001402481330772068401d8049000a04cc0c3840908160abc3384187882a0b1c180866f07a20eb41cf8413025e0e6a001c003000e09dc20f4119876200ec002804902660ee40c3836302320efc0d282c7060a064419181bf86ce06fa1b1c0470092065401d8049000a04cc1b183bf8812102c1d1c2af034219c21b1c023004206442f485a30aba184407583dc830f00ec024800502660ee40018007030e09de166825b04020a9a0c3c0470092065401d80050266104421f8443033a05d40c882c3061204bc1df818705060d8c13b836d07450f7609783dc87730a341dc460d859e087417a4601845209321bac3ad06e90cd61e383350379078e11681e287630ec4220c021004a05bc0a943b187620a34220840f05860a0c3008309025e09dc1cf83ad06c2106c304c1750322061a300c19b034a111c2fec2cd06590ec61d8843c877f009401385fd0c1e09ac30643b9859609fa1d8c41b008e0094013804903220654311860904d6187a1cdc025004e180413b826b0c290e661d6839a848b0abc0e2824487070e641da83c08687033c02c433d87960e3a18ac0d906790bfe1df83b105fd09161368399076a0f0418a41e383c6029c1c183b90685078e0f182448767088402c435f876a0d7a1a9c3b507660bfa19ec09100b10cee01c812906a60cea0e5c027039508de01c833d07520e1412240c982de0b440b340bf817e032411b46818ca219121c8c2d7072119fe169832c8cfb0c2c33e437d876a0df21bbc39706ed0f2e1d6839e83ab075413e437387760f2c1b9467d815e063213ac1d104e90bee19b82fa8cf70a1416f46598cb200e21d3c229046d0a7e1d3829e877b0c0c192433186620ef2170c21905c119e615986608cab0cdc17d83898caa0e22329c3cb07110bee127824d05320bea1e4c2c5064d0e2e1828324866f0f241e6833706620eec1c586528cef028405c4675858e0c140d583228ce70b3c1534671862a196c337c301057e0c8a1c8c1b106590cce19983908cdb0acc18a836b87760cdc1c483c906d519ae327824a8cd30efc1c546678642193e327838a802b005407142fb85f60c82332c3030641198e1e18371875a0dc2330c6550791196e32d83c88cbf074413c436f87120f2c1b7465d8712196e1e583ba86af0eb41ab42d5806a04cc16a81368cb30ea419e415b804a050c093812a828b00d40a2815b026502ae01180aa8153027c0544657813e0354054435387720d4a09bc143006a049c09b4655866e0eec18e4653849e194614b831c8c9f0cc41e6436b858a07fc19082fb04950cd619a836a8c9b02bc082464b864e192614a83168c8f0e241c5833706620eec1e68315052a0c82322c2270495190e0de832306cf0d9c320c3cb0791) (q (ReplayFast.packedGroup 6 0xb4207407f80fe0694099407f80fe00b4201820588b610fa099c1db00fd000e15a800281470b2c13e407f83420124016800502660c1418c83bb0c820c8c337840d0772102a023c17506a500b614a8431008e01240ca832f08660f441e783cd07320d641af841b083e0c1415482b9040a05540108025004e05d40c881590aba05ec11580a30c0e09b42ad802d00fe0ce2197c32f040a008c20b819107c602942d142958862107c08c83bb0c820cbc1b98205083e105c18281a102ea0a52245c2b905bd10ce1b9841e886310cc218843c82d705ac19c44318262107a216c61704061562102c42d040a04642184205883e0c141dd86410409116e1dd864106e511560fe8356888f008401385630c66080c31d443987260d3c0cf845a88670cbc21c433585660cd21cfc5d1073e16d220fc39105490fae1558320861317d422a859e854b0fac2198447083e0c6418483c082d300d401882a502d111fe245848d03a211fa30ac08d067d05de0668176816303040584609806600dc11e445981b20e821c5c031006a05a21bec12b02a50146028804f052501ae168806a8373186c31381b90bf503ae075856086f70df418e4379851e0a4402c40eb8bf603ac07385a70152178219ec2d308b10bd60ff835684fb0a3413e406b856a05bc06482f500d6195a0acc30503421822030c069056a018205ac67d016a0562192c33d053d0906067824081db0294076429f860e0b0432f427984520c0c30a421183fe093a0cec19d042104261298393069e0422121c2af064108c606e8492844b185c1358604821b04341214207838a10fc1bd8224840b068419241e983420e2a070c64506660382040c1fd044e0ac40e28665072a0eac1c7838d07320dc414f8379074a081c10282bf046204fc0f48081018a00e211cc2790471115e15481c508ae10fa307c3030c1d0c861138320841f0c1c107465b80ae025411144578cc6115a145c1ff0cb509d61e1838704e900e601c828a8ccb0e5409280be8cc310fc1dd865307290b860b682e08cb70b141ab455d82ea0bfa106c37504190dfe11483ac852f089c1bf831d052e0d4c1c6864485c30ab417042f3856a0b44179447785660abc23b43298aba0ca22c7c58f0cb5058e168816f02c5196e16283288cb30b1c16284ec852b089c14a40638222018a1bec37d07810dfe1a983c084f309e41bf41db8572076a14ac2ff06a60f341e082948c9f193c332424b86a60e341254657842e082a328c2b502a50a5614a831c876719441d940cb878a0c6204ec0cb01390c8e0d283228c87157419245ef8cce0e522ebc5a70c7a08b431845c58bc203942d34323858e0c8a2c7c64f0759152616381a507cb0f94191435185a20d42259c2d7054d015e028805688c717ec2d380eb0ac111862c785c501ee17ba0f9c1f30395117e169827c8757089c1d5445d85a206d2128c2b3063a0eec329854904a1116e08d864c869307141a44459806a00dc14040ed82360374076445784320d2222ac22d0bf10e06169827e841f07441c0820e8887138c0b684b085c30aec1704251844e09420e7c1cf07fd09460fe82508803018403440158022005202ac05100aa048a1ffc09102450ece11382508747004c0cc4385833a12ca13cc3cb04f10dce0d081f486cb06bc0cc43578cca08a43354355856a0bd205ac35706c1027604e80b484eb0af413a4351856a0a9a0f8c1f103ad0d160b6867a8027003c00980e2866b07f42eb42d5843e0eca0edc2ab03b509d615583448427027433841f5857207d2107c2c104e907be0f7820e824f049c16a421182da0cd432541db8cc207d2053c0c5014d01d60f7821103b50196044806500e9022e04582130222110a02fc08f00bd019e03382008287049c0a1434983f608121a2c16d05bd0cfe06981228487021c221405380a6013c091423b8cb20e1412141ed81de048a058c0b106920d9412141c1838207b40e34147828e06520bbc10b02ed043e20083ff00b1034608780d080c3018415340d1847603420b8c2b502e10346068817686770084046805886730c140d081910c85057e0af82a68483043c0bb40a78482029a04cc0e50132078a18bc0d301550be605e80b082e305c417a403986aa00e206ac0d501550bce0b782f285e30a840b34241868a0d9412041498502052413e428985da0b9c15341f98452094a0fac3050645075622d828908b20be423181f508be0ad423082af0672117416581d5051a0bc413e82a708ae085c0e681f9058a08241b983168673118417c83a308c50bc6165828d05e10be6144825708b106ce0d985fc85ef0be415082f685130a242304321863a19741d641f588c207d422c8289882a11520fac1f504ae118a016c13f00590a1606780b683eb1184098c2ab02530ae41828320824b0e641c7408583ea072a02ec05d010a01a2016c02d003a04941428131067e0d4419c82890251073e02981ce829f05cc0a6814f06250a1e0f881da850b007414382850675015e02b81728c970aac18e4143828604ca02fc05f00d115fe02e808500e50a5614a83228a47035c05543e58cb60c621f0c3bb0c82037a1e9c0cd016d0ef60438076874f017c071406380c6038a1cfc0fd0afd0df61ac817a86130d6410dc19102ea02940bd418d833e063205fc2b1017d073e0268172832707f4103418d815e) (ReplayFast.packedGroup 6 0x59e0d383010531058e23e82b3082612620b0c67903d1057e1af818c822b0bf408a415b802e003c100409f879219bc2414063813e018a0acc0af0b5104b61c881d481130e5c044815e824f067c326411f832e04d2072c19b01c904161858104822b0c1c11c40a783be029a07dc115050901fe29885430a7a01fc26940f5814a048a064c17f03020322072c26d01f603d42bd408f856a0b34200808f02e103260c28610817f0bc405f40bd873608f205dc0bd0175030631b85a5045a18aa05fc0bf02a502ee05d826b0182165a05fc167024e0582052c259008d013e027811e80d708a4124404784ba097c03580a50a1e153c2978229076e0e341858046814b02940d780c900d602fc035828b0a720ae41ab81fd0a29029603580a50a9e14ec1bf838d06b2143c10d8544814b01ac05280bf8a6e02fc28440a580d6196417a8303045213b419183cd0cd20edc28a406b81ca04b4035850b035e02942a680c982c605bc064835100ba056c0ca40a584ee192a035c1af014a0dfc19983c5071e0dd40ff81590c9201aa0acc37f06660f1421f831d055614b2096c0e5044606bc13c84ff06320f041dd835f0c8206840ac81f5025a058c29a40e581ca05ec2858277087e149a13bc3c106b2086c29f417b84fa0292072c279044613ac1828548814b140c2998517014a0acc0ba8276817f06440ba81e9017e0f3c1e683590cd205ec072821084970c0c125401d844e00720d5c229060606ac2c7429d86fe04bc1924299857e0f9214ac1c300cd09f611480cb075906760c8819c84ef06441bd40cb8666032a13ac2d102de0d52139c333078a192a0c1c5c70c3a060c309426b817a02ec2ce410184d617b413585d50202160a137c1df03d61892136c5d90b0e04042f9426b84d61774079858c84d703d407d857684a70214189424b857217ba124c2b90c9e094a11ac5bb0bee08d42fc422b856a19ca112c2cd06a907860f081e50c5103860d380e10aae0a641e68326803b0c1400e422386d60c6205fc191017d083e33084b9048612fa0afc36702bd040e155865481ff083c08180ff020215ba081c57b020616c2107c5910b8e03f42ef4203840616042db80fd0ba5080e101857501ee16b2101c0f301e215aa0d4c21308c503ae05083a68187189c2e681030b2902f606180bc81d300bc101408380f6020c2c440e78bf6158407385e081af17842d380e90ac100b6016826302a20c340f3402d805a0344132826304be096c0d482d700f20cac12480eb026a035a0d4c32d032e00b205ac1a9016905fe2e385bf02fe170a06bc0d70c71012602485e082bb05741cb420d81e61642016c5230059079e31c861b05b618fa016c26304ca096c12f81e70c8e00b20f3c63901ae06ee2e285fa805b17ec01685e0815b06ec310404583ce02b40228276837f06fc2fd42038056172206bc44b04321122054c0d70151079e05685ae837f0d8c2cd80e70aa906561518152818b03141cf81950ae2040c2d440f9805603e2090c1210bc500a6014856c826b04d423040f98052159a062c195037e03ec07c85648177030c06280bb0b7102f605e80c70b3106fe2d585d101ee15ca0cac195020203d407f8566832b0e7c07980f10ad105ce10b81730c51064e31c8561040618c205ac12f03a202d20bec2d7065902d603682c90cfa02d41b0829d041902c60f380b0814f08d404b80a6815b02b413b80f101ee15e20bcc2a1071504862f8826b0bd5037e33c80de823f01340ca4105833e05d411480af05fe0d7408240bf834206fc0f4401b8532092a002c01b000a05e4210401982960652002c2b3000a006200ec1a10b1d006e21d842f003a0d6c00d8418803b00741cc80bf084d006e00e801b032205d40be401f823e048402c40198032007c0c941bd863619741bf4179855e04641c18178800b0dc40024179803a007c13741738c6a080c2af400380060de20b5c00305a9050e001831480b3000c02c4137859a117209ac3b5020603ec2de4025804a050a092c2b10691012e154804a80ff0b04107404b856e0d12024c5cd01fa1652022c0f30ad900b607885cc804f0e5409283a4804b04dc14682f280470ddc1d74021800600cc1a1400784b6075a002c3c30635000e0028423000a000c212802d080605b40038045009205cc03f4007800600142128007000a10a413a864a800f00b42018005800600b40228021004e0124012800502e610b2002c16b000a000c2158025008a012c111802300920b6c2238007052500960b58005000610ac016840502da0114001802d009205cc0b58003008a012c1118618800b00b40018179081a086415d840f056607ec022804b02d6088c0118005004a0124112843f07860dd41c3820905ba073414181bd08be04d420582730bfd0896013862c837b00b4135840882f3008c0018179088a095c20a843682f30114025800302d6088c10c8003005a0114024817302da18620b5c25b0047008c152407f804a009c1124007805a0014003804b00fd04ce097829e80ff0b4c12b81d70291008e011816b005a0114012804900fe05cc302407f80fe05ac222816d0265008e03f816b088a04cc0b6807f02d61114099802d008a008c0128027009205cc0d285a1083605e40de8369087a0e1c1548225091505ae15a8133058e01fc010802502a605ac20d413380fe))) (q (ReplayFast.packedGroup 6 0x2400c83d2800b001423f81728017064c00740058c6e03042e58635014e1692001c0050006087400580d904ba048a001c00500060884005c091061e0bda001c00501b20064001802100c201a4165801103ba099c17b800b039207da010c02108b20012010c00501b2000c17b803302961942002c30f04d2087400c80050042036c012804704be0bcc0cf8477066a00ea012c269043a019c144402181aa09a4110821f000a053401082e7004a01140148061037e00da014c269043e0884002814d0042087400c80c5004a011c12f8117033605bc0ea819f08ee0c741e183bb0796190404f402584d20bb4173821d02de0192002c26901aa0064002808b004a044c1424025802e169c01285f90b76025c0f180850be9009631e85e101320214318400581aa00140128019048203ec0cc40258c7e00a40a0813f027a180c012860a805300a405d826900320b6403e8083010a031c03a8271007207ac0f2862e805300ac01440c7810602ec07481e10c7a175c11b407d817617e407c85e50b0a07ac03e823b046e08d40e08308818b028c00c821f043a075c0e18288817b075424384a108f6126c03681d1038a164a020c395008100d6232846d006a11ac1568023025211ba01ac46d0032119420a8468804700d4235825b0046119201ac467006a11b205ac47b00461292059c28103e209fa050c2b50c1a08941304085810a07cc17b408d8192060a00bc05d01ae039c069808701e9001e00b8006809f013c0914023804602841b980b3011a0e741e640b3811a19b424840a1811a12a424984570939025605a80af03a20452011c08d04be00dc011812c811b121c1028489082a095c2404081812a09a2021c523062e09a2020c3a9076e08a4267403f81ba1802007c51d001e00f4098851e807b003c12b802d05b2096c1c884e902da186c32d814f012209a2007c4f7001e1464082803c801f003c28d403d89760294239403b88e611ec1908470806f114c01b83bb0ca600f4225803b089900f601e8255089d00f622980370776194c1ee8448806f10fc224401f806e007c2284037889a114c01ac31f00b1007e226801f04b6112a00fc3eb08a50026004801e800700240014033801205aa018c0090675002e0a180098356002401f803d0082010c00580c7021e0cf412d80a10119002e01b80a5001200c41fd82b903560fd422a83f0801300cc004800b01de038c0404033807e00f40f64031807a00c401b803f0032011c0914031806e02940c38035007e00f401880330082010c06380bd021e02cc06240bd818e020405e40b3806a02cc0da40bd819e02cc1f78675079a0cc408c83f6806b097c12d8257067a028401a808d87f20fd41f9829d07dd00d601e8037007e048c004800b01c600cc08d8035011a03740ac4035806a00c401980bc819f00dc01f803d01ea033c0638186819f00dc04080a507f9031e0528036817b16cc2be80fd0b9d02ce0b782d1059d02860d8816902f212ca046c407025e10d2040c0330062011201bc3e9006e0f9c040813107d900de01b808d01020fb415f80a107b20f5c12a845507b5028604083ed0cda0f5a046c0a307bd020601f803d006e002c004803100660cf41ef825707b6097c1ea812304b60f6407181d10405008e03682e100460aec0fd8219041501de2f9820d0bbd01ae0fe806a80e70284085822e80b30164039825b0cc213d412184f880e7198427e40598cc200640bf802f861605d200dc1970089006612380590626006412c826701b20ffc17b4019848e09a4039800f02c201cc00782d90102069c00c801b0a81006612c822104aa01641238313001e01cc10b81f301020bcc03b8257036a069c11982d90166023401781cd047a0014067836d0bd2006409d8101024209bc063811d047502ce00d8530810301cc12c808109a502360fe82c504120dd41e8861e80e7096412a800f048e095c134821700e615142a881250a7501ce33084d504620cd2007c24700b20c4c12b808d04aa003c17b822104b201cc09582f3036a01dc09a4073819e02cc2f48147001a01cc0cc81b5026e0592007c08d048e01643048313029a003c067816b04d1003e123823d011a02f41dc81d3001d04ae260820f0975003e123823d04aa09a41448295040206640078144817b091c11e808d017a07bc14440bd848e09a2046c059048e0c4c06c83a100b2099c17b4059811a016412c828d04aa02f4295851d098214541808227026502f612a808d00b2096414682230a26059c25c408d84ae0164294852f055e147c12a83210a2d016612c81ab051a0a3c1238255025609a402c82eb05ca0ffc15380cd0179016614781cb05220a3402c808d0325016602c80cd047a0ad40ec8011002e01a41be412b84aa0a4411082ef05d20b8c20082a702a6056c09541ab848e1822099c1ad0b1d027e04f8132833f125c0ea84a90356121a0cac2470059001e12b8006824b00ec1b78124830b037408d8622830314940bfc17f0a4e096c2888521055e0c8428c417f82fe12f41f0831882ff011c23a417b894e1254307848e82eb05d414b408183420b640bd82550036130427d81050a49006e182832900360a6c20e8419010214320bdc1a1044e0c142c785150a02006e0d08175044e006c1944067802a019a099c499091204cc251417181ba0842083c0dd020d) (q (ReplayFast.packedGroup 6 0xc0cb8011014a000c1df8007018609940528003000a021c02e833f00aa00540e3800a80070294003800300220f4c01c400584ce0294003800d000500060078005002600042544013801e00140098021042a007c2508301057e003c23d85ef0921004e002800f090e00641458496801f004c13c8017001e004c00380df0301005e12e8017001e004c0c0866d0901005e13c8013800a000400c8162801f0064002c005003606bc0ea8017001e004c254849708f6092c248401b8036007400b81d4803b006c002800f00260d9406d81310932012423e401b801e004c25484970332036c035847a800b003c009801b09520dcc1e7835f000e001424b401b8036001c01a864b02be0f0200dc00f002604c424c400f84aa003c00982ab0262124c1908488802f067401a400f84aa00ba006c197014a001c0458267001a084c09a400d80be099c2314009815209a2002c18d0069000e0778029002d0006000800304ca099c00240038722096c12b80090006003c0064003800e000c188828504c600740ae801a801b001c2f380250b1600b400685db01e21702012c00701e603dc2ed83bf0b81008e068811e800f008c0038013004a12dc32583c106b200ac26a40258262001a011c025000f001c18281a109a6190c260400f84ae004c18f80270046003c20a81910a09009e0c781910a1a13ec28383ab0882009a009c2d9002500060d98000800b00140004025804a0002001c003000100be16c80b480330064000402380b20002010c22b0001007e0518000803b0bdc00040138722096c0098001003a097c0108273003d00861558021037a095c256401f802607540b8803f04ae13aa00ec01309da075418f825f000e046c0b880dd07260d3c093825709e1003605b80b9009a0032009c155000206540b6861b008602040a74005800a09a2000c01d0026000400f84a70776194c01f80110a9900060008012803b0074009818b006100760098305035a0cdc0184013803a0294009848504ba0072009c013003b0074268401384be00c412c80470026129a00fc1890061007600f801d006e183c018401f803a007c01b83e1006600ec018401d8066007c011801d0722096c27781070a69008e0118033003e00c401e802f092900f606e80ed06960d3432983c7076500ce0198257006f007c2968251006100ce01880e1003f00c40198037003e095c2724037806e00c412d80210486136a01bc4d7006209e427240338062096412f804702f500c60188011094900c601884e3008e1292018c0ef006600c42a940338a960614252403184b614e42a584e30012066c057822903fe06c427984a500da0374084402d822201e2006c00d00e1001e00384e6804b00dc012843f0776194c00c8040804b00640c0800f04f20162002c25b0009001e26e802509c60e44258802d08860e1c15e82a905be0a0c02584e10702117c30d867f00ae001c0a2402d871e096c010825706fe1362012c4d309ba13040138025075500ae10d8036804312d401084c90996067432584ab07760e443208373099900862618019098a12e4265802b004208fc10384c68057132c1418245098d007e12a82230342076c00c84c8803b08a406e84390499004e3368478801305f412f85fd001219fc12b825b002600b400e802b09090076036801f003a127a016c1d50057037401880c30bc205dc019401f80da011424a801d80621652009c0090cfe095c12d84af09be132426b801f0062189c2ca8157064a0dfa004c25f003a007c0098009005a039a004c257003a19fc00f83a307a604e4004808c8027013c00e801f0012095c0bb867f002600aa016c257005a00f4134867f039e079c0298055052500f600e8267009e099c00f803d0375013e00e804f04be007c23181510371013e12b825f0cfe02741d183b1005704e4046401d84ae00b412d80ef003a00ac1df80c2805700ac1e980fe806700cc015404983fa09cc0fc4045825e0b0c04a40438122053a012c283004900f6008804702a2186c30a85fb01aa02b201dc1190c96151a005c5d70015006e00d8134803b10441de8268802f005c022401184aa0964008801d006601cc0cb810d018500ce0cb80330352118c0318134806715fc0758134803b004406d801d04ae095412c803305f6040c19983c50232096400c84da806713340ff80cb049d004601d80110b9a00f41198259007600442e685e10136005c2ca805b04ae17ec03d82f9068e0d040378155036a189c0d28032807b178404d823304ce099431c80b10c7900ee0088039802e0122008c25900520334008401d84b20954265825709ce0074269403383460e12018c079002d00ae07280768053084c0dd4025847e0082004c0d900110086001831280230294091805500a600c4004801101560994052839104b6024c189800500a20b4c0128257004209ec0a440258026035a010c31304b6024c002805105a602cc00a80d6802302ac05283ff001201540298123006202940438011017e065c06b4011836a186c31081b70c4d0026052804e800b0064001831305060a3c1468291001209840028011007a01fc1c480408023000c02182530bad00160018313051e0a44004801904c2004418f804304a60a341438037056a09d4050808f0112001402c80bd092d0016002803c8023000c189828f0522) (ReplayFast.packedGroup 1 0x2001405280070006002c134800908c601740114009800a002c00480028017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10989 : (runProg 5 (evenMask 217) (s10989,get4 s10989 0) p10989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h45 h46 h64 h78 h91 h96 h102 h109 h111 h112 h122 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u110 := (R (R (R (R (R Z2399 u78 78) u102 102) u106 106) u109 109) u126 126)
  have u49 := (R (R (R (R Z6697 u46 46) u64 64) u110 110) u128 128)
  have u94 := (R (R (R (R (R Z7765 u30 30) u46 46) u64 64) u110 110) u128 128)
  have u93 := (R (R (R u94 (R (R Z1549 u78 78) u90 90) 94) u96 96) u126 126)
  have u86 := (R (R (R u94 (R (R Z1552 u78 78) u90 90) 94) u96 96) u126 126)
  have u85 := (R u117 (R u93 (R u86 Z1058 86) 93) 117)
  have u22 := (R u86 Z1076 86)
  have good : Claims4 f s10989 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1919 u102 102) u109 109),Z4120,(R (R Z7500 u64 64) u128 128)⟩,⟨(R u4 Z347 4),(R (R Z2665 u113 113) u123 123),(R Z4850 u78 78),(R u4 Z347 4)⟩,⟨Z719,(R u57 Z3010 57),(R (R Z5371 u90 90) u126 126),Z719⟩,⟨(R u27 Z1347 27),Z3722,Z6939,(R u27 Z1347 27)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u112 Z2076 112),(R (R Z4489 u102 102) u114 114),(R (R (R (R Z7729 u46 46) u64 64) u110 110) u128 128)⟩,⟨(R u65 Z424 65),(R u117 Z2737 117),(R (R Z4896 u78 78) u126 126),(R u65 Z424 65)⟩,⟨(R u112 Z793 112),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z5674 u102 102) u114 114),(R u112 Z793 112)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z3791,(R (R Z7117 u64 64) u128 128),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨(R u68 Z162 68),(R Z2264 u48 48),(R Z4702 u126 126),(R u68 Z162 68)⟩,⟨(R u4 Z555 4),(R u53 Z2818 53),(R (R Z5000 u102 102) u126 126),(R u4 Z555 4)⟩,⟨(R u4 Z989 4),Z3386,(R (R (R Z5777 u106 106) u114 114) u126 126),(R u4 Z989 4)⟩,⟨(R u65 Z1689 65),Z3876,(R (R Z7244 u46 46) u110 110),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z208 65),(R u111 (R Z2453 u109 109) 111),(R (R Z4782 u78 78) u126 126),(R u65 Z208 65)⟩,⟨(R u45 Z614 45),(R Z2883 u64 64),(R Z5049 u126 126),(R u45 Z614 45)⟩,⟨(R Z1176 u85 85),Z3577,(R (R (R (R Z6880 u46 46) u64 64) u110 110) u128 128),(R Z1176 u85 85)⟩,⟨(R u4 Z1828 4),(R Z4033 u78 78),(R (R (R (R Z7394 u46 46) u64 64) u110 110) u128 128),(R u4 Z1828 4)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1998 u47 47),(R Z4230 u114 114),(R (R Z7521 u64 64) u128 128)⟩,⟨(R u68 Z366 68),Z2678,(R Z4858 u78 78),(R u68 Z366 68)⟩,⟨(R Z731 u47 47),(R u57 (R u27 Z3014 27) 57),(R (R Z5388 u90 90) u126 126),(R Z731 u47 47)⟩,⟨(R u27 Z1364 27),Z3733,(R (R Z6978 u46 46) u110 110),(R u27 Z1364 27)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 (R u45 Z2095 45) 57),(R (R Z4506 u102 102) u126 126),(R (R Z7799 u46 46) u110 110)⟩,⟨(R (R Z487 u78 78) u90 90),(R u53 Z2754 53),(R (R Z4903 u78 78) u126 126),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z887 u22 22),(R (R Z3237 u47 47) u61 61),(R (R Z5697 u102 102) u114 114),(R Z887 u22 22)⟩,⟨(R u27 Z1570 27),Z3823,Z7173,(R u27 Z1570 27)⟩⟩,⟨⟨(R u68 Z166 68),(R u124 (R u112 Z2287 112) 124),(R (R Z4739 u78 78) u102 102),(R u68 Z166 68)⟩,⟨(R u4 Z566 4),(R u53 Z2822 53),Z5008,(R u4 Z566 4)⟩,⟨(R u68 Z1006 68),Z3430,Z5807,(R u68 Z1006 68)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z3880,(R (R Z7274 u46 46) u110 110),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R Z4790 u78 78) u90 90),(R (R Z276 u78 78) u102 102)⟩,⟨Z657,Z2897,(R (R Z5248 u102 102) u106 106),Z657⟩,⟨(R Z1181 u85 85),Z3617,Z6908,(R Z1181 u85 85)⟩,⟨(R u4 Z1837 4),(R (R Z4044 u78 78) u126 126),(R (R Z7443 u64 64) u128 128),(R u4 Z1837 4)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u111 Z2008 111),Z4250,(R (R Z7587 u64 64) u128 128)⟩,⟨(R u68 Z377 68),(R u124 Z2710 124),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u68 Z377 68)⟩,⟨(R u111 Z746 111),(R u124 Z3098 124),(R Z5654 u102 102),(R u111 Z746 111)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z3739,(R (R Z7008 u64 64) u128 128),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z2161 u46 46) u58 58),(R (R Z4582 u106 106) u126 126),(R (R (R (R Z7814 u46 46) u64 64) u110 110) u128 128)⟩,⟨Z515,(R u53 Z2759 53),(R Z4935 u126 126),Z515⟩,⟨Z940,Z3331,(R (R Z5715 u106 106) u126 126),Z940⟩,⟨(R u93 Z1594 93),Z3835,(R (R Z7187 u64 64) u128 128),(R u93 Z1594 93)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z4747 u78 78),(R u68 Z170 68)⟩,⟨(R u68 Z581 68),(R u117 Z2836 117),(R Z5017 u106 106),(R u68 Z581 68)⟩,⟨(R u94 (R u86 Z1116 86) 94),Z3488,(R (R Z5862 u114 114) u126 126),(R u94 (R u86 Z1116 86) 94)⟩,⟨Z1782,Z3884,Z7298,Z1782⟩⟩,⟨⟨Z328,Z2613,(R (R Z4838 u78 78) u102 102),Z328⟩,⟨Z706,(R Z2906 u128 128),(R Z5283 u126 126),Z706⟩,⟨(R u86 Z1224 86),Z3675,Z6917,(R u86 Z1224 86)⟩,⟨(R u68 Z1854 68),(R Z4076 u102 102),Z7459,(R u68 Z1854 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2033,(R (R Z4305 u90 90) u126 126),(R (R Z7677 u64 64) u128 128)⟩,⟨(R u1 Z392 1),(R u53 Z2728 53),(R Z4875 u78 78),(R u1 Z392 1)⟩,⟨Z758,(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) u64 64),(R (R Z5663 u102 102) u106 106),Z758⟩,⟨(R (R u93 (R (R Z1499 u85 85) u89 89) 93) u125 125),Z3778,Z7048,(R (R u93 (R (R Z1499 u85 85) u89 89) 93) u125 125)⟩⟩,⟨⟨(R u4 Z158 4),(R Z2215 u47 47),(R Z4678 u114 114),(R (R (R (R Z7839 u46 46) u64 64) u110 110) u128 128)⟩,⟨(R Z545 u91 91),(R u53 Z2808 53),(R Z4991 u102 102),(R Z545 u91 91)⟩,⟨(R Z969 u91 91),Z3351,(R Z5748 u126 126),(R Z969 u91 91)⟩,⟨(R u32 Z1614 32),Z3868,Z7197,(R u32 Z1614 32)⟩⟩,⟨⟨(R u68 Z174 68),(R u112 (R u111 Z2434 111) 112),(R Z4775 u78 78),(R u68 Z174 68)⟩,⟨(R u68 Z589 68),Z2859,(R Z5027 u126 126),(R u68 Z589 68)⟩,⟨Z1155,Z3566,(R (R Z6828 u64 64) u128 128),Z1155⟩,⟨Z1814,(R Z4008 u78 78),(R (R Z7306 u64 64) u128 128),Z1814⟩⟩,⟨⟨Z333,(R Z2639 u49 49),(R (R Z4845 u78 78) u102 102),Z333⟩,⟨Z711,(R Z2911 u128 128),(R (R (R Z5357 u90 90) u102 102) u114 114),Z711⟩,⟨Z1302,Z3710,(R (R Z6928 u46 46) u110 110),Z1302⟩,⟨Z1871,Z4104,(R (R Z7479 u46 46) u110 110),Z1871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1937,(R Z4206 u102 102),(R (R Z7508 u46 46) u110 110)⟩,⟨(R u4 Z351 4),Z2666,(R Z4854 u78 78),(R u4 Z351 4)⟩,⟨Z722,(R u57 Z3011 57),(R Z5372 u90 90),Z722⟩,⟨(R u27 Z1349 27),Z3726,Z6941,(R u27 Z1349 27)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R Z2079 u102 102),(R (R Z4490 u102 102) u114 114),(R (R Z7732 u64 64) u128 128)⟩,⟨Z456,(R u117 Z2740 117),(R Z4897 u78 78),Z456⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z3233 u61 61) u64 64),(R Z5676 u102 102),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1561 32),Z3792,(R (R Z7127 u64 64) u128 128),(R u32 Z1561 32)⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z2267 u48 48) u60 60),Z4706,(R u68 Z163 68)⟩,⟨(R u4 Z557 4),(R u53 Z2819 53),(R Z5002 u106 106),(R u4 Z557 4)⟩,⟨(R u68 Z999 68),Z3413,(R (R Z5781 u106 106) u126 126),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),Z3877,(R (R Z7247 u64 64) u128 128),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z212 65),(R u112 (R u111 Z2485 111) 112),(R Z4783 u78 78),(R u65 Z212 65)⟩,⟨(R (R Z647 u78 78) u109 109),Z2891,(R Z5052 u126 126),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1177 u85 85),Z3579,(R (R Z6883 u64 64) u128 128),(R Z1177 u85 85)⟩,⟨(R u4 Z1833 4),(R Z4034 u78 78),Z7402,(R u4 Z1833 4)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2001 u47 47),Z4234,(R (R Z7574 u46 46) u110 110)⟩,⟨(R u68 Z367 68),(R Z2691 u60 60),(R (R Z4859 u78 78) u106 106),(R u68 Z367 68)⟩,⟨Z732,(R u57 (R u27 Z3015 27) 57),(R Z5389 u90 90),Z732⟩,⟨(R u27 Z1366 27),Z3735,(R (R Z6988 u46 46) u110 110),(R u27 Z1366 27)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z2145,Z4538,(R (R Z7804 u46 46) u110 110)⟩,⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u53 Z2755 53),Z4926,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),(R u111 Z3257 111),(R (R Z5700 u102 102) u126 126),(R (R Z914 u90 90) u114 114)⟩,⟨(R u27 Z1571 27),Z3829,Z7179,(R u27 Z1571 27)⟩⟩,⟨⟨(R u68 Z167 68),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z4740 u78 78),(R u68 Z167 68)⟩,⟨(R u68 Z574 68),(R u117 Z2833 117),(R Z5010 u126 126),(R u68 Z574 68)⟩,⟨(R u68 Z1010 68),Z3451,(R Z5812 u126 126),(R u68 Z1010 68)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),Z3881,(R (R Z7279 u46 46) u110 110),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩⟩,⟨⟨Z281,Z2576,(R (R Z4795 u78 78) u90 90),Z281⟩,⟨Z663,Z2898,Z5259,Z663⟩,⟨Z1182,Z3619,Z6910,Z1182⟩,⟨(R u4 Z1838 4),(R Z4046 u78 78),Z7453,(R u4 Z1838 4)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u111 Z2012 111),(R (R Z4290 u90 90) u114 114),(R (R Z7604 u64 64) u128 128)⟩,⟨(R u68 Z378 68),(R Z2715 u114 114),(R (R Z4867 u78 78) u106 106),(R u68 Z378 68)⟩,⟨(R u111 Z749 111),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z5658 u102 102),(R u111 Z749 111)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z3741,Z7009,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z2189,(R Z4586 u106 106),(R (R Z7817 u64 64) u128 128)⟩,⟨(R Z540 u91 91),(R u53 Z2761 53),Z4936,(R Z540 u91 91)⟩,⟨(R Z964 u91 91),Z3337,(R Z5716 u106 106),(R Z964 u91 91)⟩,⟨(R u93 Z1595 93),Z3837,Z7189,(R u93 Z1595 93)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z4749 u78 78) u126 126),(R u68 Z171 68)⟩,⟨(R u68 Z583 68),(R u117 Z2843 117),(R (R Z5019 u106 106) u126 126),(R u68 Z583 68)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z3489,(R Z5871 u126 126),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z1805,Z3885,Z7300,Z1805⟩⟩,⟨⟨Z329,Z2623,(R (R (R Z4839 u78 78) u102 102) u106 106),Z329⟩,⟨Z707,(R Z2907 u128 128),(R Z5308 u126 126),Z707⟩,⟨(R Z1233 u96 96),Z3680,Z6923,(R Z1233 u96 96)⟩,⟨(R u68 Z1857 68),Z4080,(R (R Z7460 u64 64) u128 128),(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2034,(R (R Z4306 u90 90) u126 126),(R (R (R (R Z7684 u46 46) u64 64) u110 110) u128 128)⟩,⟨(R u1 Z398 1),(R u53 Z2729 53),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u1 Z398 1)⟩,⟨(R u32 Z761 32),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),(R (R Z5668 u102 102) u106 106),(R u32 Z761 32)⟩,⟨Z1553,Z3780,(R (R Z7064 u46 46) u110 110),Z1553⟩⟩,⟨⟨(R u68 Z159 68),(R u111 Z2222 111),(R (R Z4685 u114 114) u126 126),(R (R Z7842 u64 64) u128 128)⟩,⟨(R u4 Z548 4),(R u53 Z2809 53),(R (R Z4992 u102 102) u106 106),(R u4 Z548 4)⟩,⟨Z970,Z3352,(R Z5752 u126 126),Z970⟩,⟨(R u32 Z1623 32),Z3873,(R (R Z7198 u46 46) u110 110),(R u32 Z1623 32)⟩⟩,⟨⟨(R u1 Z186 1),(R u112 (R u111 Z2435 111) 112),(R (R Z4778 u78 78) u114 114),(R u1 Z186 1)⟩,⟨Z599,Z2878,(R Z5043 u114 114),Z599⟩,⟨Z1160,Z3568,Z6831,Z1160⟩,⟨Z1816,(R Z4016 u78 78),(R (R Z7349 u46 46) u110 110),Z1816⟩⟩,⟨⟨(R u4 Z339 4),Z2649,(R (R (R Z4847 u78 78) u102 102) u126 126),(R u4 Z339 4)⟩,⟨Z713,(R u57 Z2921 57),(R (R (R Z5361 u90 90) u102 102) u126 126),Z713⟩,⟨(R (R Z1311 u30 30) u58 58),Z3713,(R (R Z6931 u64 64) u128 128),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u53 Z1874 53),Z4108,(R (R (R (R Z7485 u46 46) u64 64) u110 110) u128 128),(R u53 Z1874 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1945 u46 46),Z4210,(R (R Z7511 u64 64) u128 128)⟩,⟨(R u68 Z361 68),Z2667,(R Z4855 u78 78),(R u68 Z361 68)⟩,⟨(R Z728 u47 47),(R u57 (R u27 Z3012 27) 57),(R (R Z5373 u90 90) u106 106),(R Z728 u47 47)⟩,⟨(R u27 Z1358 27),Z3729,(R (R Z6942 u46 46) u110 110),(R u27 Z1358 27)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2086 57),(R Z4498 u102 102),Z7780⟩,⟨Z459,(R u117 Z2744 117),(R (R Z4899 u78 78) u126 126),Z459⟩,⟨(R u1 Z814 1),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5678 u102 102) u126 126),(R u1 Z814 1)⟩,⟨(R u32 Z1562 32),Z3799,(R (R Z7159 u46 46) u110 110),(R u32 Z1562 32)⟩⟩,⟨⟨(R u68 Z164 68),(R (R Z2268 u48 48) u60 60),(R Z4714 u126 126),(R u68 Z164 68)⟩,⟨(R u4 Z561 4),(R u53 Z2820 53),Z5003,(R u4 Z561 4)⟩,⟨(R u68 Z1002 68),Z3420,(R (R Z5788 u106 106) u126 126),(R u68 Z1002 68)⟩,⟨Z1729,Z3878,(R (R Z7261 u46 46) u110 110),Z1729⟩⟩,⟨⟨(R u65 Z214 65),(R u112 (R u111 Z2487 111) 112),(R (R (R Z4787 u78 78) u90 90) u102 102),(R u65 Z214 65)⟩,⟨Z653,Z2892,Z5053,Z653⟩,⟨(R Z1178 u85 85),Z3613,Z6901,(R Z1178 u85 85)⟩,⟨(R u4 Z1834 4),(R Z4035 u78 78),(R (R Z7430 u46 46) u110 110),(R u4 Z1834 4)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2003 u47 47),Z4238,Z7580⟩,⟨(R u68 Z371 68),(R u124 Z2697 124),(R (R Z4863 u78 78) u106 106),(R u68 Z371 68)⟩,⟨Z733,(R u124 (R u122 Z3092 122) 124),(R (R (R Z5406 u90 90) u114 114) u126 126),Z733⟩,⟨(R u27 Z1367 27),Z3737,Z7004,(R u27 Z1367 27)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z2151,(R (R Z4566 u106 106) u114 114),(R (R Z7807 u64 64) u128 128)⟩,⟨Z493,(R u53 Z2756 53),Z4928,Z493⟩,⟨Z917,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5704 u102 102),Z917⟩,⟨(R u27 Z1572 27),Z3830,Z7181,(R u27 Z1572 27)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R Z4741 u78 78) u106 106),(R u68 Z168 68)⟩,⟨(R u68 Z577 68),(R u117 Z2834 117),Z5011,(R u68 Z577 68)⟩,⟨(R u68 Z1013 68),Z3458,Z5813,(R u68 Z1013 68)⟩,⟨Z1765,Z3882,(R (R (R (R Z7289 u46 46) u64 64) u110 110) u128 128),Z1765⟩⟩,⟨⟨Z301,(R (R Z2581 u49 49) u58 58),(R (R (R Z4797 u78 78) u90 90) u126 126),Z301⟩,⟨(R (R Z675 u30 30) u46 46),Z2901,(R Z5266 u126 126),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1191 32),Z3620,(R (R Z6913 u46 46) u110 110),(R u32 Z1191 32)⟩,⟨(R u68 Z1848 68),(R Z4048 u78 78),Z7456,(R u68 Z1848 68)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u111 Z2014 111),(R Z4294 u90 90),(R (R Z7611 u64 64) u128 128)⟩,⟨(R u68 Z379 68),(R u53 Z2721 53),(R Z4872 u78 78),(R u68 Z379 68)⟩,⟨(R u111 Z750 111),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R Z5661 u102 102) u126 126),(R u111 Z750 111)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z3756,(R (R (R (R Z7033 u46 46) u64 64) u110 110) u128 128),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2198,Z4604,(R (R Z7819 u46 46) u110 110)⟩,⟨Z541,(R u117 (R u86 Z2783 86) 117),(R Z4941 u90 90),Z541⟩,⟨Z966,Z3339,Z5721,Z966⟩,⟨(R (R Z1604 u91 91) u96 96),Z3861,Z7193,(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u68 Z172 68),(R u112 (R u111 Z2432 111) 112),(R (R Z4772 u78 78) u102 102),(R u68 Z172 68)⟩,⟨(R u68 Z586 68),(R u117 Z2845 117),(R Z5020 u106 106),(R u68 Z586 68)⟩,⟨Z1129,Z3498,(R (R Z6744 u46 46) u110 110),Z1129⟩,⟨Z1808,(R Z3976 u78 78),Z7302,Z1808⟩⟩,⟨⟨Z330,(R Z2634 u49 49),(R (R Z4840 u78 78) u102 102),Z330⟩,⟨Z708,(R Z2909 u128 128),(R (R Z5352 u90 90) u102 102),Z708⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3684,Z6925,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u68 Z1860 68),Z4088,(R (R Z7464 u46 46) u110 110),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u112 Z2064 112),(R (R Z4307 u90 90) u126 126),(R (R Z7704 u64 64) u128 128)⟩,⟨(R u65 Z415 65),(R u53 Z2735 53),(R (R Z4893 u78 78) u114 114),(R u65 Z415 65)⟩,⟨(R u32 Z766 32),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u61 61),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u32 Z766 32)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3786,Z7077,(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z2239 u105 105) u123 123),(R (R Z4686 u114 114) u126 126),(R (R (R (R Z7845 u46 46) u64 64) u110 110) u128 128)⟩,⟨(R u4 Z551 4),(R u53 Z2810 53),(R Z4993 u102 102),(R u4 Z551 4)⟩,⟨(R u4 Z980 4),Z3355,(R (R Z5759 u106 106) u126 126),(R u4 Z980 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3874,(R (R Z7201 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R u112 (R u111 Z2436 111) 112),(R Z4779 u78 78),(R u65 Z202 65)⟩,⟨(R u45 Z603 45),(R Z2880 u64 64),(R (R Z5045 u114 114) u126 126),(R u45 Z603 45)⟩,⟨Z1163,Z3574,(R (R Z6838 u64 64) u128 128),Z1163⟩,⟨Z1817,(R Z4030 u78 78),Z7365,Z1817⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z2660 u113 113) u123 123),(R (R Z4848 u78 78) u102 102),(R u4 Z340 4)⟩,⟨Z716,(R u57 Z2928 57),(R (R Z5362 u90 90) u102 102),Z716⟩,⟨(R Z1312 u58 58),Z3719,Z6933,(R Z1312 u58 58)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z4116 u126 126),Z7490,(R u53 (R u45 Z1879 45) 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1949 u46 46),Z4220,Z7514⟩,⟨(R u68 Z365 68),Z2672,(R (R Z4857 u78 78) u126 126),(R u68 Z365 68)⟩,⟨(R Z729 u47 47),(R u57 Z3013 57),(R (R (R Z5380 u90 90) u106 106) u126 126),(R Z729 u47 47)⟩,⟨(R u27 Z1363 27),Z3732,(R (R Z6945 u64 64) u128 128),(R u27 Z1363 27)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u45 Z2089 45) 57),(R (R Z4505 u102 102) u126 126),(R (R (R (R Z7793 u46 46) u64 64) u110 110) u128 128)⟩,⟨Z462,(R (R u117 (R (R Z2752 u85 85) u113 113) 117) u125 125),(R Z4900 u78 78),Z462⟩,⟨(R u65 Z840 65),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5679 u102 102),(R u65 Z840 65)⟩,⟨(R u32 Z1563 32),Z3806,(R (R (R (R Z7169 u46 46) u64 64) u110 110) u128 128),(R u32 Z1563 32)⟩⟩,⟨⟨(R u68 Z165 68),(R u124 (R u112 Z2274 112) 124),(R Z4730 u126 126),(R u68 Z165 68)⟩,⟨(R u4 Z564 4),(R u53 Z2821 53),(R Z5006 u114 114),(R u4 Z564 4)⟩,⟨(R u68 Z1004 68),Z3427,(R Z5803 u114 114),(R u68 Z1004 68)⟩,⟨(R (R Z1760 u102 102) u106 106),Z3879,(R (R Z7264 u64 64) u128 128),(R (R Z1760 u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z219 65),(R u112 (R u111 Z2489 111) 112),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u65 Z219 65)⟩,⟨Z654,Z2895,(R Z5056 u126 126),Z654⟩,⟨(R Z1179 u85 85),Z3614,Z6902,(R Z1179 u85 85)⟩,⟨(R u4 Z1836 4),(R Z4036 u78 78),(R (R Z7440 u46 46) u110 110),(R u4 Z1836 4)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2004,(R Z4246 u126 126),Z7586⟩,⟨(R u68 Z373 68),(R u124 Z2709 124),(R (R Z4864 u78 78) u106 106),(R u68 Z373 68)⟩,⟨(R u111 Z744 111),(R u124 (R u122 Z3093 122) 124),(R (R Z5417 u90 90) u126 126),(R u111 Z744 111)⟩,⟨Z1394,Z3738,(R (R Z7005 u46 46) u110 110),Z1394⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z2157 u46 46) u58 58),(R (R Z4581 u106 106) u126 126),(R (R Z7808 u46 46) u110 110)⟩,⟨(R u27 Z512 27),(R u53 Z2758 53),Z4933,(R u27 Z512 27)⟩,⟨(R u27 Z935 27),Z3317,(R (R Z5707 u102 102) u126 126),(R u27 Z935 27)⟩,⟨(R u93 Z1593 93),Z3831,(R (R Z7184 u46 46) u110 110),(R u93 Z1593 93)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z4742 u78 78),(R u68 Z169 68)⟩,⟨(R u68 Z580 68),(R u117 Z2835 117),(R Z5012 u106 106),(R u68 Z580 68)⟩,⟨(R u68 Z1015 68),Z3467,(R Z5816 u126 126),(R u68 Z1015 68)⟩,⟨Z1776,Z3883,Z7294,Z1776⟩⟩,⟨⟨Z302,(R (R Z2585 u49 49) u58 58),(R (R Z4798 u78 78) u90 90),Z302⟩,⟨Z705,Z2904,Z5281,Z705⟩,⟨(R u86 Z1212 86),Z3671,(R (R Z6916 u64 64) u128 128),(R u86 Z1212 86)⟩,⟨(R u68 Z1851 68),Z4056,(R (R Z7457 u46 46) u110 110),(R u68 Z1851 68)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2030,(R Z4298 u90 90),(R (R Z7666 u64 64) u128 128)⟩,⟨(R u1 Z389 1),(R u53 Z2724 53),(R (R Z4874 u78 78) u126 126),(R u1 Z389 1)⟩,⟨Z752,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z5662 u102 102),Z752⟩,⟨(R u94 (R u93 Z1476 93) 94),Z3763,Z7038,(R u94 (R u93 Z1476 93) 94)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R Z2212 u47 47),Z4606,(R (R Z7833 u46 46) u110 110)⟩,⟨(R Z544 u91 91),(R u53 Z2807 53),(R Z4951 u90 90),(R Z544 u91 91)⟩,⟨(R Z967 u91 91),Z3341,(R Z5723 u126 126),(R Z967 u91 91)⟩,⟨(R u32 Z1611 32),Z3866,Z7195,(R u32 Z1611 32)⟩⟩,⟨⟨(R u68 Z173 68),(R u112 (R u111 Z2433 111) 112),(R Z4773 u78 78),(R u68 Z173 68)⟩,⟨(R u68 Z587 68),(R u117 Z2847 117),Z5025,(R u68 Z587 68)⟩,⟨Z1146,Z3540,(R (R Z6775 u46 46) u110 110),Z1146⟩,⟨Z1813,(R (R Z4004 u78 78) u102 102),(R (R Z7303 u46 46) u110 110),Z1813⟩⟩,⟨⟨Z332,(R Z2635 u49 49),(R (R (R Z4843 u78 78) u102 102) u114 114),Z332⟩,⟨Z710,(R Z2910 u128 128),(R (R (R Z5353 u90 90) u102 102) u106 106),Z710⟩,⟨(R u57 (R u27 Z1250 27) 57),Z3686,Z6927,(R u57 (R u27 Z1250 27) 57)⟩,⟨Z1865,(R Z4100 u114 114),(R (R Z7470 u46 46) u110 110),Z1865⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u112 Z2073 112),(R Z4310 u90 90),(R (R Z7711 u64 64) u128 128)⟩,⟨(R u65 Z418 65),(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z4894 u78 78),(R u65 Z418 65)⟩,⟨(R u112 Z791 112),Z3211,(R (R Z5671 u102 102) u106 106),(R u112 Z791 112)⟩,⟨(R u32 (R u27 Z1559 27) 32),Z3789,(R (R Z7078 u46 46) u110 110),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨(R u68 Z161 68),Z2242,(R Z4690 u114 114),(R (R (R (R Z7851 u46 46) u64 64) u110 110) u128 128)⟩,⟨(R u4 Z554 4),(R u53 Z2817 53),(R (R Z4996 u102 102) u114 114),(R u4 Z554 4)⟩,⟨(R u4 Z986 4),Z3357,(R Z5760 u106 106),(R u4 Z986 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z3875,(R (R Z7226 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R u112 (R u111 Z2437 111) 112),(R Z4780 u78 78),(R u65 Z206 65)⟩,⟨(R u45 Z612 45),(R Z2881 u64 64),Z5047,(R u45 Z612 45)⟩,⟨Z1165,Z3575,(R (R Z6865 u46 46) u110 110),Z1165⟩,⟨(R u4 Z1827 4),(R Z4032 u78 78),(R (R Z7369 u64 64) u128 128),(R u4 Z1827 4)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z2661 u113 113) u123 123),(R (R Z4849 u78 78) u106 106),(R u4 Z346 4)⟩,⟨Z717,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61),(R Z5364 u90 90),Z717⟩,⟨(R u27 Z1346 27),Z3721,Z6937,(R u27 Z1346 27)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z4118,Z7495,(R u53 (R u45 Z1885 45) 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10989 ok10989)
