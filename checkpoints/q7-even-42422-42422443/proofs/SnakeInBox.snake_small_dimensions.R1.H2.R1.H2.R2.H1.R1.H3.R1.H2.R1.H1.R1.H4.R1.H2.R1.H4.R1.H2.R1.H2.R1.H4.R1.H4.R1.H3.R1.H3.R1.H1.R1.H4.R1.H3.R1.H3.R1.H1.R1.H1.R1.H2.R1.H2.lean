import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33292 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457381) (lf 846764695037116448) (lf 155653)) (node (lf 774711505958748292) (lf 1035945568885194780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023109831) (lf 1144027563506303054) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 999889286625263628) (lf 614443) (lf 614443))) (node (node (lf 1384601) (lf 139646903238684) (lf 7674728343549600366652) (lf 1384601)) (node (lf 103915460059301) (lf 112156226453534) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920480632667160590) (lf 1022408384407977998) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023669) (lf 999889286759481358) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 102263507681338) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1135001672419590188) (lf 12550824099) (lf 12550824099)) (node (lf 16443449541) (lf 1130500274231050272) (lf 16443449541) (lf 16443449541)) (node (lf 1720444884832141374) (lf 7231916391796985692180) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 32437673631771) (lf 139646903238768) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 7600977394952135344186) (lf 33539064438813) (lf 33539064438813)) (node (lf 139653010940118) (lf 16846127166) (lf 139653010940118) (lf 139653010940118)) (node (lf 3522861) (lf 122060555862038) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1138823) (lf 3408249) (lf 122060555943968) (lf 1138823)) (node (lf 1384489) (lf 7517011996) (lf 1384489) (lf 1384489)) (node (lf 729161) (lf 7517012058) (lf 729161) (lf 729161)) (node (lf 9224444023323630321834) (lf 999902480764993548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 123154228576286) (lf 999917877820325958) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 117655261069342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 1022413882368851988) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007157) (lf 936826793187852302) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 1144026464464650316) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 7527109347266800336942) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 1022420480512458788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 120956211675156) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 927836086473162780) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 102262098313274) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 15235530972) (lf 15101321425) (lf 15101321425)) (node (lf 3309885) (lf 990883187821690906) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1155205) (lf 3408255) (lf 990906278237306916) (lf 1155205)) (node (lf 12416589993) (lf 1135001672419213342) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 1135033558256894052) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 7231790287708884205582) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 1008900883591462956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 1135033558256893982) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 1022405086409916438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7674521155976508391444) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371475) (lf 123154362794074) (lf 47830836371475) (lf 47830836371475)) (node (lf 101167016493206) (lf 1035923579323858990) (lf 101167016493206) (lf 101167016493206)) (node (lf 135804653068439) (lf 124809469280294) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293455) (lf 6789122477532624715798) (lf 3293455) (lf 3293455))) (node (node (lf 34636696870927) (lf 98963563118620) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 9372080998813587701818) (lf 1515697) (lf 1515697)) (node (lf 1892579) (lf 666609714825691148) (lf 1892579) (lf 1892579)) (node (lf 3293511) (lf 972862187813453850) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 102263507337244) (lf 990906279042613296) (lf 335889)) (node (lf 11745452171) (lf 1035926877187244062) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1022418279878557708) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 6936669404126758780942) (lf 16040714415) (lf 16040714415))) (node (node (lf 927837190347636870) (lf 927840488345157684) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124826914660876304) (lf 8264979109117012951084) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 1130500273828397082) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 720657308400746516) (lf 2056379) (lf 2056379))) (node (node (lf 3825410069) (lf 1135030260326170720) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 963869282344288308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905540248) (lf 1022425979412856888) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408159) (lf 7674674279463350894614) (lf 3408159) (lf 3408159))) (node (node (lf 123156108083344) (lf 1008918473160097820) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953940561512800755716) (lf 1035940071327170636) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 925799) (lf 990876589812301836) (lf 925799) (lf 925799)) (node (lf 3227993) (lf 999889287967440928) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548871) (lf 3457387) (lf 999902482107170848) (lf 548871)) (node (lf 1368103) (lf 123151745499164) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 1035945568885227606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 7231916387398939181068) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 95666571690014) (lf 122060556173372) (lf 1138699)) (node (lf 97318390243469) (lf 1135019264605519902) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1022425976594284558) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007219) (lf 6789194530728616263694) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 102263507779642) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 9371954890327439704108) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 1022424878290599968) (lf 14832672917) (lf 14832672917)) (node (lf 17114783967) (lf 999895884231999508) (lf 17114783967) (lf 17114783967))) (node (node (lf 50031738707979) (lf 112155286552604) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570810925) (lf 918836586081779770) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 1022435875822960708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 6936696432321592819738) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3506553) (lf 792723698531827748) (lf 1204363)) (node (lf 335911) (lf 1135033558256893980) (lf 335911) (lf 335911)) (node (lf 14027399365) (lf 1144040757645852762) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 7674728317161321299980) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 126452763508766) (lf 122060556337232) (lf 42334217805837)) (node (lf 26941189349391) (lf 6711623710) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 124804502372372) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 999906878945787918) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 113258623959118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 927837186790375470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 936838889090973732) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 990906277163565076) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 94564711235612) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705567) (lf 8486511182484352008250) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305049) (lf 6124958620587021942796) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 990888685379911706) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539327) (lf 828759092620623920) (lf 1105927)) (node (lf 3020251171) (lf 927837185984806942) (lf 3020251171) (lf 3020251171)) (node (lf 44535388872717) (lf 1144052852273938532) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 5682272792713718054926) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863553039) (lf 1135001673023848492) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071953480082866318) (lf 1144052852273938462) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 114912858316945) (lf 124804636590102) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781975) (lf 6493947549655459119124) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044749778950) (lf 8926396506) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135252279607446) (lf 7527109350565335220276) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061571222) (lf 1130506872374657072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227925) (lf 7969714098252183502870) (lf 3227925) (lf 3227925))) (node (node (lf 10551816850933027127310) (lf 927843783054671900) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1597507) (lf 963882476483821644) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 990873291277369356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359055) (lf 990899680496353306) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 9060433948) (lf 7674692312553558081592) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 918836583665713182) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1022425976460066828) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 990876589946519566) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 1035926879402246196) (lf 3288473615) (lf 3288473615)) (node (lf 11879686313) (lf 918828888695078956) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 1022424877887946778) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756220) (lf 990879888884105236) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5973155865) (lf 126452897726564) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648939) (lf 1008905279020679220) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547386998810) (lf 1022424880169648188) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3244321) (lf 990895282181341206) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1135019264605519900) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9298194953222417596492) (lf 1630279) (lf 1630279)) (node (lf 827433) (lf 6936696424625011425292) (lf 827433) (lf 827433)) (node (lf 3391835) (lf 6936768493214165762080) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 122056528609312) (lf 286739)) (node (lf 10847144907794660253702) (lf 138546787336220) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436416071) (lf 117655261184086) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 6936804511016068513804) (lf 2056431) (lf 2056431))) (node (node (lf 1812062219) (lf 112159246352414) (lf 122060286918718) (lf 1812062219)) (node (lf 103915460010125) (lf 113256409186334) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 124809334865934) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 999895883829346318) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1144016568860000314) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 1144008871808630828) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679371776148) (lf 1022435873407041568) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2089185) (lf 990893083023835156) (lf 2089185) (lf 2089185))) (node (node (lf 12483518602) (lf 6711132188) (lf 12483518602) (lf 12483518602)) (node (lf 12685107381) (lf 927843785336537146) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401054597152) (lf 1022435875957178438) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227961) (lf 7674566195271317061658) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1597587) (lf 3391869) (lf 6936804524210208047140) (lf 1597587)) (node (lf 3825606697) (lf 1144052852273938460) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1035951066443448416) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 990910674673270796) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098436) (lf 7516438535) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770743823) (lf 139646433181726) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 936830092997951508) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549813) (lf 999913476015652878) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182728842672787832836) (lf 117656670388310) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857884217955877012) (lf 9371873826633658515502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 124809335046180) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 18144022454295) (lf 1144008871808172060) (lf 18144022454295) (lf 18144022454295)) (node (lf 1432213954964602910) (lf 1035930175722520634) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101304993) (lf 990869992742436876) (lf 15101304993) (lf 15101304993)) (node (lf 3227973) (lf 990893083426488346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 8925724700) (lf 7231970450385677025328) (lf 581639)) (node (lf 3959775267) (lf 95665028186142) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 1022395190134030348) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735119) (lf 675618013592076302) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 1008901983103090734) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189365777) (lf 9371729710346070769708) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556881) (lf 1022435872735952918) (lf 123709085556881) (lf 123709085556881)) (node (lf 729145) (lf 7674539170375017906196) (lf 729145) (lf 729145))) (node (node (lf 14429642899) (lf 139646903238746) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 8264979113515059462196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 936845487771353136) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 6936714444521079078934) (lf 3211543) (lf 3211543))) (node (node (lf 53328528793617) (lf 102261292744732) (lf 53328528793617) (lf 53328528793617)) (node (lf 13624729795) (lf 9371909871923351961676) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 990874390789013516) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 990910675612794906) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 6711115783) (lf 990906279579484216) (lf 1646727)) (node (lf 59927477755949) (lf 1008908577555300382) (lf 59927477755949) (lf 59927477755949)) (node (lf 8707854109071898132620) (lf 138003474382860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 6936696425724523053070) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 918836587625283642) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 927836087949836332) (lf 3959857203) (lf 3959857203)) (node (lf 14832836819) (lf 1022435873004388378) (lf 14832836819) (lf 14832836819)) (node (lf 16980549821) (lf 6936714443421567451156) (lf 16980549821) (lf 16980549821))) (node (node (lf 14563877015) (lf 139646903238756) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486450842) (lf 9298167918430513791028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980386013) (lf 124809335242812) (lf 16980386013) (lf 16980386013)) (node (lf 3227941) (lf 122055857520662) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 1008919572671741980) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9372081008709192351820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7969714092754625363980) (lf 893003) (lf 893003)) (node (lf 3539291) (lf 990888685782564896) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 7969930276531855818784) (lf 1138821)) (node (lf 11745419427) (lf 123152819290140) (lf 11745419427) (lf 11745419427)) (node (lf 5973286981) (lf 1144031961552912470) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 846753699920838668) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 117653515780103) (lf 999913479639531588) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1144027563506122782) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1022401787740766228) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 7231970431693979353102) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1035940073407561804) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 9372080991117006307372) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854576788) (lf 138003608764448) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3227907) (lf 990895282047123476) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 139646432690204) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021037) (lf 8486466146488078221370) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212065) (lf 124809335406672) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 7674584209669826576410) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3506557) (lf 999902482375606308) (lf 106501)) (node (lf 11879653543) (lf 94564040146974) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 9371981940512506298464) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 5903624714399380570126) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552868493) (lf 139646903238686) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 7517011998) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 124809334915092) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 5903633724897170210836) (lf 974951) (lf 974951))) (node (node (lf 12147925139) (lf 1035945570965700694) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 8486511175887282241582) (lf 12416508055) (lf 12416508055)) (node (lf 122609976631447) (lf 1022425978204897318) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 7674539171474529533974) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121431) (lf 837768490630152220) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685025441) (lf 9298194943326812946490) (lf 12685025441) (lf 12685025441)) (node (lf 15101206689) (lf 6051198665889813790732) (lf 15101206689) (lf 15101206689)) (node (lf 3162439) (lf 7969840201240773361690) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 95666571690012) (lf 990895283926171696) (lf 1630343)) (node (lf 12550774955) (lf 918833285130780702) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 1022405085738827788) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911055) (lf 999881590177972238) (lf 16040911055) (lf 16040911055))) (node (node (lf 783705509597364358) (lf 95666438012974) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 810742498443296812) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229322190992) (lf 1022405086678351898) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 6051252713483388846100) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 123154362826848) (lf 2214797335) (lf 2214797335)) (node (lf 12416622761) (lf 8265060178308352278580) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438467608) (lf 124809469362224) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326231) (lf 7674638250666331865110) (lf 3326231) (lf 3326231))) (node (node (lf 87046200935750735069642768) (lf 1144016568389681180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505150531) (lf 1135019264605634636) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584145509) (lf 6936669403027247153164) (lf 7584145509) (lf 7584145509)) (node (lf 3408215) (lf 6789140497428692369440) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646725) (lf 8926396444) (lf 936852081955291196) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1135009369000722462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1022399588314824718) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 990879888481452046) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 102263507599418) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 9298122878036193493036) (lf 12148170899) (lf 12148170899)) (node (lf 14832787605) (lf 138003608715290) (lf 14832787605) (lf 14832787605)) (node (lf 9335178535360133824700) (lf 747678906165018644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416458905) (lf 138546787516421) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1035926877858742324) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 124807723647038) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211559) (lf 999907978994302998) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044227608580) (lf 1135020364117164060) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486189767) (lf 113257214591054) (lf 127007486189767) (lf 127007486189767)) (node (lf 909387) (lf 738667308863750156) (lf 909387) (lf 909387)) (node (lf 3473761) (lf 7674674284960909033504) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 7674692299359418548256) (lf 548869)) (node (lf 810740302977712260) (lf 117655261069340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7896134315035445444742) (lf 1135020364117442638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 747674508118507532) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646745) (lf 139647037456412) (lf 7969876248729490063420) (lf 1646745)) (node (lf 95119232770189) (lf 1008918473160097822) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609573945547) (lf 1022413881966198798) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056437) (lf 6936723447322287325198) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 102263641899066) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1144008871808548908) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 1022418281220735008) (lf 14564237461) (lf 14564237461)) (node (lf 1720444884832075838) (lf 7674638249566820237332) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 50029859676187) (lf 139646433361927) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 918836584605384762) (lf 68723570860077) (lf 68723570860077)) (node (lf 139653010940110) (lf 16846143550) (lf 139653010940110) (lf 139653010940110)) (node (lf 3457327) (lf 6051252716781923729434) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204359) (lf 3424633) (lf 7674593222366639472676) (lf 1204359)) (node (lf 2751782949) (lf 138546787418140) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 138546787418202) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 936825693676224524) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 123154362794014) (lf 122060556255302) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1135024762163740702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 1130500273425743892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1024117) (lf 972855590743687182) (lf 1024117) (lf 1024117))) (node (node (lf 14161207443) (lf 963883578881130574) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 837765194913890350) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 124805576114212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 122055723302932) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 963864884028997660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135011022429913260) (lf 1135009369000984634) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025113761) (lf 16846143708) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211583) (lf 6936768489915630878746) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1220741) (lf 3441023) (lf 122060555976740) (lf 1220741)) (node (lf 828759099802173604) (lf 1144008871808172062) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 927853687049044106) (lf 1144040757645852772) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 7674512145478718750734) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891648401540) (lf 94566926286892) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 792729753094504590) (lf 1144040757645852702) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 101553901350691461164236816) (lf 1022407285433204758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256524826167014998022) (lf 8926298202) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135252279705766) (lf 9298194936729743179822) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804116066455) (lf 1022418282294476848) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326223) (lf 6936696430122569564182) (lf 3326223) (lf 3326223))) (node (node (lf 34636696838159) (lf 1135006070465789980) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 927853680941187148) (lf 1515681) (lf 1515681)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (node (lf 3342663) (lf 120956614328346) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 112159246352412) (lf 999913478297354288) (lf 598033)) (node (lf 12550758563) (lf 98963563118622) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 1022420478901846028) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856716849) (lf 693632412101591054) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 98964972716084) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 837764095402262572) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1022418280818081818) (lf 6107586627) (lf 6107586627)) (node (lf 2072701) (lf 7231844334202947633172) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1135030260460388448) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 963869283820683316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 1022431476971077688) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522847) (lf 990893083158052886) (lf 3522847) (lf 3522847))) (node (node (lf 2617548835) (lf 112156897542172) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 112157703045196) (lf 13758931139) (lf 13758931139)) (node (lf 7584145449) (lf 999883789067042828) (lf 7584145449) (lf 7584145449)) (node (lf 3277145) (lf 6494001599448057430048) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 936836688792502304) (lf 155659)) (node (lf 10846892702916925472774) (lf 6711623708) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466157489704943750) (lf 117655261102166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 1006739467) (lf 98965106622494) (lf 120960238354494) (lf 1006739467)) (node (lf 130304007577765) (lf 1144026463994478622) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945487) (lf 936826794463068174) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056439) (lf 6936768483318561112078) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 102262098051079) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 1035922479141126188) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482261) (lf 1022425977802244128) (lf 16443482261) (lf 16443482261)) (node (lf 17114718431) (lf 6936804515414115024916) (lf 17114718431) (lf 17114718431))) (node (node (lf 102264984453258) (lf 117653515780124) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810909) (lf 9371864826031473524794) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556769360) (lf 124809335308356) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424565) (lf 720660606935629850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7674638258362913259556) (lf 1335435)) (node (lf 3288670245) (lf 1144040757645852700) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 138546787516506) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 990900779068473356) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 126452897726494) (lf 122060556402776) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 126450683035678) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 1022424877485293588) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 7969885230639977381902) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1035941173053407310) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8486430111093989425198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1022431475628900388) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 999913476418306068) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799962132) (lf 1035922479140667420) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 69823216607263) (lf 1008908578629353530) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890961569) (lf 6493893502061884063756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 999895884634652698) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 9059942405) (lf 990893084902883376) (lf 122887)) (node (lf 3959791659) (lf 963865983540641822) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386436) (lf 1135033558256975974) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 5903633721598635327502) (lf 8523735143) (lf 8523735143))) (node (node (lf 43433863667727) (lf 1144008872278605868) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 6641611587432091074604) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085573321) (lf 1022424877619511318) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 6789095454835348815892) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 7516930055) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135251876954262) (lf 7600896326860307644468) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076770979996205891734) (lf 1022424879364341808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277077) (lf 990879889018322966) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850382935736334) (lf 963872580610506780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4765294659) (lf 963882477154910284) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 999880490532110348) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 990900780007997466) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187975) (lf 123151744991239) (lf 990895284463042616) (lf 1187975)) (node (lf 33538393350181) (lf 927843783054671902) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 1022431474018287628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 999883789201260558) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 98964972896308) (lf 5435957263) (lf 5435957263)) (node (lf 11879686289) (lf 918828889500385324) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 1022425977399590938) (lf 1728659) (lf 1728659)) (node (lf 1711436586065690684) (lf 999887088138846228) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10268893333) (lf 8926396516) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 98963563429940) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 936852083230507068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277089) (lf 999902481436082198) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 1144026463994478620) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 9371981929517390020684) (lf 56630687883331) (lf 56630687883331)) (node (lf 925769) (lf 720652910354235404) (lf 925769) (lf 925769)) (node (lf 3440987) (lf 792721499508572192) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 7969876233336327274528) (lf 548883)) (node (lf 11745435815) (lf 139646433181724) (lf 11745435815) (lf 11745435815)) (node (lf 5973286983) (lf 1144031961552814166) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7674674273965792755724) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 113258757996574) (lf 14899970110) (lf 9597722763)) (node (lf 130304812884133) (lf 1035941170838618142) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439694991) (lf 138003474399246) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056419) (lf 7305739393590442262542) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 1008918475777507404) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 1035922479812231212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 124809335013408) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2072801) (lf 846758097967349780) (lf 2072801) (lf 2072801))) (node (node (lf 102264984453258) (lf 126450682544156) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107373) (lf 9298086856935755857978) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 124809335324742) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277113) (lf 7969714100451206758426) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3416479) (lf 990893084097576996) (lf 1597603)) (node (lf 401449) (lf 810742494416699422) (lf 401449) (lf 401449)) (node (lf 5302231115) (lf 123152819322976) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 122060555780108) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743115) (lf 9060614174) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 123152013983774) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 1022431474555158548) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 990910674807488526) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 117656804606038) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 963865985285799982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 124809469263908) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 6493947550754970746902) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454287) (lf 918829986595848220) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685090993) (lf 102262098395194) (lf 12685090993) (lf 12685090993)) (node (lf 15101272273) (lf 999877191997177868) (lf 15101272273) (lf 15101272273)) (node (lf 3260741) (lf 999900282681229338) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 9059942428) (lf 7305757426680649449520) (lf 1171591)) (node (lf 3959775243) (lf 1135002771930857502) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 1022398488668962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 7674521152677973508110) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044590043142) (lf 95666437914670) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62125695688749) (lf 6862999537914772619308) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322191048) (lf 124809334931478) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693418338862694456) (lf 7969687075554907602964) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 963853893275631750) (lf 123152013983749) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 837768494254080052) (lf 1515701) (lf 1515701)) (node (lf 6510288983) (lf 1022435874480783408) (lf 6510288983) (lf 6510288983)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777241) (lf 1035930175722176540) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 1008918473160212556) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 5903651734897633214476) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260753) (lf 999917874867535898) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187973) (lf 9060515868) (lf 990910677626060856) (lf 1187973)) (node (lf 33538124849165) (lf 102261292744734) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 124809469067276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 720654009865863182) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 927843786745823290) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 927836088755142700) (lf 1482931) (lf 1482931)) (node (lf 14564352197) (lf 124809334964250) (lf 14564352197) (lf 14564352197)) (node (lf 16980484317) (lf 7231862348601457147924) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780629) (lf 139647037456484) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486385306) (lf 9371954894725486215220) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353229) (lf 138003474776124) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 7674728322658879438870) (lf 3260709) (lf 3260709))) (node (node (lf 55528894341157) (lf 113256409186332) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 963883576666538062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 990879888347234316) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 999895885037305888) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 990906277968871456) (lf 1204357)) (node (lf 15503515811) (lf 1135030259721961500) (lf 15503515811) (lf 15503515811)) (node (lf 598085) (lf 123152819290202) (lf 598085) (lf 598085)) (node (lf 2056395) (lf 7674692288364302270476) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 117656804573214) (lf 990906280519008326) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 117653784674334) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606491791) (lf 1022405086275698708) (lf 131406606491791) (lf 131406606491791)) (node (lf 1859763) (lf 7674692289463813898254) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 112159112429644) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 7600869301964008489006) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 1022408385884373028) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 999902481301864468) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477275) (lf 810742494416699420) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685058221) (lf 963872582355566650) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 124809469624400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 990882088310046746) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3539325) (lf 936838887815757860) (lf 172037)) (node (lf 12416524455) (lf 94564711235614) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1135030259722092640) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 6124985643284297842702) (lf 16980484269) (lf 16980484269))) (node (node (lf 774698310208405636) (lf 139647037456414) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 138546787418142) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 138003474448404) (lf 62128917192777) (lf 62128917192777)) (node (lf 974935) (lf 6789077440436839301140) (lf 974935) (lf 974935))) (node (node (lf 12147957909) (lf 1035945571099918422) (lf 12147957909) (lf 12147957909)) (node (lf 16577405095) (lf 1008901981559586862) (lf 16577405095) (lf 16577405095)) (node (lf 118211661586583) (lf 1022431475763118118) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 990876590483390486) (lf 3211535) (lf 3211535))) (node (node (lf 34636831121423) (lf 1008905279020367900) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548465) (lf 9371981919621785370682) (lf 1548465) (lf 1548465)) (node (lf 8302034753247350751392) (lf 6493920523659648335884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211591) (lf 990895282449776666) (lf 3211591) (lf 3211591)))) (node (node (node (lf 139271) (lf 98964972404764) (lf 999902483180912688) (lf 139271)) (node (lf 11611234443) (lf 963869282075574302) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 5903651735997144842254) (lf 16040911023) (lf 16040911023))) (node (node (lf 927820697673220230) (lf 1135002772535476270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11216124826914795126824) (lf 9297969755648862617644) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1008921229322158224) (lf 1022407285701640218) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007675) (lf 6493974571253223391252) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1035951068658057312) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9371864822732938641460) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 1022420481854636088) (lf 15101272279) (lf 15101272279)) (node (lf 3490077) (lf 990888685111476246) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164884652056) (lf 927853678659469340) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953832472922519257092) (lf 1144026463994593356) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843877) (lf 693631312589963276) (lf 843877) (lf 843877)) (node (lf 3424599) (lf 6936714450018637217824) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 7516422151) (lf 972880879511126076) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1144016568389681182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 1022401787338113038) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811059) (lf 999887087736193038) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 102263641817146) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 9371909854331165917228) (lf 1532083) (lf 1532083)) (node (lf 14832836805) (lf 1022407286104293408) (lf 14832836805) (lf 14832836805)) (node (lf 2089087) (lf 6789194534027151147028) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 138547391594608) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 1135006070466281524) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 114355853721662) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 990906277297782806) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499043) (lf 1144027563506122780) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 1008919573745631310) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355)) (node (lf 3490145) (lf 7969822190140798730272) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 7969840204539308245024) (lf 90119)) (node (lf 810742502000967812) (lf 1135024762163740700) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 1144027563506401358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 6936768482219049484300) (lf 1958125) (lf 1958125))) (node (node (lf 1646761) (lf 94566925828126) (lf 990906279847919676) (lf 1646761)) (node (lf 103915460059277) (lf 1035940071326973982) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 1022418280012775438) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007267) (lf 7305658328797149446158) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1035930177802911802) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1008900881242652716) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 1022420480244023328) (lf 16443449493) (lf 16443449493)) (node (lf 14093884496544902529086) (lf 7969786154746709934100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738724379) (lf 139647037456496) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 8265060181606887161914) (lf 68723570860061) (lf 68723570860061)) (node (lf 139652943757518) (lf 1022425980218163268) (lf 139652943757518) (lf 139652943757518)) (node (lf 3244337) (lf 6493974574551758274586) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3449251) (lf 6789194542823244169252) (lf 1335431)) (node (lf 3288670247) (lf 139646433263644) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 139646433263706) (lf 14027399367) (lf 14027399367)) (node (lf 7584194661) (lf 120955674804236) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 8926298142) (lf 990910679236673616) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1144031961552699422) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1022418280415428628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958565) (lf 120955809021966) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 963883579015348302) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 837765195719196718) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 1022424878559035428) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 94564040146972) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576082975) (lf 1144016568389943354) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101321377) (lf 5682236762817187397644) (lf 15101321377) (lf 15101321377)) (node (lf 3244351) (lf 792718200973688858) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1351813) (lf 3473791) (lf 6936768496512700645414) (lf 1351813)) (node (lf 1400875) (lf 837765192095219742) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 138546787516516) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 990873291411587086) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 94566926385196) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866342) (lf 138546787516446) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 114912858317001) (lf 1022418280549646358) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783959) (lf 990874391325884436) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517438318590189256710) (lf 9060515930) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252279705750) (lf 1135002771931398190) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798002144061571270) (lf 846773493613166640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 720658407912374294) (lf 3178773) (lf 3178773))) (node (node (lf 10551681742394114621454) (lf 1144013269854748700) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1450145) (lf 9298086866831360507980) (lf 1450145) (lf 1450145)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747)) (node (lf 3375437) (lf 122056125956122) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335897) (lf 113258623778844) (lf 990910677089189936) (lf 335897)) (node (lf 12550758539) (lf 1135006070465789982) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 124803965501452) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194641) (lf 7674539167076483022862) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140973581) (lf 98964972798004) (lf 1140973581) (lf 1140973581)) (node (lf 11879702697) (lf 837764096207568940) (lf 11879702697) (lf 11879702697)) (node (lf 6107586579) (lf 1022420479841370138) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 7674566191972782178324) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825475609) (lf 1144037459715145824) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 9298122882434240004148) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064394) (lf 1022435875017654328) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3178785) (lf 846759197478977558) (lf 3178785) (lf 3178785))) (node (node (lf 11208532131) (lf 1035940071326973980) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 1144026463994675276) (lf 13758963909) (lf 13758963909)) (node (lf 843817) (lf 6493974566855176880140) (lf 843817) (lf 843817)) (node (lf 3342681) (lf 6789149504627947126816) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 972865486348337184) (lf 286731)) (node (lf 88859811084653856798556166) (lf 126450683035676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1008923971792142422) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 990888684440387596) (lf 1941675) (lf 1941675))) (node (node (lf 1812045835) (lf 102263507337246) (lf 122059749982270) (lf 1812045835)) (node (lf 103915728511117) (lf 113255738097694) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1022431474152505358) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023651) (lf 792711603903922190) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 102263641997370) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 94565517000748) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 1022431475360464928) (lf 16443285653) (lf 16443285653)) (node (lf 1148555360443678942) (lf 7674674278363839266836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403070090) (lf 6040043548) (lf 10403070090) (lf 10403070090)) (node (lf 68723570745373) (lf 8265069188806141919290) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769312) (lf 124809469526084) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178809) (lf 7231844337501482516506) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3219847) (lf 990888686051000356) (lf 1597579)) (node (lf 3825541157) (lf 138546787516444) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 139646433362010) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 990906276626694156) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 7516438533) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 7516930078) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1130511268542185492) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 990900779202691086) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465171) (lf 113258624057422) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 927837188266770478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 936838890701586468) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 990910675210141716) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962124) (lf 94565516541980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1432179320012783646) (lf 9298167921729048674362) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305041) (lf 639588117061419020) (lf 15101305041) (lf 15101305041)) (node (lf 3178821) (lf 6936804518712649908250) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 9060515845) (lf 999900284157624368) (lf 188423)) (node (lf 3020251147) (lf 95663551791134) (lf 3020251147) (lf 3020251147)) (node (lf 12249124497688531386380) (lf 1144040757645934694) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 6493929531958414721038) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 963865986695086126) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071952929991475342) (lf 783720899873718316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085573265) (lf 1022425977131155478) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023639) (lf 6936669407425293664276) (lf 2023639) (lf 2023639))) (node (node (lf 118207768879251) (lf 9060614234) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7896044232040197341236) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 936845486160740400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293461) (lf 999887088273063958) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 102260621656092) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 963882477960216652) (lf 13356277955) (lf 13356277955)) (node (lf 6912794663) (lf 5903633720499123699724) (lf 6912794663) (lf 6912794663)) (node (lf 3457359) (lf 990906277566218266) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 6711115781) (lf 936849882932035640) (lf 1253511)) (node (lf 26941055082509) (lf 963872580610506782) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1022435872064864268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 6125039686479826386958) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 1135006071070359604) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 9298077842039919706156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 1022431474957811738) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 6493992585651732906004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 9060614244) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 1135006070466101300) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 1022431477239513148) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178789) (lf 936831191234363414) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 963883575726948380) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1135019264605814860) (lf 56630687948871) (lf 56630687948871)) (node (lf 925737) (lf 7231844329804901122060) (lf 925737) (lf 925737)) (node (lf 3473755) (lf 7231916398394055458848) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 990899680899006496) (lf 548899)) (node (lf 127005338443943) (lf 123152013983772) (lf 127005338443943) (lf 127005338443943)) (node (lf 598087) (lf 1035945569556414550) (lf 598087) (lf 598087)) (node (lf 1958059) (lf 990893082486964236) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 117653515780101) (lf 999907982081310788) (lf 10403029131)) (node (lf 130303739076749) (lf 113257214492702) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491847) (lf 124809469083662) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056403) (lf 7674674275065304383502) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 112156897542149) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1135001672419770412) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098997070428668052) (lf 138003474546720) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17047716064) (lf 7674692292762348781588) (lf 17047716064) (lf 17047716064))) (node (node (lf 102264984453258) (lf 7516438556) (lf 102264984453258) (lf 102264984453258)) (node (lf 16980091067) (lf 963872580879171642) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212121) (lf 124809469542470) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309881) (lf 990879889286758426) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 846766894060372004) (lf 7158066364012550996100)) (node (lf 466985) (lf 837764092583575582) (lf 466985) (lf 466985)) (node (lf 6107537483) (lf 1144037459110953056) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 5534689832924518449166) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787531) (lf 138547391594526) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 123152819290142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412305) (lf 1130517865612050452) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023543) (lf 999917874062229518) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 117656670470230) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416606375) (lf 9371909855430677545006) (lf 12416606375) (lf 12416606375)) (node (lf 135804250415255) (lf 1022413883576811558) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 6936669408524805292054) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121435) (lf 95664222879772) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685090977) (lf 1144016568390025274) (lf 12685090977) (lf 12685090977)) (node (lf 123709622460577) (lf 5682263784414951669772) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293509) (lf 846761396502233114) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 94566925828124) (lf 7674692308155511570480) (lf 1237127)) (node (lf 11745468587) (lf 1144009971319816222) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1022399588180606988) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 7969669057857863204878) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 95666572132398) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688745) (lf 7896017206044386557996) (lf 62125695688745) (lf 62125695688745)) (node (lf 8265082710607389065360) (lf 138003474464790) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1024123) (lf 990876590349172756) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 123154228609120) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 9297996781644673400884) (lf 1515689) (lf 1515689)) (node (lf 6510288969) (lf 124809335144496) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 6936768487716607623190) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777233) (lf 102262098051100) (lf 53328528777233) (lf 53328528777233)) (node (lf 8338874188302428700867) (lf 112156897656908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108012517094375590) (lf 6493947545257412608012) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 122060555894810) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253509) (lf 126450682527751) (lf 122060556140600) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1035930175722176542) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 138003608600588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 7674566188674247294990) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 963872583764852794) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 963864884968865836) (lf 12550840499) (lf 12550840499)) (node (lf 14564352149) (lf 138003474497562) (lf 14564352149) (lf 14564352149)) (node (lf 16980484285) (lf 7674584206371291693076) (lf 16980484285) (lf 16980484285))) (node (node (lf 12416393365) (lf 126452897808486) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1035926877187637300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 124809469460540) (lf 138553499295948) (lf 138553499295948)) (node (lf 3309861) (lf 7674737329858134196246) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 1035941170838618140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 8486466157483194499150) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 999887087601975308) (lf 909411) (lf 909411)) (node (lf 3375457) (lf 6936804522011184791584) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 999913477223612448) (lf 1335429)) (node (lf 15503581351) (lf 1144037459110920220) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 1144037459110920282) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 7969840193544191967244) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 8926216222) (lf 999913479773749318) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 117654455762974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 1022407285298987028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 990895281644470286) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1135019265209892940) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 810743597149618222) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 936830091722735636) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 837764092583575580) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 1008908577555562554) (lf 16980091061) (lf 16980091061)) (node (lf 15101321433) (lf 124809335472216) (lf 15101321433) (lf 15101321433)) (node (lf 3506491) (lf 999889287564787738) (lf 3506491) (lf 3506491)))) (node (node (node (lf 303109) (lf 3359103) (lf 972867685371592740) (lf 303109)) (node (lf 11879653541) (lf 1035922479140667422) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1144037459111051360) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6493920524759159963662) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 783720902088310828) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 139646433263646) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 124809469132820) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 6936651393026784149524) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 117656670568534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 9371954891426951331886) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068487) (lf 1022435873809694758) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 999883789738131478) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 98962757812252) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 1135009369001164858) (lf 1548449) (lf 1548449)) (node (lf 827491) (lf 6789068428839538032652) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 999902481704517658) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335877) (lf 98959536390151) (lf 936845484885524528) (lf 335877)) (node (lf 11745452195) (lf 98962086723614) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 1022408384273760268) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718415) (lf 6125012664882062114830) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 9371756731943835041836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008921229187940496) (lf 1022408385213284378) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2072827) (lf 6789122476433113088020) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 123154228707424) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 927840486801653812) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 124806918291512) (lf 14564384969) (lf 14564384969)) (node (lf 3522845) (lf 999895884366217238) (lf 3522845) (lf 3522845))) (node (node (lf 10625756950164884619280) (lf 963882476215304220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681079912863791333380) (lf 1008918474234003532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040457) (lf 7674539165976971395084) (lf 6913040457) (lf 6913040457)) (node (lf 3490135) (lf 738678303980027936) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384593) (lf 138547391594524) (lf 120958896029756) (lf 1384593)) (node (lf 97318390292645) (lf 927853678659469342) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364581849158054887438) (lf 1022405085873045518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 679987) (lf 6493992582353198022670) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1008908580038639674) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 94564711612460) (lf 1466531) (lf 1466531)) (node (lf 16443482329) (lf 1022408385615937568) (lf 16443482329) (lf 16443482329)) (node (lf 1720444884832141422) (lf 6936768486617095995412) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 138546787516423) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504349) (lf 1144013269855240244) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579599) (lf 124808529051710) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375405) (lf 999913476552523798) (lf 3375405) (lf 3375405))) (node (node (lf 99517413531813) (lf 1008923970718318620) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 9371954909019137376334) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 7674584201973245181964) (lf 811083) (lf 811083)) (node (lf 3514795) (lf 990893083829141536) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3391851) (lf 990895282852429856) (lf 155655)) (node (lf 810742502202318980) (lf 1144031961552699420) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 117654455795798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 792710504392294412) (lf 1941731) (lf 1941731))) (node (node (lf 7379454317793767374980) (lf 94567060045854) (lf 990910677894496316) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 112157702848542) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 1022424877082640398) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007251) (lf 7674593210272011567118) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 102262098051077) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 9298167914032467279916) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482309) (lf 124805307678752) (lf 16443482309) (lf 16443482309)) (node (lf 17114783983) (lf 990888684977258516) (lf 17114783983) (lf 17114783983))) (node (node (lf 50031738740763) (lf 1144052852743716988) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661785629) (lf 8486421110491804434490) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 1022431477776384068) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 6789122479731647971354) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3473785) (lf 6936768495413189017636) (lf 1597575)) (node (lf 3825541159) (lf 126451354222620) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 126451354222682) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 122055186432012) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 9060515870) (lf 999917878491414608) (lf 1155085)) (node (lf 26941189349415) (lf 123151745499166) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 1022420479438716948) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958517) (lf 122055320649742) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 113256409186309) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 9371864819434403758126) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1022425978070679588) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 990900779605344276) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477261) (lf 1008900880973791260) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705583) (lf 1008908577824047162) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 5903597691702104670220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 7969786158045244817434) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1613957) (lf 3506559) (lf 6936804530807277813808) (lf 1613957)) (node (lf 3154485291) (lf 918829986595848222) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 139646433362020) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 999880490666328078) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789811215) (lf 94565516541959) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 139646433361950) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573325) (lf 1022420479572934678) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089207) (lf 5903651739295679725588) (lf 2089207) (lf 2089207))) (node (node (lf 10256777027746147745798) (lf 7516930053) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 1144009971320356910) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 1022420481317765168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195157) (lf 7674566193072293806102) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850933027127318) (lf 918836583665713180) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103366442483872) (lf 9371873843126332932172) (lf 103366442483872) (lf 103366442483872)) (node (lf 6778560549) (lf 7969660049559096819724) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 7674728324857902694426) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598041) (lf 8926216220) (lf 122060556075056) (lf 598041)) (node (lf 6862972516324592599178) (lf 1144013269854748702) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1022424876948422668) (lf 130305886822541) (lf 130305886822541)) (node (lf 7583965233) (lf 7969687072256372719630) (lf 7583965233) (lf 7583965233))) (node (node (lf 2214731791) (lf 98962757812231) (lf 2214731791) (lf 2214731791)) (node (lf 11879702673) (lf 9297996777246626889772) (lf 11879702673) (lf 11879702673)) (node (lf 1761491) (lf 137999044558874) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347516) (lf 7969714097152671875092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972959257) (lf 126452763508836) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 9371909858729212428340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547387064346) (lf 124809335210040) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3211553) (lf 7674692293861860409366) (lf 3211553) (lf 3211553))) (node (node (lf 11476967587) (lf 112157702848540) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1035940071998275660) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 925797) (lf 6789122472035066576908) (lf 925797) (lf 925797)) (node (lf 3359067) (lf 6789194540624220913696) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 120957016981536) (lf 548875)) (node (lf 10847144904496058220550) (lf 7516930076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528773) (lf 9371954913417183887446) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 999895883695128588) (lf 1958115) (lf 1958115))) (node (node (lf 2885787659) (lf 102263641554974) (lf 120960775290942) (lf 2885787659)) (node (lf 130304007577741) (lf 1008919572671741982) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439695047) (lf 1022435872199081998) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023635) (lf 7674638246268285353998) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1135009369605242938) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 1135001672419672108) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 1130517866417356832) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2089213) (lf 7969822183543728963604) (lf 2089213) (lf 2089213))) (node (node (lf 12483518610) (lf 123151745007644) (lf 12483518610) (lf 12483518610)) (node (lf 11658900734476825231388) (lf 8486430117691059191866) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 193520556703776) (lf 1022431477910601798) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211577) (lf 7305631313796454940698) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3375485) (lf 999895885305741348) (lf 1335443)) (node (lf 335909) (lf 139646433361948) (lf 335909) (lf 335909)) (node (lf 972891882211819716) (lf 1144052852273938522) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693645) (lf 999913475881435148) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 8926396446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 138546787336222) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 1022425976996937748) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072821) (lf 990906276760911886) (lf 2072821) (lf 2072821))) (node (node (lf 83417800140907063963435012) (lf 1135020364721520718) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 9298086850338686091310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1022435873675477028) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 122060555845652) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799912972) (lf 1135001672419213340) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1432213954964701214) (lf 9371954898024021098554) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123709890896033) (lf 7674485122781442850828) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195205) (lf 7674674281662374150170) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 126452897726469) (lf 846773491130138672) (lf 319495)) (node (lf 3959808043) (lf 1035923578652311582) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1144052852273938544) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 6936651389728249266190) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 1008901982968873006) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 9297942734051098345516) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1022431474689376278) (lf 123709085556937) (lf 123709085556937)) (node (lf 974905) (lf 693635710636474388) (lf 974905) (lf 974905))) (node (node (lf 14429659287) (lf 138547391594586) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 837768492777685044) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 1022431476434206768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 6789140491931134230550) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 1008908577555300380) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 6936651388628737638412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 999913476820959258) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384583) (lf 8926298140) (lf 7674728341350577111096) (lf 1384583)) (node (lf 33538393350157) (lf 102260621656094) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 124809334849548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 918836587491065914) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 9371864818334892130348) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130517866014703642) (lf 14430134419) (lf 14430134419)) (node (lf 16980549853) (lf 6789140490831622602772) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416393367) (lf 138547391594596) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450858) (lf 1144013269855060020) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101305037) (lf 1022435875286089788) (lf 15101305037) (lf 15101305037)) (node (lf 3195173) (lf 120956345892886) (lf 3195173) (lf 3195173))) (node (node (lf 12013887651) (lf 113255738097692) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1144026463994773580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421)) (node (lf 3490139) (lf 7674638256163890004000) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 990900780410650656) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 1035951066443415580) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 1135024762163953750) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 999900281741705228) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 117656670355486) (lf 7969930296323065118788) (lf 11476770955)) (node (lf 130304812884109) (lf 1135020364117164062) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 1022399588717477908) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056371) (lf 999900281875922958) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 112159112331340) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1144008871808729132) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 124809469231136) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3195139) (lf 7969840197942238478356) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 138546786844700) (lf 18143888236565) (lf 18143888236565)) (node (lf 139100906021045) (lf 8265105217603160948794) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 1022435876628267088) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 999887088541499418) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3473789) (lf 990895283120865316) (lf 1089541)) (node (lf 11342766245) (lf 963864884028997662) (lf 11342766245) (lf 11342766245)) (node (lf 6107553867) (lf 1035951067114553440) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 5682263785514463297550) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 138547525812254) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 126450683117598) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 1022435872601735188) (lf 62127843434513) (lf 62127843434513)) (node (lf 1040503) (lf 122060555796494) (lf 1040503) (lf 1040503))) (node (node (lf 10268876947) (lf 117656804687958) (lf 10268876947) (lf 10268876947)) (node (lf 12416606359) (lf 95665028546606) (lf 12416606359) (lf 12416606359)) (node (lf 122609976631495) (lf 1022424878693253158) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 693636810148102166) (lf 3260685) (lf 3260685))) (node (node (lf 18144022421519) (lf 95665028186140) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548473) (lf 1035930176393625658) (lf 1548473) (lf 1548473)) (node (lf 15101272225) (lf 5903624713299868942348) (lf 15101272225) (lf 15101272225)) (node (lf 3342661) (lf 7674692296060883664922) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 95666437472284) (lf 7969840213335401267248) (lf 1368199)) (node (lf 11611234467) (lf 837768490630152222) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 1022401787203895308) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 990874390923231246) (lf 17114718439) (lf 17114718439))) (node (node (lf 113811198697611) (lf 1035923580733145134) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688721) (lf 8264952087519248678956) (lf 62125695688721) (lf 62125695688721)) (node (lf 941365585509941392) (lf 124809469149206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 999883789603913748) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 123152013983751) (lf 1677910037) (lf 1677910037)) (node (lf 1515673) (lf 918833286070501428) (lf 1515673) (lf 1515673)) (node (lf 6510288921) (lf 138003474677808) (lf 6510288921) (lf 6510288921)) (node (lf 3293463) (lf 792716001950433302) (lf 3293463) (lf 3293463))) (node (node (lf 10625473221738958618640) (lf 1135009369000722460) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 112157702963276) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6789095450437302304780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 6493992592248802672672) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384581) (lf 126452897726492) (lf 882808885621538876) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 102262098051102) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 1022398488803180558) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7969714093854136991758) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 963872583899070522) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 963864885774172204) (lf 12148170915) (lf 12148170915)) (node (lf 14832787653) (lf 124809469181978) (lf 14832787653) (lf 14832787653)) (node (lf 16980353213) (lf 990882087907393556) (lf 16980353213) (lf 16980353213))) (node (node (lf 14563877013) (lf 1135033558861054054) (lf 14563877013) (lf 14563877013)) (node (lf 1126002723126591642) (lf 98963563511860) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025162959) (lf 138003608993852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 990900779739562006) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 113257214492700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497987) (lf 963883577471844430) (lf 118210990497987) (lf 118210990497987)) (node (lf 1007727) (lf 6936714439023520940044) (lf 1007727) (lf 1007727)) (node (lf 3408225) (lf 828750296527601696) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 990910676015448096) (lf 1597573)) (node (lf 8486285992611741450374) (lf 126450683117596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 663625) (lf 126450683117658) (lf 663625) (lf 663625)) (node (lf 1663147) (lf 990895281510252556) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 9060433950) (lf 990910678565584966) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1035945568885194782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 1022408384810631188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056518695862450) (lf 999902480899211278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1135019265344110668) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 9297969756748374245422) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 1022418281489170468) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3416479) (lf 972858889278570516) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 918828887084204060) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 1035930175722438714) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 124809469689944) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 747682204699901978) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3383707) (lf 7674728330355460833316) (lf 565253)) (node (lf 12416524453) (lf 94565516541982) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 126451354222692) (lf 13893198019) (lf 13893198019)) (node (lf 138554371571884) (lf 666610814337318926) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7527046280383705464964) (lf 810742499852582956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 126451354222622) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901283135817486237712) (lf 1022401787874983958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 675621312126959636) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1135024762768031830) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 1135002771931299886) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 124809335062566) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 6493974572352735019030) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870935) (lf 1035926877187244060) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416589985) (lf 1144016568390123578) (lf 12416589985) (lf 12416589985)) (node (lf 843875) (lf 6936642381429482881036) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 936833390257618970) (lf 3260743) (lf 3260743)))) (node (node (node (lf 204817) (lf 98965106622492) (lf 122057602351152) (lf 204817)) (node (lf 12550791339) (lf 98962757812254) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1022413881831981068) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 6493947546356924235790) (lf 17114718383) (lf 17114718383))) (node (node (lf 927837190414786694) (lf 837768495663366196) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11216124826914795094032) (lf 7527109346167288709164) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1022413882771505178) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 6936696429023057936404) (lf 2089211) (lf 2089211))) (node (node (lf 2214797333) (lf 123154362925152) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 9298086853637220974644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1022424879901212728) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 6936804516513626652694) (lf 3359007) (lf 3359007))) (node (node (lf 10625756950164750401552) (lf 112156226453532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953940559313576148996) (lf 9371954907919625748556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040425) (lf 7969687071156861091852) (lf 6913040425) (lf 6913040425)) (node (lf 3178841) (lf 990882088712699936) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646737) (lf 138547525812252) (lf 122058407657532) (lf 1646737)) (node (lf 97318390292621) (lf 963882476215304222) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1022407284896333838) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111830139851395718072385586) (lf 7674584203072756809742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 1008908580172857402) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 94565516918828) (lf 1466515) (lf 1466515)) (node (lf 14832836757) (lf 1022413883174158368) (lf 14832836757) (lf 14832836757)) (node (lf 14093884496544902529086) (lf 792714902438805524) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 139646433361925) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9372080995515052818484) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160269340878) (lf 124809065988158) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457325) (lf 990910675344359446) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 117654455762972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 113257214672974) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 990882087370522636) (lf 811051) (lf 811051)) (node (lf 3375461) (lf 999900283083882528) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p33292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c28c51b9839e163a8dbc303060245628dac79f0f561fc2873c58f0fcf439c3f347db904a1f6a8d9c10b010d43be36d818521dd46c63d5879ea35f0b8c162483d85c60b2237fc83d0f2e1b5c37f867706bd46b6875882ea35713842b351a98db6061c2b451a790661fda3e4c82f107e1f228d2c6bd0c961bf28d1c0fd01b5468612f9150a2ab1fec8aa519f84be45da8cecf21034a403a89ac2fb2269466e21c846aa3331dac8cbc72b00d11e4640e87908f2b1fcc3ca519589c214828c4c55b2311459e3229166a327191437e48099012180a38fc71f106146462568668a28b1b6421a863322891c8e391882f0dcd463e370825f06e5463612f8620a317456431051678db21fec8b39154a313139c2a451878d121a7428951858dc2097c32f836f0d221c328b3c7e70dfa1c8c3359166a30720fc3f351558db215a42b385f922a91c0e36b8702a30301fc04181e0a2ff1fdc2c7517d880242ba3fdc6d5107a2104391871f105e1fa48be47218e421fea3ffc6e10ffd45f62b485670be219bc372517b823e06328bcc6af0a2545de1ca90caa2eb18548b850bb8dc242ea89fc635227d45ce27484eb006945c637090ac8a9b1b8438645478a9a1a3c2a3516f888210fc01a516d8dae1af432586fe8b9f16fc2e7516b8b82196420086c90bad441e21c9106a2d317042e2821e900b1c8c40286028fdf1c843f75167905e1b928b2c2fb02fe0dde3708376a2c718cc8b0c6d722ba1b948afc82f0e461f9c41e90d8a2bb10dc32886d70cd619bc37e84d90ac9456e41987e8a2b310f421d803489b313643f4515780620632401c8031085455633a86fca2a7170c2e28034a2a31b8417d8376a29f1afc37e514d906e1f1e40a87c6a29720c44198810a29342dc40751078c7a441a8a3c4350dae4516420871f0fd220f4391882f0dca19bc2b251438c8a450636b86fea27f1bac89dc82f0e4644ea89ec25f059144ee41e86fca27344bc41e4803904a200a403c8070c0544de30187ed102a202289ac6150c220dba86ed0dd0e0944ce2f986010cd20aa423f46fd8dae1bf2898c7e7225f20fc4174783902a1e0a896c0e101be00a403d81528e572034395512b85fe1a7c0918344a2530f342024333808a08dc0f2820286530ca434483328177010414680baa24f1d1c892c82d0ecd047608e811b0d3d0176030805d011a02aa891c2f506dd44863668152a23f0bcc1a2511d80860bcc17f813ca15f1b2c857511b8d221a742a251198a4a14b434f51178842107c80c5115808605d4043511383ca0802888c6b30659443e02c83d10872100a886c5c307cd442e24783d1080544260f58266a20f1b8412c8620a20b196421c8620817f010414a8461017d440e119822f1fad440602b823b010d43fe08c813ca1fb08c41a850fb823205d409e45378a7a14dc34f50f9884a121c26d50f78b821b7c361869ea1eb43cc05e863d053543ce02080ba8edf20b43b750f1877e0ed482747b990561ee2267c4cf010d1bb636a87970f3a1c8c390882f0fde159c2b4866f0be21bb20e4c3a501960722877c3650cfa15aa60acc150c02113a876c661094d43ae41f8796a1d343442c550e7907e1fd226cc71f1081134e269807f09b1439625584330899438e255858ea1c31b8412c839306e5188e3118abe8f331b5c3cc879d0e3e1c8442087ef0dfa17e42b44c158c6e305286fc63b073e0a7a86ed0c106c542f62de86ad0c6242f286dc6cd0d3d436636b8651086e1bf433a8564a1af1b5c1d481810702092c1b150d5830e0d9a869c2fb0d3d434685b87f4a19f07f404350cd8d5618d41c486e6a1971b8417d836ea1931b5c8644c3f8dae30fa864c7010e0619ac2f786e6a18b1b5c0c08c3f987e1c8c41786e90cd619c4380836121832104859c8330f3130fe36b8797107a0d8433b8700982b02a413d4b4185e20d7a311c6230d4a30fa311d0c118961b7462690c5176e432431183ab16821ffe17d825f06dd188e8628bb72192430462586dd189a1adc36b87010c462de417a86b10ffe18341b747ffa192430462586dd189a1b5c85986f88c47313435b86d70e0220f439187f5218a2edc86490c11896188c2c681cf144d188e41e87230ffe1b742a88553182a1abc27390b30df2143c311863b07ae30fc58985bd217b07cc2e450b3a17a42cc61350c9a1820e5462550c5a182312c62686b70dae0ea438088410e3e1e6486290c906f20d8c1b0824b05e22c4c1d08b78a18b313435b86d707521c04420871f0f32430462586dd218a432c0bf836306c2092c1788b1316f218ec35890bd0df1432e62683a921923ed2862d0c52193060451350c78956162a862cc4d0d6e1b5c1d487012182312c85e90c516f20df451350bd90821c7c3f4857317ce42f461350c58d621b7437c863b16260e0451350c18d46313435b86d7218643144178723107a1c041d48bb72182309a862c6a3189a1b5c37286e90c6a2c4c8628bb7070a289a862c2590dc20de41b782f5144e0e2c5bc50c38dae1f9c3f487230e3e20bc42086e50bde1bf2860c6e10dae1bf417d85f90ca615a45a0817f04be0dda85fc187049e159c33e83668f9f1ce441587cea17b10d42b450bb85f60dc2403c833100d42e636c818706c542de41f883ca16b1abc37c50b38306289a858c0a9035942be2e0865b043a175a856c6c70e19) (ReplayFast.packedGroup 6 0x490e1f485d0a4831fbc2b3523fa2721b9a91ec1e903fd48ee1e68402a28f48442559147107148e632b86c3084e174291bc6570d86174291ac4e70a1d035613080d5059148ce41c86e4a463456c2b2522f87b648b63d48068a457209425047d98e3e1f6240bc817108119fe3f7867ea453026c06c52278ef61c9a912c1750279488e12f836ea4430ea43cf8362a43f0bc41b0521d8136038290dc11d02794866393877b05bd485e89886e68fcf073c0c187e6a42b051c909c74f0e390b9e04d80da85cb0b9c1728086a163073c85847e78ace1f9c2c652118c661b92907d1310dd1483635192098c6644fc903d1310dc9481607f80dea3d304240f051d98366163a8d5c52b0ac1451e390858aa27f1384899c4350ac944b611e8206a1eb10dc2b242eb85d60ba404350ef886a15a286ec7270ef60b8286ac24f06cd431607e80dea17f091c3f2449f8c26127a6f6c3cd080d2d060289206907f00e48ec456d8db615b2419c655226520b61d290be9057092c904482580a64812411c2ff23d1207636a913e903710d48774519a392146240ac04121e9204e3139146901b0e14862480b8db64352382c6d70e0920260d28dec8ffb1b6c5a047f38dae46aa3ebc055225904be01d812e83ef00f40fb41f5807a07d21eec03f07b90f6e01f83da87bf00fc1ef40af807202ba055c039015502b601c80ac816300e40584147809a051a0a2c04d0289052e026814a829301340a44143809a050a099c03b0265033602580cc81a3012c06840cf8096033a069c04b01a50836027820c841f013c107420b809e082a09ac03b02690f8601f83e083f300f40fc4211809e0842098c03b02610fc602883f087e701441f943ef80a20fba1fac05107e91c0636b87008f7f20fc3eb475f907e1d7a3d9c80d0f651dce40687728e6f203439b4787901a1e1a39fc80d0e7d1ef640687be8e33207438c47b1903a1ec23a9c81d0ea51d2640e87488f5720743de47818f561e023b1c7ab0ec51d763d5875c8fbb1ff43ee475b8ffa1d6a3f2c81510111f5640a88128f6f2094411478b904a1e2a3d4c7a90f6d1f0e3d487e48f5f1ea43ea47a18f521f0a3c4c7f30f411dee3f987888eef1fcc3bd47758fe61dd238bc82d0e2d1cbe41687ae8e5b20ac3bb467f903619fa301c80b0c0501a639780688e4f1cb403447258e4e01a238ec72500d1005e38e80168e371c6c00b47198e32005a38bc717002d1fa61d386530dae061412790dc8f3f1e7c3d5884922810d8e1d4818706c219f436b83630c0219dc2fd9141108220cc3f4856a86bf1b6c1af43678db60d9a1b0c6db06c10d9636d83648dcb1b5437246eb8daa1baa2b4c6d90ad1159636c85648acf1b642b3456b8db215aa2e4c5bd0b9147de02991f6a347014c8d1512180aa448205dc103017542d636e90b4a2530164894520b8ca2453a891c6e12245442e02c910aa22708dc88950fb808643ea87fc04321fd02fe08280be843f015c10f440780b2101a205c0590815101602c840488070164201440980b21022386c6df0e1942b636f90ac8403011410040c18082030205ec04101790f562e183d4827b010c09e40dd80a60372070c05301c1175e2e085d682a701540a940df80a6037a06cc05301b1036e02980da8187010406145d58b8217522e9c5c10ba517462e085d083ff01140ff4207808a081a101c04504050816022820487cf011c1f3436f8dc20dba1b8c6e106e10dce370837286eb1b841ba50cd8daa433237cc6dd0df147e602991f8804b0114012516980ae45a2886c047221948261c181870dda42e2903c0f708224742902c0d9013a027c3105203880e170c1e9869e9b9b373475c819d1e61480634f812923f547fe30c826504c61a7c8fec4ed09de00d28fdc6190c2e02948a951f981fe12148fbc09f01b518c631881f304e947d602c85468e0b193c35e8704a3e7171430c8203053947c621984ab08fd47be2738514a3db389479081a3201d47ae0cb81a31bc147a68e4802f023e087c1a54fff9e5e068c7194fe19fc23bac1868ffe804b01bc0128202a3cf396c6d3819d1c7147967ca8f4b037a39e28f1c02100460632391c6d50e45469e1d391e28b27164c418d1a71061478e32986ff8daa1bfa8f0c6a90c5a1b9e36a86e6a3bf3e34766477f902a1dfa8eec19d19b144be7c28edb033a3792374c6d50dd12d061278b408dff1b9c89786fe8f9b20543e650778b8e41da7c6cded1bd206747c44ded832e068c6ec4797808601040238ee31bda06747c647238e461e5a8edc4df0d3d472e8e58068a3b301a48e580b0a3af185414e51d585f60d0a400c8151001474e02580cf075603423e9c4c103ba1f4c406876a8e5320743948068a3a313044b9c97300d1473e3ef874f90561d3a40bc833102e19fa492c4790a3a24928e6c1d9238b47143a94747905a1d1a8e5d1c30e4d44963b481de8e831e243f987408e67449439951c980aa015c1a54819904a206433f47e1903a1f828e3c7650e7320ac39c51c5903a1da28e1c82d0e65470602a8057068d22fe1c1837f117d46fe084808692b325544ac80868e5701a439587e2a37b01a4261897392e61ca28ddc7e112e720743e847718e7a20743b8497192e225cc043468781fe021a0c8c17d010d063e0c88029031d15b61b191b50ad914661a58343023e05bc0a945118a22)) (q (ReplayFast.packedGroup 6 0x42c637082fb0d9a1bbc8585261872a42ea928c6a30dd1476e39b874aa1bf097c1bb444f886a113a85cc6b70e0142c68ff836ea15f18cc3754b89823e054a4bcc823043e00ac0c647998cea17e42b24789972212ac5c4475d8d6e4ab21f5c6b30d3d05060a083eb12f2165c37b86ef0b02160c2b984e725261d743c483a9071e4a7433a867d0f324a9a1c7c7f10fde46c4423838e8f132eac5c484350d6e15a43f78847234a1c0431183ab080242bc592475d831e4a4c36e8bbf187a1e2451781cf0fe2460c3ae91b10fea42c42c686cd21722df41be82f106263e240d68245078a029c86f50b986a60bcc928869ea1632efc61e8bef145e2c5c1c090b092f315c41ca86dd0b0225e437782fb0d9a0dc41b7817f0c32476c2b34b2d85f61b348e4837106de09948ff801b031925e62c083950dba1fbc42386ef12f125f632c86c9080217424bcc2fb0d9a47241b7922323fe26040e588d88f6f18041b34789977e4acc5f74763908242cc405471b87561c021f5c141038d0e3e1d487030e0217ec33b836683970eac0e5427186a60bcc888425186fe1ff20e5c6530e05071e2cb8714838b0e4c93041418e16165c59681c70d8e1b7c387897d12f22ef461d818703962d140e2857d182e138493c85530d76159c3f587f123061f6c3db91b10fea147c8ca858d07d204fc0a081b9215e312c2df83eb04e2061c36c836110162064129824b04a21a9c1c787890e3507165de81870b2e15fc601843723521fc48c1875d0ec646c43fa851b18762ef40c78a2d0aea073c222858d0b1e155c25a90b916f649dc17881ab035a0d94096824504a6092c0578b150e620b8c3a782c9028e03140e250b989ce0d4c17986b3223e1a7c09f853f19d611e40e241cb830e25e44be86c70396300c2be8c1709c2154c35d85670fd61fc43ed87b7236246545ae813f04e319c417786d3069a0d120e5c43723521fc48d88b5d0cf60e9412790b90ec61fb43e687830db210dc0e5928504e242fa5ffc3a51f812fee17e821e965b071c2cb8bfb165a15f45ff929d0cde19f4270928314052ffe3f788390d461b94374862d070a2882596cbfb165a15fa5aec3a5049e202a596c187031e2d7494e85690cde2cb25aec7f10fde46c441c8bff25722d7437486eb0ce217cc1b252b989ce1b1c36f83530d660d1434f852f254b33c4928c6d119c52ffe3f788390fe246c417782f316ba0d942f986ea97f72eac5fd8b910afa4a925fdc6a3086e4a4c2b487ef10721b945b1c62d17652d761c2837f13812cb633e8437250627da579c255053d1d7e12a82c883970e940e542b784aa18820e5c24f030e10dc32a80cb24f60724240928503960adc07a8411044a0b840ac92268627061c1b241c7838e165c3878c3b062628b40c192790ad2305c21b857d18050c4e387859718761c2c17d86c70dbe1fc43b18313076e0eec51683450306073c93c813f182e07142be80c5180644f40658b44862725ec17d91c906e20dbc30c825904c6099458a91730d3e1acc622820516f607cc516818d039e0e1c08f8fdb04eb0f0c1a241c78d8e0bec35192b9105e460c41a87db0f161c2c2cb86e306260de41de839107260edc1dd8345068604fc13a81c70ebe060c50c8a0309c2154c928475f8ace13846068a0315ee2d8c0e78333182207cc7c141c7827e20bc8c1875f106e1dfc0bf811f031a159c2b4809b09c2180489e8c0d14062bdc5998b63039e071c0e282af0c62304213ac2fb0d8e0d1409f83430dc61b7c35188350f1620bc8c1831307260e441bc91c90afa139c29f815104ea454430c861f04c6099412f869f0a0e0f5401a8077246e087a13ac8390eb620bc8c1875f106e1dfc0bf818d0ad2026c3008437227a27dc5798bfb165a2d740e781ab038e07141578275061a3f9a189c2fb0d8e1b7c1b8836f02fe186412c82650ace15a40c684df0cfa138421b811f0d3e0d14359834d17fe15f45018af718220c4c5b14bff93ee2bcc5ff8b5d062749c40f98312a5731ba4372837906de096495b52978c664a5a95bc62d0c6a2c3295ac36b0d3d4ace21a91a8a56313642b452af8d564842956c6e522721c02955c38d07162bfc92b8b6aa5070e140c286ed06ca4a0c374524d8872196492652a98bfa1592953c5690c0210d41b38b88a54b2e6c93c89d4a547024c01a52a18cbe1c3294fc6350dc94a76949856684eb18d41c68274a5371aac94cd0c322a94a5e31a8aeaa52b0eec1645293830e060c4ea52918ff61c02947c6010ad142fe32a90bea51b09941b9528b830e0d9c30091a8a513097c925528787161aac37452858196195415a5283905e18048c18568a33346640eb52818e521cf293fc6a3242149f630f829ea4f710dc065865508fd49e627085530fcd49de93b8b7b06fa2ef293bc38b070a2d4a93ac4390afd49ce03e808103c149c6938838b070e2c52938cb7b071a2b62937c07f07cd49b621183e6a4d7139c289526980f61372933c2f5065949961498620a4c71984310480d87522032930c25906dd497e17a869e897f25cc25f525d8d6e1a8c89d525b8c5a1aa43725259813a038292bc25924954956131826522e5494e04b90f2a4a31aec290524f83f60a6a926c4010939492e1c89122a277430c2b285f10bf244ec37252498aa61632923c7ab0fa1491685b85650bf21bf2858c1832161) (ReplayFast.packedGroup 6 0x5002a05c02100d602f2191c32327d5502631d8619073e0f0414d940786a64faaa02c04f00963202a01c09301b950060d38c5285bb199c16e4d35846608a469a485f884e217a9ffcd1727fb366c2c48d9ea7f732dc2c48cb2a7f334240cb8ce8a7ef32bc28e8c9690b7216c3b353f59b324fce3338d54a79f17049e753f182b2057c6689395196d473e0a291cf0ab14f3e9e793ef8bc2179c50f539582d64e529f6c7650e9e050a9f5c5c5274d4fa62e093e7942e176c50a53e59ace1b446ce4c37a7c630c42f38c36a7c7176c2f08c32a7c311ac01480bca7bf122420253dd8b8e34229edc15902894f663d98754a7af01440268ccca7ab02f49e9c02902794f4634686990b82170c2a58549090e10129e7c5c1279b289c2ed8a20a79736642c48d9ca793122c96c53c7830a4f16270856690bf17042e1852b080d0b7615682dc90b7470c055485990b6217c043485790ae216404353c388b210a41f353c182da0d128e0c68d0d3647029d1c04327454efe346869b06894ef698d84daa77701a43d483e0a77317049dbc9c1137e17644de53b58852041422d84dca76721048598360a76331bc0d18cb8a75f344c63781a3033232e49c38cf2a633041498c5227a44e0b629d6c33305894eae08284d4a753109425353a7847e080a9d2cd951b3e147466b4b4188f22d029d1c119274302548a9539f886e15a29cec6450e051cae3958558a48f491c25e539b8e4e1e5487e53998c0a183416453978f7a1f8a9cac117027944861c890ba867f448419f539383ca07fa9c8c10321e54b0e27092c2a71f0bec3658344a71b0ccc2e9538b8602098c1b753898c7a0a829c3c17721fd40e6710903904da416a9c2c0fb24514e0e11f8206a703139c941537f8a2a119428943eb89ce0faa89dc6bf09c244ea91fd23f0df926d64da89b6a6fb44c42b5537b8dca44c487a51d9896610dc32386270dca20dc41788390f9a460c390847f23b215a29bcc7ef0c4e48ca9bbc65d2159153632e854ca6eb10043648544a24b1ca489253738ae61be29b8c09506e544162e09104a1a71b84869536f84b20e4c865536d843e0d0a4dac5e713694dae85b9358a6d315cc85a5367908a4d963e6847aa6c743d43f788390dd54d8636f86c725e14d7e125835ea6bb1b2c34f535b8d8e0d0a9acc64526af1adc37e519b898e466a9aac6270dd54d4e32288130df94d46151829f03f6096c01a534f870a1baa9a6c6270dc94d2e355837f0dcd45268a486fca693189c35586e4a68f188c61b534589a613748fec0ff094d05360178029029a47f2887c2b304152cb62038403221e2cb29a1c12302421a7a9a0c09301f243cc05e92d901b24cfe21c8661261d4cf63d08742a677196c1625339a65a1c7299bc111026511d6302861308dd11b623a860b08d94cd623484570c414cce09783510f2a1d32998c2c1261d4cbe2e6820ea65b1cb4105932b854a0362994c03901e21c72993c0ed0072013408887250e8e4c8a992c60d0c3e11c2058c1a301614c8e0d181308eb3044c0cb8130894b1e843ac449f893e1292990c6570e190b76393877b05b94c7e0408560a63b042c26e531b80f6158298cc45f09b94c5e08284daa62b118426e53138d021a3c28953118c0a184c238530f8c7a0ada986c08500fa136a985c4150e514c26365865b043a174a983c60b0c3e0a6a982c63b26071ac437c446188a611843104349845a00f4026815b232d0d061a4869106814c060b181110a3a051a97fc5db03ed4bf627985010d3d4bee2d984dca5f302541b58192a5ef16cc2b052f5824a1a7a979c11102614bc6179869ea5df07a4101431d863a04f219ec12f001602aa19bc33d066e1a7a19fc33f0d3d4bb6089819d02614bae04a80bca5d302840c652e78e9e051a972c08b019e02b4971d1c30e754b86097814102894b7e17f8034a5bb022c06852b9a5721cf296dc77704214b6604980f901b54b5e34d868d068d4b568a092d3a1820d7a968c097020a02f2967c23d04054b368b78b2ca59708fc10052c9836e056495e8115258f1cf43a98144a58b465c03487550f42051c00983ee995b00ec01f8caca5871aec2a9851ea5831acc8b985148cef19dc1af52bf81d2039c7f752bd8122033a95dc0f501d639ba95cc75302854ab601d803f007a3bca832cd910b9a34f23bac7750e4d41867f890650b1241828fed1fd0a914aae348869d0a9137b62118deca54f078c0fa529d85120802949c70321a2163a942c6350dd54a0e37082fb21b549e612c8372a16301fc0f04e738202030a0e3c0fb01bd05063a38750825b05044a68949025a071c2cb86f721621602596c6590c41252e04a818c928f026c0c645c981f2030a0e3c12d038d12d60de8e72825b1c3c2cb812c895f0bec1a241af845e465a096c141183630ac17d81c515fe18d40968c0b0d46154c37288390e4216340e78a0e825b05042be8bf918560bec0e28aff0c6a1b1c60d894d12921b845078575039e4aac38586eb0d4620dc41c88010eb61c848dc858d095212bc25a85510aae04b40d581af02fe029c1bb860d0c3e47fc283846e825b283c28d82fb038a2bfc4a3894b129217243598c2116d607cc09685db0bd2309c38e85d10ba61d3c29f9113028e0d141db8f508b9304ac27382fb0dc22cb434f8515077a0e441db83d716d6340c610830d0b91))) (q (q (ReplayFast.packedGroup 6 0x57ca6154ef88b60f9aa76c52b20b553ae2999492a9d3122406d54e7861a512a968c10508be4b4440a54e58076538e18b810f29c3465ca6fc7550285537607180f525d6117c82a42a388b216bc26e42998532183415154db8046047c7d18197033a3fa4702816d28c9536623b84792961535e01d83170052351c6a4811f1f4606747029341017a3a2c22280eb245d53560289414a91f523c70254c19d16530482d5481a902416aa69c17b02125222a68d4491d1652ac0a154cb8a36051aa48c1a31c0a52440a152c18052008c00d802f2581031e0ab803b005e0f2ca65851d009a0c5c08780290e8a1d2c3dc874f232e0fbca3080e308ee031ca5854cf88be4162a66c147094a0fcaa65d337060a080a18bc317046a411a9ecc3cb26024f641ef54c982f651929aec02f043e0bfc9ae54c78b12415482d8425090e100aa62c1a32922381219dd1c503b90c5e18b822f204d0c5e18b833b04524112a49d4930ac10c5e110802f1a8e35242758316a9870f0c7f454c1892e036aa5fc19d1c0a0404a5ec465017952e6a5c8e04a977008c00d8429237d52e622294b7820202f2a5ac10121e552ce8228339208d52c606d8e8aa95f111422494ad817a381218bc317040552ae0db81b31eaa047c7d154a981e2112405654a38da2528aa53c08d01595296362857d2609528e1e19046a94310441f751cd82b206c48e68144a93f4164a4ec4fb20a1526e3ca875696ef055c0a08b76a9334d0c0a9549782fa4402a4ac4270805524e2ce905aa923351c6a481b7291f4d04745548d812603e405e48b9917622e4043548b80a24c2aa44c01b0046021a192c0190042021a18bc325062e1a7a19ed1c30679521e0268157282952169a19458a9070f3c1f35481885a121c2958402a45f01441e5922ea8ff0c5c101547d879a37b4201947b8cb2174a3acc15f0eb151e619090fa8133025c04c8620a8ef14bca3554758076077c3b387690e8e1ca40038130a72708dc9c9547388f2033aa38c1bd2579505601d9414a8df27444de837f144551b61e585cd07e151ae0b88b88a8d303e4879546789ce153aa32c0410202021a242c485091a188297dc42d25f5518e20783cb07de0f6c9f6c72f0f754c1632e870c8743127c21c849d262219849f642bd87424c1215cc2b9057a1882a30c51d0289517e089830d025d517613680aea8b716640f0545982e214bc0a95457809e515639394538f2a0d42a28c04f082a1734393944f8eee083a0d7c03d02ba013421081aea89b14e40918152a3ef124c8fb544b845a0d42a24c4970805511e10f802b01b105060a08130a88b1ef48cb800307dd510e01f8419232d36d604880cc901320246da819b1b7d5006a0081a70336315a058c0ed016151066bf85891af950fea1d819b283950f604d9152a87733c42c48ceca743502c9d054378c3250daa10d4211a3e356c1878ca4a873039c646541f881a507ca0c543785424b3c14f54358cce3432a19c6990d0a0f5c28a543182ae2dde088814296eb17045ba85e116ed50b600881f4a54f0c3c953542782ce057c65b5415a32e1d2c098540981f24fb604980d8a21b4fb40eb4775873e1dd431d86850df24434a04942ca80333940cc8c628eeb0e7c30c863b0eea5004150823d053d500631d839f0eea01f434294150df11dd63ba802300420e7c30c869b06de064a3bac63b0d0a0e7c37c910d2812186434d85c5284e1dd408182a104060cb427f93cf198e50bca0047758c760e7c34286f90eea18644738087282a18ec1cf94090d0a443430c869b0b8a0a84101832d02ee4f3c6639431285f069ca1a4cc79ab6069c63048e7808a01041504775a21a502431d8685073e1be4038807900fe0214206942f279e509c13488e71ab608d40b294010512025497593a31a42454c232845f281e508408f8d691ada331c2e380f5009a1dd2a00d4332819239ea1381a7034a239ca008c6109fe50d63688c6c91cf1a6c342826905124bac9d1832b193a119422f940f194a32cc655822d0612171c0b280f511ce1dd2a13c6190d361714342829f05364e8ca13542fa21a502431d8685073e1be4a16d3cf282e50b4a17943389fe50c63688d6ea85f066c27f86d119e150b66ad819b19c54ee604680aaa21b502431d8685073e443437c93b90c321a6c27f832d259e0a8408183c50ae650b2967c5c5259d4ee631d8685073e1be488685a909fe1a6ca04832d0c32171414f829b040601f4040936925d6078434d8685065a340c6828cd91936067c18593b8a85b341468186190d361a14150832b19f64bac27f830919b2326c0cf93b8a85703dc0748c8ca84f0cb4101510d873e18ec34286f92812509c88683c52849443630c869b0b8a1a1414f829b08ca1424886832d010a080aa13d4090c761a141cf868d0c1e1a6430c869b0b821714a1383c5053e0a6c08093690a2a02f40b98029012604f43af81fd26d950a634d868d0685509ea0494259a06508e3688d10a8435084653830919395086185830d1a41507e2d69318a83b35b42c48d6ea837117c05e4d1b845e08a468d47758eea07e2a0cc41f0836361aa0bd417034a066c64c5417994e065c67254158ae64baaa09c0ed01ea31aa19ec747067927964f285db13c5504607387290e7a033c0d981b703763cdaa07c03b007e32aaa06d40118c6068c6535401834a) (ReplayFast.packedGroup 6 0x6c0bb842d010d52a6a4f9051007e001408b8f55017e3fa40ac804d062e1da43b587292886103482b81772911527ea399055000a10a409b9488a8e751cc01f9051000a142482c5473800a107c05f8fe901ea045c7aa815902323e8c0d8804d29c54f8e2138086818f0244a3940bf800a008c0b980bf20aa031ca4494651c0a107c08c8fa3022e3d5407d8e8b037a023401c80e3009a0c5c9f1905328e61cf482c872902ba13fc82b53e382323e8c08b8f55037a00e40268317021e00c4a7b905702ba1c7439c874f266f4af40a284770a36100a063c0c720ae01fc00281730b6e0782973d3e3268d031e206807f017e415400281171eaa013408c8fa3062e043c014803102ba031c829842320a200fc3d692e70a36416c1ee94e0a5cf00fc08b8f5502ba013418b810f028a1d54a4791968f5b06f4a6040c7800a02fc82a87ad20a2045c7aa851d02ba103403f804d062e00a406393291c0a0f9405e47ad822e3d5428e840d00fe00a41e587ad0f7253641f747ad807e045c7aa815d009a0c5ca47871c817f00140b981171eaa008c00d94d3021252ec82b808720a20574206842520a614741e580c70f5a02fa063c005022e3d5408792e6817f001401783df0b8e409c09c8202800b0c5c08780290046006c77e803b298602fc82b8421018e047c7d19337296605b40029055021252ec0439051084a414c028922f282a11140ce94ac800b52cc99b80c7023e3e8c05f90570842530c77e803b062e043c014802f1a8e352400294db033a01fc7029059296e4d04a5e84451d16414402591970e4a1d2c397949f0265001606394b302da4cdc05f90570842530c77e8317021e00a4011801b282a04c4028804b000a00243a590531d161cdc3d980fb010e108c82894a929720f6aa59d337018e047c7d180bf20ae1084a618efd062e043c7f48197282a1b4402794b2a903014489253c981ea039c07690551d164f24702533781c6031c011801b266e021c0b68fe901ea039c07690551d1638149e4905aa66f4cdc041802929023814071905b27923a2c0738fe9290f168c0f0548181c6039474580db27b3122c82d53379a8e3524a409054a163109424484028547416c29f83dc818f02fc82b842129863bf418b810f00623d5402680c7282a0a8c28d851d20b6414c1eed0b1084a415407880eb1c0a3a2c24b92d8854704c49738744818f3d5402680bf20ae1084a618efd00760c5c08783dd20a6147499b8fe9018e414415180e32429031e05f905708423bf406390270b8e4f62151d48720aa10a41519058a9cb116c05e54878052521ca6ece0529a352f482c5487817e415c026842129860c5c08792e726514cde82b8421290d0f767aa802907ba01fc212842320aa4144a57948f017e415c77e804d0842530c01d8317005e465c392874b0e5e4cdca4fc3e1060a171c1019026a91f351c6a4948181e203aca4743dd9eaa013405f90570842530c77e83dd0a36521ca408fe8a90f00ec18b8029032e068ca7d8fa31c0a416482a94dd0b121caaa40c3dd0a363d5402680bf20ae1084a618efd00760c5c08780230036521c0a28755232e038ca408086a90f3d5477e8d471a92521c7d1819d037a523aa43cf55024a063c911904f03864e1474543dd9eaa00c4a4383dd20b65124a7c8e8aa90f00c402680bf20ae1084a618efd00760c5c3aa91972162416aa40c17925031b4482350b18806121ca24905501d63a2a1eecf552986521a05fc3dd20aa107c8588fe901ea02fc829842729863bf401d8317006253b42018477293e3d5408f8fa329023a2c02594ab25024af2a4fc0f520a600ec18b810f0062013438e874f29a2416aa40c49720b50f7605f90530062520205fd0b11fd2530c77e8317021e00a4028841507ba415421694fb017e3d540b894f3291102fe0148efd21623fa41ee905529f610b4a618317021e008c00d802f1a8e3524a7894e501c603b407380871c0a050c745817d0eae1d4482387770e8e04bc182830d204e02fc0ff8283090a500c15294fd0582527aa7ec42d08c216cc26a54e5a1623fa41ee905529e23bf420a805129865392a7dc1a31c0a4164a0dc105283553c601494ab20b63a2ca62c48b01fe036aa4fd045292317341085487821e050a1eed0b11fd2521c03d81711eaa527c77e803b00a2105418b94c301ea1c943978029079652bca4883dca90f3bf401d8051082a0c5ca6190b11fd203d4392872f232e1d2c0878029005e521ca44842b20a20f2ca5783dd0b8e52448138f550406047c1828fa3032e04baa48c051062e1054a618efd007603d48cb874b0e3a1d3c087802f0b8e409c1018305292204baa43c07f00a20c5c20a94c31dfa42c47f480f5021e521c7aa94db2829521e0288317082a530c77e803b21623fa407a871d0e9e0c5c0878143298a521a858d4c3062e008c00d817b29a6415420f94f11eaa0134a7b905320b6167c8589465010e381407180fb26523a2c39c84790116033ca7cc1c3209d42c60bd90b0a9ef416ca7ac42702f614ac2cf8560a9e305eca789053084e14cc2b0859f20b553c6a699055083e05eca618efd062e043c011801b00a253c4828842b29b6021ca79c0e3282953c6028811f1f46107c01d831729e238140ce808d01e2472ca5454f182f6040482c85ab8b560782a69c42d29a5530e77e8161208e)) (q (ReplayFast.packedGroup 6 0x19c7aa81171dfa0c5c08780bf20a6014482d8217282a4f24a518fe8842f019c7aa81171dfa047c7d18005032e3fa482c859924e502fe00a8031000a021428d8407042e00140428031002a146c20386cb07b9005639790510f5a02fc82b801520a6168c0a080671eaa045c77e803b000a0c5c087803102621d2c36890470476411402782a3232d1eb60338f55022e3bf408f8fa3000a01f4014819d29b91cbe0338f5502a202fc0338f55022e0f5c00a90530246001404280310e5e0f743d4c6810a291cbe05f9057000a08ec94040bf802a02fc82945a380ce3d540028081010a1084a759056817f019c7aa800501020214a75401580ce3d540028081010a351c6a480150826103c82b90510a02524c29a9342802b05040338f55022e3bf408f8fa3000a01f401480bf208a08dc00a8197033a3fa482c8e05297e4b4482894d720a9005682d80671eaa045c77e803b062e01440a08005017e411411b90270476411c08f8fa328be1d2c8cb807d00524f247f4801529b2168c82a401580ce3d5408b8efd062e1d2c3b987450f72001405f90450476411c11b9027061a0fd41f7801525fd02fe05f8e8b000a01f401480db01b20a9423b83170b9a0fd496d87c08b9709a410240bf80ce3d5408b8efd023e3e8c002807d0052172c23b94d920aa416c05f81970e5e3fa205fc0671eaa047c7d180510282045c77e803b000a0c5c2d18fe92956039c8cb872900d21dac39a873d0f5202fc0ec45a3800a168c93945cb80ce3d540288141022e3bf401d83170b9600541f787b90e3a039c0758fe920aa1cbe002808100fa07842d790588b97172c2e683f48b97019c7aa811f1f4602440288141022e3bf401d800500fa0c5c08780290f761ee438b871d079603ac072905120aa5394702414180ce3d5408b8efd000a0204042816320ae524c297905a80cf0014040808500ce146c0a0815d093105060338005010a146c04081410933524c82b445385fe04a21eec40328f6101a0edc12725e90506033851b009a00140428317021e00c428e905320b6100c1ee9449090e3a2c82a841d02823e8c08c8efd0076465c3aa8143000a020403e94ab03b63fa20a5c08b08a50506033905b0a3a414c0188005010a146c20194491d1611dc1ee810f037a4ae495e406782823fa4033814b208d019e03386d120ad019e0a08fe900ce16d4939800489230acca48445381ca02b20a5d0f1000a08ec822823f204e078c0338085062e00c40a587570eee083c997910f0b96414c9ef8e8a8297043c0a3814b02ae06fc77e81191f45019e82a845302ba415c0ab8efd02b6411c0a08fe900ce124408c8fa3021e052c0df90f08923001411f902700fa00a43a8872f0a0641442e394af07c1114e026800500fa0c5c087802908a63bf408c8fa3083e523c2488499028a1d543a79337265253748284499800a01f401481bd29611246a4784531dfa107c08c8fa3009a001403e8317021e00a46a38d4908ee473482887ad028a1d543a7873f232e51149949471007a414c70290f3017a3a2c81384990922119c141c2830c411eb623b81191f460134002807d062e043c01487ad20a6511420c51cda91e013418b810f266e1062229c03b009a0c5c8e6948f08a547363aa810f028d076ea2d90588283013418b810f02b2076c7d181191dfa00ec0a0905501ea107c90a44198eaa051a0a0c1db1f46046477e8159021e00a4a7894fb02824f6a0edc159009a043c0d893db0eaa1d3c3b284191d164b24a399055239a4f640768e0502b252740ed549f83c6082aa4ec587000a01f404294cf09a94736a399055009a056408781b127b61d5496484191d161d448e18005062e47342c3949d20a200fc8cb840f20a61224986549d8b0e001403e808520b6122c26a844508b6529c7025473809a056408781b127b61d54964831701ea47342c4905720b2527499bc03f082e465a964c00500fa0c5c01481991c0a4164a6880bd20a2117c01f905501ea114a20cc10f03624f6c3aa8159009a001403e83170052039c20c81991c0a4164a6880bd20a2117c01f905508a7107c8cb441981ce4b2423b810f03624f6c3aa873f0ea21cbc8e18159009a001403e8085062e00c48e6858720b602fc82984030a56415c2c4944320aa414482c845909a902fe2c3809100fa0214063905509aa11140568e0508b641441e5840f07b5001600280bf20ae13fc82c40bfa95202fc7f484531d16039c00281171eaa056408c8fa30362013418b810f006251cc82990590a12414401f841928861c743aa8739266d51ce05f8fe908a63a2c073947320aa001408b8f5502b204647d181b1009a0c5c087946108261d548cb9443007241447028105293d52a605f8fe908a63a2c073947320aa001408b8f5502b204647d181b1009a0c5c0878425085a10a4829905720a25184a21875488a751cc82a80051a8e352407f949f20a252b482b94a91c0a52cc3a8872f08a6414c1e5948d083211141ed445381fe00a4018842509125234202940308a6196c98790f2a9670014a39905501fe52b482b81171eaa02fc7f4815902323e8c0d8810f00620514a30851b20a6416c2129448a9530014a399055295a415ca4f9051022e3d5405f8fe902b204647d181b1009a0c5c087803101da0664a5481d928861d540a294610a36531c82954ad8046) (q (ReplayFast.packedGroup 6 0x954a59558387ae145aac0d15b0ad12b66ac08ad906fa26b2ac0c37b07022702abfc255053555f6330875e8adb154c2c5436386c643042b64849a36221243ce87ef09c245042fc856aaaf744a428a557989ce156c9ba54d78cf215aaa54c18529ad17f60c285fc85171b24a54427d84fa0a2c3104bf9984e25f45fc5577870e091c16994ec856f198415b4aa7830a2a9aabad13924b555ce391835e907b197c41e557180f60bb21fdc3fb07a9490e219924308f553963cf8366a29f1b6c12587f38866539226cc7f309b2453aab7c645229d4aa636c86fd10864aa442054f18702092c31594f0aadb43049ce556b8a5e0d12a90c6cb2a4155a61d3939ca5ab0e9c329824f25a94ece0c083a927664502ab3c4d90acd559640c87eb0ac9541630f82c896bb0bcc1a983428f37061c36d8b5d2a0a17f43cd48058caa10cc4025517886e545a8e2d1c50291558e30a829e843308641a155618ca21bf2aafd0b306c9173e32585cea34f0e0c1258635234d5576411811f06aa0d12aadc6c707221cbc9259559a176555e08f92e89863179c618539b84624e6aaaac2550cbe0b8c16482c525b2084c10c8203053152e612a82e32971554e1d2904eaaa30e94a47554f81f6036aaa6c23905d9552e95b86e4aa931a14889832aa5bf0bf496f55478d8a1a7a18cc3190d3d55160cb8f1689a305ac2684e8d9fd63d5c0db8e8caa8709948a85541830e0e3c2b352a99032456c954553f846e087aa9ec5490a8e13b4202518d8dbe197c8c6553b86da1882a9ccea51ede06dc8075537887211baa6dc4b30c8e536aa9ad213028954ce0d48dd2aa63176c55f552f961a176c58942b78c761dd415b552d8faa1fe2a95c6c50a8954a607d88249f4f065c7d355278b7e193421b87e489df05442778128a3ff1b348ff5525a8d21282a91c099018153c6a788364aa4319642e8551f830e0604509551da396052aa8dc19d1be5546621987e4aa2f19543f2551580ae01642eb55138c3e0a72a88c17f234145d617d9174aa1f12b482a4c018c8e3002a86c19910113d567aa877caa1702540c943478d9608741a35509832e3ec22fec56b0bfa2062a83c1851561541636d87eb0fe220648d885ff06cd540e2bd9304aa03182c30f82a0a9ff01140208298a9fb197c85654fb8302061c50854f9898e53de21c8470a9e7076c0ca54f18cf61f92a76c0a90c6e09e2a75cf191c3e068c80354e58c6e1f92221c1a9200d0f3e1e78442a9c7067c7c354e1886e15aa8c8c647232145c632e9170988b31142ed8c4aa2eb45d41bb54dd88aa119c31054db8faa19a2a6ccfb11ffa066470a54d7886a15aaa69c09901794f2639c93c8a9a3040c06154cf9d3a401c0db8f68a2af00b48ab54c780d21ebc25e54c39fe23c1c0cb8fa887ff01641ff8034a98308ec10f5137a26e15aaa5fc105093148ae30a86190c3e48aaa5dc17102a552e610e933aa96f178462154b3853e52343af54b1858a468c16654afa19618548564603886a180c3f291b10fda206a918d14f09c248c442054ad812a0302927c257249d52ae0b78152a953196c2e944d1822e054a267c4d1099d528e0c191548adb061c38187010bf617e433a856ca93b433489c81caa92700ac017818ca92302a41c38df6a6e3030404b93708c6318c43c0c7811075523e9a591ad04a14d7e178837b26bd51d60af9474a62b041498a52cd8b824b3220cc04d08314b1620992c4a297139c8a5522f881e48baa28c22928a151160289444a667058499951ff8dc247fa901c059240520b636d882ca8ff0564a254491845212429aed16926b90c5e35b8316829b01d40a6532782b24c9a8f9c60723e54f6636293d8a66f057499b52b982c24ae2878c05521e1517e0b0945e818f03ac063545d81de5172a36c41b28d951f6211947ca8c30574a3052a784464a9a9f8c16727e14e8602093a0a647057c99152e581ca4b92358c48b24090e5e1cb86b0854710f415152c182724b02a39c23f28fd50de3039436a5bb039496e529d847a4a7295fc0eb257d4aee07b92baa52f189c94b52b78c4e4ada997c0f9265d51a60499468a80703e4a0153218d864c829b4c63926d148ee211923aa253108c8945113808a444a8dfc2f9237d51c60c28568a7b3195c990853f0bad06461208190a793107407b871ca72f041406153378a3a04540a3532f81264b6433080d8a6374e5c2ac52c580a2147420cd2c5288a000420c52ff809a057439452f581fe122c17352f38cc2128296dc03f0f621ca400483daa5a3040c24c52c981fa48a23e7c7cf09794ae618681348e671ccc0ef5281820a117c9754db5836636d2936c6050c2a0a6a013c02707cd497e3c3876a8147028c0508620a39b042426e51bf85ee00d226ac48b01fe13528a5d3130a2249b42a550f182da46fa850c6e124bd416e17b82f922dd4156219844aa0a7452c3345045884a1012165c07f26350b0e165861505850ad632482b49657197432f865716553d562df864310091ac689186b10c1a1be2745c25505c64e6414f4d498cbe097c1e282c8817f02fc2354b778d9a152a3d6c383139d1cbe1a9911e8b47040424cc09521e50c5e351923e854702dc10bc25b0149050675a90a708f2428205fc63d21e611b2033c11116ed00560ab92f2800b00140428081002a146c24c80670826168c82940678282) (ReplayFast.packedGroup 6 0x36249808d84acfb09048b48339057635e46658c87038650c2b3dc04f04521c92b3cc04f009a34dc19c8ccaacef0f146845655881a595420a9675a19e3612b39c69b0d0a58dc19692ceace3024c9c840bb812602eab37d6372c6a35a413481a7015559b607380f3190559a6b3481b1036631e2b35c05300ae0b32aa4c60f0c321a6c3429549065658d41625441a882341ab34ccc1037a31f2a8fc0430b8a170c04d81190069541ea8f9507133158e60d18c5a9ab71a6c2e286852bc20cac196929d2c712f066ad838b06fa2f026adca3106fe2762663cd5b1a06069466393a31949599e9d1806b093159962bb9663a72a4622b30cd17197a31cc9938cd6acbf59646c75657acae342ab2ec4772251596e210841f1b2d4f0e2e193c2acb3173469d56578b9a33f2b2ac41b08423622b19cc472c662df2b29c32521e547768ee96518346066464c56358b8a58d2b27ccff04d63412b26cc631ad211246b6564b98b233fc1368cfaac93080418f829eac8f32fc63d81b719b147768ee8c9aac8b08e48b456439aaa34c41368c6eac4b444c1a140b3808a1a6c342832d022e02ca867c5c10b8614cc20340b3a2a6181c2e193510166433a9eed3dd19f55076a0e8d04a96f52dcb1256418d361a34aa48342ac7f154434c86850a2958f607c8086a96f179c2e094b6ac771a3434d82bb068558e608b91faac6f17141439635847a0802a1ad43519fd58ce0f98b16a5af444c96b56319a62171c6c5562f8d321a14b16c42b0a2558ae0059322ac53349c2e38d84a87b047ca1e562781f60b22b12cc470b82176c626503786160c3481b5623885a136a561c5e11585588651585e1145d173e2a583e90b9d1a1e21686869007189c8b045cfa34a200c2e7421b8066086c202561f90fa0e1c476561d89ce45e286dd2df21b5586e270925ca14742a475b84792145586632e8439094d585e2559599ab3258568ad871f226619bc908561380e201b42b05611876e0d02b07c65126ad243648185e71219583632b86c32a29582e213842d0939582602a80590a9d581e15c8824a7c701649f156058872116c1e684a0ac0710e41f183faac0318ec37c55ff82de2e229b1c6d926c619e4a8b55fd872209c485d90cb02324ba2afdc6530dfd57b6af687ef2b5557e68c1867921e957de0bf84d8abeb18d41c686e6987f0e1461f528da2b64e7a424c1a31c311ede06c9229251917ee0d98ea686cf138442487b706ce21042fd9140a9c31384a7055f3884a101aab9c2f10d5655caaf8c2cf05854b4e2be94fc8e471c8c1b246ff8dfe57c433892d2abe3450433586feabdf189c37355ed870618d4125879d10720614373867106c946be12a91aeabd70c041318376abd30bec359835307220caaaf3d39506894e063579380abcb0e549b4523f8c8a48fa8d7c65f235d578e04a80348f3f19f433a83a70f3e4352af0c6b3008a010c19745d3a226174aaefc6b3215a183c9b055dd9cee070c7a455db830e0c4c33e8566aa035404237476189c2061c2b541c9830e10dc0e4876122b642cc2b5867d21a9576603e80d8abaf06041b255d58722063aae8c39106e9573630f846aab9346e4418925aa493073c92455c782da1522a29d4530ead49168c192448fa7059c07a87d2a4670e9c38146778e061c042fd8676a0ef093ca8b5035a0ee40d2903c67d06cd2eee92586150e19294e52982d314812ede9ac84b921d12ea632e849c973f109c20349d393a62e7a5c7d18123992e1e119921893a72e3c5dd86b72ba22ea44e98b87086a2edc32295cc977318cc33a866b240e44ca5ccc7f70fea456c85b91330cea1c0253ac6ab23b1274eae88ba914ea274c0c781cf03062e3c5dd86b717322ee43519298973315cc9b483bd1f292e3e53a89d303062e3c3f788392b92571a5c7c5690ace10dc2708b8f294a2e622f7c7fb22aa4a4438187ef0cd617bc91955d381360652ae8c9d30e262ee45db871117764d64420915b14ea528c5cf55cf8966189c2c588310dc9573631484b90dfa211442088470f8e456c390844d0ad2163c0cc89d2ab9712b47e755c9a4b62ec2ae3c70f1771571627d8474ab870de49b455c18cde1b92adfc08b019956f614692d0ab770a1c9c955b98856011c02980fd03210e661cc8ffeab6f05cc87f55b58fda1f1c22755b3805201ec09e467f8db244fc270867eab63154c8a355af906e4842931c25f24c556b627090f4ab57061487755a9830a4e7aad3c3d70256145a274c51109d20f9aad2c1112829568e21a87e486c70ea41b155498d365522221c1a308850536036814caaf315dcabc45cf8d7a173aa39c1e928e54ce60279338a823012ca085457807a515aad0c2e32afd567e21a844c9fff18ec85a48199ffe40822ffc7eb0fe220648d885ff06c9567631c9302ab372d145628c03039e032c73d5303873a4c0aaccc7f70b15565e2f38a2495832b042f08ac486b30d6488a52e182224b828c8c629232154f62a384252a7956561e683e68f6f42cc8ad87b6ab2719e48994aed8c522bb2ac8c17d078d473e0ae91ce896f12dc23d4b3f85a62cfa09dc6b30a1e144c1f2813a9d8b069476247b78f6e15aaa8cc6332a31563e3098472ab1b1b6c329824f0fc9158e33c85630db6092c31587e4ab1706045565589839e12e42c742b78dba0adaac3c42b0a2d04ee09d8086ab0b))))) (q (q (q (ReplayFast.packedGroup 6 0x183c30c91692c4e07da163c147000e362c0d185b11a1107de346869b278207820fac147000e07d463381a3035234241dc8d6883eb0f140a380071a124fe40d295bd1ad1051e0328d5f025608c41168d4b2ce63492003c065000e4efa097c0651abe1714182830d061634946b4829104090096088804d1b0e01946af8161007617042e187450e961d3c8cb840d08223614a658406800f00946c380651abe0584095803b0d36170434283b3028e1d2c2488007190e012c392876f03ea3494197830d025e00440fb85db137d083e2e285c30082578a0fac0251b0e124401d83b300ca357c0b08007190e012c39291c3028e1d2c02a812b0c1e18642e285c3008a59cc6a581f5060a04bc087800b022600d4674809518ce02ac13491131a6e0b1c33382ad136d07d6032812b2ce6352c0258d5f02c200ec2e28333040a34dc13482dc800f00946c38491028e1d2c1d9805500ca357c0b0803b0b8a1dcc6a580071a4a0114a1e8ce9022604bc182830b066608146b48d3704d20a44b3d8c672386083a003c1470e961dcc6a580251b0e12441d9805500ca357c0b0803b061a517c0978ce9000e0044a1e872500821dbc633826d03e91dce0328d5f025659cc692945f19d258ec964449181ee03d4b3b8d4a828f00946c38773028e03dc07584911a96321c69b878784721dae15d9168828f00ec0128d87076601946af8161232e013c69b800700ca357c0a383331a4a0c3442e43b3881a107420896751b11051e1829332804b051c674811300ca357c0128305076517760b8852f0ac10ece11a9332804b051c674811300ca357c0b08025025e1d343ca823506a1083e04680ef015500960a38ce900ca357c11a8161025600ec34686990d361a4c2e085c50b861a14186830b1a4a35a402296730406009410283330522352c04282691a6e319c077804f27721cd4394948b2caa36149ef9200828f01946af81471a12083c18583bd1ad1083e032812b0d361a141078c670766349419785dd1ad250dc139899a8bbb0194095869b0d0a0ecc197820f028e34241dc8d2518ce18643038d4b053a09b44cd43b3828e34241078c67076601946af823502c200ec2e085c50ed6081419982691a6e0cf40278725137e17744de476b80ca1a6c09586852baa0cb21d9c0ef078a352a107c12b0d321a141074147828e039c995414780ca357c0b081471af1083e9408516828f01946af87690ed61e1c0a38d2507660c1410743b380ca357c09596731a9608c40b0803b0b8217142e182050666080c1348d37010a522c16c8d85055a10142448c86841f01946af812b028e3494b398d4b04621da43c8816106a1051e3b4879102c2539a032c147076601946a583c31a12057c8879391041e1da29c8c0f31af3075c6bc81bb2657363497a8c86841f01946a5823307863424079815f2cf200ec1078728a60308cca45406580ca53d4887c3b3028e068c63392811b1501961d980650e8e17148878c670082025494e95bd1a4a35a418783bf1a12057c097810f0222454c02a8ccaa21f01948e19391221e321c04580ab04d258d49958d24a21f4e448878065260234941df8d0902be0cf4995c27326554e4607694f4a21f0c149f58d25061e4caa1d9c3b31a1201948e18ce92722319c0ce910f077e352a887c0ef221e4ee29c8cce928320efc6a5966f2722044c0328747033e04bc182830f27d63492b37c179028e041402080650ede058c0ab8d89199610b488090f11a6e08fc69283b51ad209ac95354199a120ece67480650e8e1d620a3c0650ede00ec6c39419028e34dc24883b31a960f0c684815f1af2089402782ab0cce48629c8c3b51ad1443e2e2826904da4b2c69243b3a9ea443c64383b318ce022c032876f028e34dc248804f2832361c8e1803b02be59bc0d18d250296088c39487690e7a4e440dd8d78a723033c25581d887670ecc2e2929d1a4a051c69b80650ede1d1c6b4830f254e09a49c8809519d2044c0cf812f02be53d61df8d08a21f01943b781471a6e12443a38053260234941df8d0902be443c020809322a6043c05d8d69061e0694097510f828e34dc032876f09224c046928c67221e4cae1d98d68a603014c12080652386171402293eb04024a7418f830504d2319c6b481a9067a4ee40ab8ce9287a332a887c273254d12466c385c501ee03ac0788d4b190e319c05d929d2ce235a46928269254d051ea0c8d87047645a40a380f701d6352c15d8c86828f051c19c8ccb02ae35e4b3c803b232e1d54a1881b904230f0c6844147847645a41528d790672332c2e281470eaa1cfc1198d4b0576321c0e195bf18ce4a741178d24828f59f41198d4a80cb04ac30786990c321a143a8806504760ce4b3e9169199635e4a188147059206e46c68d0901f6516c28b420f8b82170c2069419082a361420284871b19019669b92031b1a35e43bc820f00ca057c0b18d091b1253d4a2c8d85005212442e68c87042203ec995420f9af21de401d85c5260208a4b2a967b041e078c692804527d608fc100831f24ae35a48878c8701d20394b3f510f80aa17042e1943d19d20d744e985cd1b0a125c29f840a841f443c107820b190e173415280df092e3612b3fcc67253a352a980c22901c6013cb2a8724a4071a3434d834a828f055c08881470a361a3434d86930b821a14041817d2406) (ReplayFast.packedGroup 6 0x17141918b411922014c07f8035222a022411082411b16363607980ed18bd362e6c38725238602b46374d89882a10846c84d8782ce05646684d398a3a1caa692c051009e34e25bcc16702ca35925a0c03d0072316a2cfc22122d2346a196c0f5287107d601d803d193905362e08be70bce2f82059c00703ea053419680fb016616dc5a040b3877a167c07d80530d1a183c30b86990d36181c2e085c30d0a07842dc85a5078a0f0c5bc849d084637b41f385490a2611c4b32946901660caa5bcc6170c32181c96c80df01b611c414f9549005204f40fb432d83ea001c1de85b10786142434d8685065a2de4681d42116e92de62e2927304052dd62e08b750bb6179c5bc414d83ea05340038c9109f6323c1e18cab8da23212463c115239d07d60a6800718fa32ac0fa433d87824efa0fac1f51a1a107c64d8d2518b203c4463833d02c2058c68195b91a210cf619e8cfb0f0e33f40f1804f045e00f439287471b0e4bb466c4d878f0e33f407e809b2671231e6868d2518b203c464d841f067a33ec117803d00a6011c30c860719fe50d4b25829d118e361ca1e8cc102ae43726c3cc5923ba26b26c2c78724053496692948c867b344c19e8d0309f6508a643c5092ce50cf66558d0d0b8a08fc9f5832304020c1418f8c9b1af234440b18c87067a1dae232948c867b00ec6828269083e18643038c59053e03c40d4833d2cf61dac67e4d7980a6011c30b86070b8610ac27d817d07ce58f42384d69891244a20a6c14d279d352e23b84da9a4b11946894ca782ae56925a0c59f03c127d62bc81e091ef27d42ed89f288330e0c37341f78d32170c342962d07cd05360038419029a33640fb8d1317e63434075804b0b8613ec28484651a22326c1f3842102c600ec0cf807f1a0a030c1348291051a33fc881943521b907de62c91dd03eb1424689414d8832001c0fa814d0a1207dc1de88f7033e067463148f798a6068465341f798ae001c0a68509193206a41de8ce4829b031402385c1029a44a447b8071081a10acb1791fb021e045c0fb85870b4a4e9467b8d9d19a606f48e749338a3a473a0fbc08507860f140fb8d35126633ca47bc14d0c2e181c2e183e708e2042447b85b509b523de30386170b860f9c23881090b3e17040a691290d32012c06280470d0a144c47b806f044247ec0878117126633c462b8ceb197e104c01c80e502ba1474395858703c124ce0258d9318de3674669803901ca104c0de815d2426518247bc6070c2e170c1f384710212167c2e0814d2252011c8788d4b010e4f446798d931b3a334c28e8d251266061447b459f808e1a642e18083010201b403d817b1af20f9a0a6c0c50c1e185c2e1814d094210a408483e70b3e05ec6c2459f818a185c307814d09420424a4384a6829b185c023868d0c0e17042e18059084637b48fd83e708e2131c264848703c205ec0a641f5818a001c30786170b82170c0808bf303ea44a42118ded09460f9c2bb885f08ca36140f041f588322d0400381010b3e166423281f48b3f04046b4859f124936160238699010201b46bcc13b1a9535a608086990d0a144c0b98d5f8b4a07826a5c6990d0a0f942898173291204f2692c6190d3657425a0cb41000d321e34286990a252d065f9810119ee36546cd8d251aea321c65e803b1b4213ec2328d9f0186058c3ba8291051a15d46998d590b0e08ac3338b409a4b067c6438cbc97e7170c21494ee883310646928da1018a001c30786170b824f0c251912917e62fd66cd84791b292fce00384fb0b8244a434c868d0a8a34dc9d28bf317ea17645fb4d3782da2e22692c4191a2d34262e1809508ca49bca5e4d0780aa047c1074caba786344a20cccab000e1a6434284192786144c689859b021224960bd81e0883310640c786190d360ef41b745df8202078220cc007083213ec68944199a1a03ac6558c9b018a001c30786170d3217042e186851a22058c20c84770942108c6f683e70a3614fc2be937f198252dc62c81110116341c8e981c3258d10666868d11083a32ac64d8163124a03ac003868d0d3217048948d0b08f23424107811f0a96330428e8bf317ea177c20c4d099a2232ac64d8c590352341436883b71a0533a62cb8ccb8dee15d2655c0070a1232ac68949259a1a3444062860f0c2e015402c8c37198212844928d0a995705cc87f95fd031d321e2848da098cf4b8c0554007800e319c2ce8d8c98cf0b1c00385971b1930de346869900aa01642a5485d822a0512108c053254501960bb842d0ac1001e03280071b121b446af8211279e362c38783c3076e15d46848d6908be2172108c0071b12361c3688d5f0766162410843b38b8230da032c715279e362c03283b31b12342436883c31abd26fe08b9152936f11aca4684a0800f001c65584ff1b1521760d38c668923045ca2c42758d1a1a6c13a43b38eea001c65583b318ce599c2488ce88ee7117c9cb43b3834e0eca248c19b07671bdc6b442dd8d0a0ef437c42c78d321a1428741f581861dd42ba414780a6547a097c5c10b8657ca032c00709fe32aa012c0fb03c1001e6c68147000e0b749fc82c718ce34246c5928103ea352c07980651abe04bc0b083b31b1251dc6658111004a04ca1d9c12b2c7d0b7616e85b11b150b760fa806505b90b1e0328147000e07d40d18d09058e0b76a14927303ef)) (q (ReplayFast.packedGroup 6 0xec01e803923a6314a0a8cd2506724f5a001c0b302ce001c9e1804702a209041fa84bd0fa21ebc3a485e500061424657803b0eb201a4675804b27ae50f464440038f56522c00183f10bb6254c2b7891487eb146c0598167000e4f0c6c780510a3a333c0b78b8919da044c2848cb28227065c0894241800e4f0c059823b81c60cb4a098093297905460b385590fbe1ee40a880f501e60cb46c78d4f07ea1e1cb2c41518ab21f8c88794451b1d04ee003800d278602cc2e085c32252108c6f6847707ce146c284844508ca15bc09d941302a104ee00680070b86108c1f384650a124f0c05993fd0b124fec09d8c6a82a3059c2ac910f0f8631ac6598039034621ac03440ab800e00340a880ab01662de49e1965b0b86142411d8d651ac63184652858901ea119401d83e708463584028872b0e4a14743a38cc50eb2341c671423b800e00349e185090b96054405580b316f2596c120800d000e14249e180b30da2365c07a823a8227044ca0a45cb80761b4465b4241800e00340a880ab00961b44636876b191d08ee00680b3000e1c943a386d1196e31b43ac8d0919e105461198235045e350c6438d1e815700340598007015605440d1850919490546003800d278602ac0a880b301da00e45bc965b047652046b040ab800e003405586d10a1232da055c15101662de4003800d2786596c0d1823b0da202ac6c8423b8b86108c1f3856f27d105460598b79000e00349e1965b0b824ff406a93fb02a2359411a80ab1b2237b429f932719a102ae11a80b3034603b401c85c500a2522c39287350e8e4c8c09a92b900160c1469785cb015505460598007001a4f0c2c486d11ac504ee05980070b8237b429f9327199d04de08994d481ab001c284800d801a1a643428513016603540cc81a71b3a33cc6b894790da2359a06ac13718dd003634c8685000e21342148513026e02cc023868d0d361cc406a813b18de03b40068d5504724454043816b068904ee0858d54801b001c023884d0852170c1f3813b01aa02cc11d8167026e1704637803902a235a443d800d0842472a0a8c0b3026e21342e1800708520f9c11d804701aa31bc01c813b02ce3624692883f0e521cd400640d58d321a14426851300aa008c03691c104820c8c06a400d816608ec0b385c3000e213421483e7088a04dc02385c118de00340568ded01124f440a8915282771a6434285130b8a088468d8d350646080c9df8055021604ea006c039015a052c0068c8128a2322241fc0b30476059c2e18007109a10a41f384450d321a142898137008e171402980ff18de03b443a82211a3604ec1014731816608ec0b385c3000e213421483e7088a1a643428513026e170407982330e6203fc6b48d89107e34946378875828e00e4394871d0e6a02b4044800d011a4cb466e483f8b82001c42687311ad2362434c86850852144c0a38233016603cc11d81670b860f9c222813718de21d401c883f0e5209a413687352226529c66d4731800e21342148233016603cc11d81670b860f9c22281370e6221ec63784211a79362e30385c129f24f9a43dc5c110eb21c443a85d910f534f601c8729107e1cd4134826d0296444c63f4731816603cc167823b02ce170c003884d08520f9c22281371a6a501463780390e623204210951c8e6302cc09b884d0b86001c21483e7047631bca0282cf1a6a03cc0b38445192200e42e0814b055a1cd439887290e723624b2e92dc84771a643428007109a10a428985c307ce111409b8c6d016603b490191c3240200e411d8d8920ca34f46c5967aa40702b40a5808d191e051c6784d8b98da186430385c127e22de41908323054235bc6978273135508ee426813718da48046c48d9100a202cc07680390b86001c21483e7088a1a643428513008e015c9018c8f01fe051c3c38cf11aa6023411980ad1b161cd49ca823b0275480e07680390b8217140a587350e621ce411d821f054a56fc6bfc1bb1afd08ee110823b16f2522a900c0070b8244a42438d9e909b36740598d9901ea001c2e18607026e185c23883e7084610340fb93cb02ce21342ac87e30fc21da49008c6f1b2600e40cc81a700a233cc6b8919728f208d46b3520181ea077a426c0b3000e170c30381370c2e11c41f38423010621328e9cc5b06463182426c84d279e50041db93e4909f11dc2c2484d9b26146c28e8b8919a504de059800717e604dc07a8d98826f1a6434281370a2506be6798197197104de0038bf3016604dc9d1940b088a01646838d872cb64f2c0d785e50f5e1f0c2618d971b1e333c28e85588bcb012442785db0bca2134034484f809217044b4884f0bd201a20d7c5c10bce17844b44137826e001c5f993e50646474c9ca813d021e02cc9f8965b2796001c9008d9d1a62334c0d781b129bd48062e08cf119b632fc01e822f009a1cac28d851d1bda33aa8e9d3e501660c849e791bb99e6066c6b849bf80aa26fa09bc007008e1a642e1868501060204036807b07ce04ec2898137244a4f92887c41d097a46ec2ac4b418366031a2cfd25f05b1035605985c1000e10a49e88ded1b12361c9eb8bf318de001c5f98b410166039c2e1842907ce1114023860f0b8a052c39a87290442346c2cf8057006a021c08580d484831704003842927a237b46c493d70b860f9c22286990d0a144c5f980b3008e) (q (ReplayFast.packedGroup 6 0x52c05882692c6a346c3c38c7e80cf001c001860709f6140c0fb861701aa11c405981cd008e170403380531ad21e1cadc96731a3604dc97a943d1b2a1054b304137800e000c215860709f6140c0fb861701aa11c403387872b7259cc68d85c11ad202cc09d815f0b0e042c00984db091633dc6398d9501da105409b4067816604ec06a8007000613ec28181f7088a076442f814d00ce314463d813181da1d648ed83f080cf001c303800309f6140c0fb861701aa11c4009842b016621ec09d815f0216111402380e700ce01540b891fb010e043c1108131282a1d2c39b814b082a31a20ecc13b0b0e181c003800309f6140c0fb861701aa11c40858013088a10ac3078c9518e6052c26d8735094e1d24867801519ad053609d8007000610ac30384fb0a0607dc30b80d508e2042c059804710be51dc0338c51191231e420a9327046a08a464294971901019e09d8587000e000c215860709f6140c0fb861701aa11c40858013088a05340338d4b25c9019e0338c54829b02cc0db81bb199104ee2c38607000e000c27d850303ee185c06a84710216004c222842b0166314c65e84db08ee122c63b92e5036e06cc64b947719310356003800309f6140c65c813b2b7a001c00184fb016603540a68c9119e636843ac885f0e8a364c39c8b40829b02cc0038bf301aa0cb40af813b2b7a171494e800309f634ac6468ced0096366c42f8d93045e105408940d58166057c09d95bd0206001c009800309f610ac28180470d321a6c02980930f0e454c087812902e2433c0438d251b26088406a841528290356059815f0026001c0018053008e024c8a9810f02621d343ca95b90b8a4a745f980f501aa34ac1868d628277040c2e2929d000e2fcc00980030856011c055813b2b7205340c841af800e000c27d8d98829b185c30780590942015c024805501660cb40af80070006140c342869b066213ec2e08d93029a34ac6b68c8d199e0c3c0db92e111d20fb4470414d800e000c27d84111a62334c69f8223194d04ee05980ab02be001c00185030b8a4a740fa801309f6508409a874b0e9a1e5406a813b1a62359c6d0822d10be364c0288411232d04ee05980ab02be171494e80070006140ca108013026a1d343ca8bf31ac6512c69540d5800e2fcc059806101ea0d446b140ab800e000c28184fb1971004e003800309f6140c05993b1001a56f465c8007000613ec05981a51ae10036003800309f6140c0d780b2800702cc2e2800301aa00340098233045e354c94e813a801b035400182210156001c00693c32cb602cc30786190c0e17042e285c3045e053423283e70846076410f833904764fac100929d063e52ca11dcc9d1a56348c6618d270b1204440dc893283b3171469a929d1a35053605980d5000608bc0558221046601a409dd3cf281a58dcb1c8c9c80d3186430385c51a3a59249f54013845e34ba001c007001a14240018cb70166509c055806902a2001c00693c31b2e03d4b2d811319e2004c6848c6c8027000c0598007001a4f0cb2d9427196e365c07a80ab00d205440898cf100763644a4587690026011c0d1932703b2334402a943d1afe323a034c0130166001c00693c30006365c07a80ab069a596c2e085c32252108c23b83e70a1215bc2228465284e32dc25e8c6d0482068c3e8886b0e51004e0018007001a4f0cb2d80b30b824ff409d8c6d002637b429f850919a24c9c9fd401381560d3409d8241000631b40598007001a4f0c6cb80f52cb605446c88013088a001c00693c301661424a1393fb0e4a068c8e180ad00165052009c0b3000e00349e18d9701ea170c1f385090106509c9fd872500d2068c993811323861e84a0a8cd12876002c0098b89015a146c25594a0827702cc003800d2786000c6cb80f50156596c2e1850908ca509c9fd83e700fe108c0a8811325d650ea001c007001a4f0c059823b0166000c2c480ab000e00349e1965b027605440b385c3029a00ec392806923861d1c3d085cb07ce01fc1fa8113287617949758c6a8bcb363c99193270026333c1f983392cbd172e003800d278602cc2c4844508ca31ac0d182e7ac5602b20a6c0b30006001c00693c30a124fea001c0ab000e00349e1965b027605440598167069a170c001844507ce1424041814d05ce0904394872b0ed2146c2e58c5327ee2e24b288c9903b206d465445cb82a2059c1a682410e56020c089851b0b964f3c0d18c690a3a2e2462a45cb98ae59449e742e7801a001c9e1965b015604ec2e18003088a14240a682e707ce020c03f81510166059c30786171a12523405e84a10052172c01d81130e5633ac28d851d02a632fa2e5c167195e326463b847916821cf43a187290f5e249c2f384c085cf05440598167000e4f0c1fa8cb300761caa0a6c007278602cc196948d2825000e003800d278602cc11d800d000e4f0cb2d80ab0276000c0a880b302ce0d340a685cb04821794392806923861ebc1f882e70a1232ba173d3c30a1211dc6598c99098611e43338c77194203f417345e582a202cc0b3834d048201a43d785e48b97001c9e1850908ca32cc6578479291a31da0a6c00d000e4f0cb2d80ab027605440598167007601a439487af0ed2172c2f284650e560fd426185e10299179600393c318d6130c33383c118bd172e05981a303bd0fc60cc94a68483) (ReplayFast.packedGroup 6 0x42c071842d09b604c405680ef01ca001c6414131802610b408580ad01ca002c0718c7d0262122c26d41318016345a085c0ad0016042c09885b50b36345a098c0f1001616dc686410b815a03c4005868d0d32042c2a585490aee019c2d28d0c821702b4005800307ae1a64342810b026204ec09b8133198104ee68885af1b3904de2c380ef01ca002c02f8063000604dc63e8cff1a161e1c1e5851d2cae4c6c1f9413780060f5c34c8685026716bc2874131815a03c40058d0d022216646cd411180060f5c163410b815a039407885c10b8604bc2058c8d092e366a06ac42527a102ee0b981e0816750cc00140ad8016316463980b3015a166463740b382f24efa056c00b18b2038c0f04013877e4efa005c06301c6000c07680e70016004ca098c510f0e31740568c69079617340598c550176315c08a81b101aa0fcc25293da81ab02b4634851d18e631b4245859b2c4502ee97a8c72816703b4009800b2826039c628878718ba02b463485cd0176014ca1e80b28177000c2e080450176259a059c01301da002c0738c510f0e3174a0980ad18d2173430c869b0b82315c0598c6306ea274c1ae8c648177171c62d40b3802603b400580e718a21e1c62e9413015a31a42e680032c6e316c2e38c570b8231940da8ab68027002c07a86190d3617143428041253a004c19680bb1a56014c04987871ada34ec059810b19da0dd406a89bf066232cc6be830f06ba06d452b410b8b8a4a7469593a319664a9c13492d081ab004c0058d85065902ce07a80130b8a002c94e8d2b065a1e1c69d81e301261db403080e32659004e07380130166002c1e08cab191d02ce073801301663224001800b0b8a4a7463f85c70082038c2e0842d0216035464085cd12d202c2085c42d0006039c00980b319120f2c00585c5253a31fc2e3804100c6038c02a8171010e08e464085cd02161ed41ef410b83c60184a2740d580ae02c2059c0e70026019c2438c94816306449df40ad8912019a009c0130d0a4a0400183d700a64e8c055c6990a2d004e049800b0026468a033c5c10b864112009c0530082024c8a9810f0016171494e84770916122434d800b0f0e016c001803f0c3217046a08d3319ee36540f183cb0b8e1734a368c1f0f761c5c1bb8189176100361e583ee801703cc07a966d1b1a353c049941b1aa9001e2458d588007001c059800b000636345f9801280070034005800300ce01a61108233046a08bc0348d42800700340558007000613ec28181f7088a02cc056813118e6217c63440ad8166001c001850309f600349d880b10ea2181c0fb861708e202ac22285c1015a03540888015036e1d2c9ed87370a36052c6f68c6881ab001c001842b01aa36548678cd681ab217c666947719d5019e05980070006140c27d800d276202c4055815f0076014420a8724801b001c00180ab01662fcc0338d0702161d643a5800d01621cec27d842b219e364c028817100aa057c01d80471b3210445a0919719220884b1e4067800e2fcc05980ab02be00ec005800309f6019c3a58d991aaa334c0268da110be364c2088233232d019e03380b30156057c01d800b000e000c27d8d991aaa334c0268111002a368409981cf10be0c146c9841101aa465c3aa943081ab1714110822b040634c2058c007000602ac05987470eb213ec28181f7088a035400a80b10216341c669410b800e000c27d8cf28163000c62b8c5528ee31ca033c0b30156057c01d800b000e000c27d850303ee11140338bf31b1a4ec4058810b0ece1da406a8c5f260231a2085c0b3000e000c28184fb00ce2fcc9d8800b1b1a02ac0af81de8163019c003800309f6140c05881f681ab470c3a382e680cf019c005810b01aa08d41198d428217107c0d740d581aa004c0559475016503560098607000e000c27d850303ee185c23880b30156057c01d800b088a00346cc8d07083e35549f98cd30466130c026897280cf002c0098007000613ec28181f7016602ac0af803b088a17040d78067083e0ecc2ad8ded27e605448de40678016000c003860f0c3217042e282211a6a35e4164821e8027002c05980f501e6353a005c007000613ec28181f70856011c30b860701aa11c4085800b026e32bc009823504523294a4b8c9e802702cc00580070006140c09d8ca502ca035462980ed0072019c0098051082a449209dc0b301aa001c00185030016314c07680390856181c27d81f70c2e11c40858013088a011cadc819118ee015402480590296325c657873502b24c2a005c0070006140c06a80b30d361a1400580ed01ce3144adc9673065e318462d830d16e9002e009800b0166057c0338732826f019c00380030c0e13ec28181f70c2e035423880b18b8244a426383b28017019c003800309f6140c0fb80d50026170400580b118d2362c89440b1801602cc00380030c0e13ec28181f70c2e03542388013088a04c40a580ad8006001c2e080b11ad202b467540b19912217c64a40ad8b8235a497a8d9480170144059815f0076181c003800309f6140c0fb861701aa11c40858013088a10ac02384150162329c39294150e8e002c09a80ad060a3154967805518b6064495c8c608163181c003800309f6140c0fb861701aa11c4085842b008e08d4117822901623184a4b8c5c8163001c00184fb0a0607dc00984450166)))) (q (q (ReplayFast.packedGroup 6 0x468201bc037094e017425ac4a503be167c90684b48b3f24d42ed93091271129e021804709ce156c28a43f191ca179c475420f92de179c4bd41898846083c0d788c507e20624484837906c622ba107c1af03be129421a9359108245148ad88c910fa15a41f8820e894b1c4c01b44158c8a0fd621a923083bf00dc0ef83d9882a245a0efc0370086010402383f50bce246a01bc59f006e077c98485db1231023e0269214806f00dc02ec1df0bce252201bc1df006e179c4ae4037886a077c31785bd035e1b5c1528037094a129c39885510aa615542ab87330ca212acb0788451082211c3e387cd0fca456c39090e520aa11ec23f808f226615a4871819901da0f640288db509ca1cf439d87190e52470c124805c8e67010c023892f12461abc8f74731894e06bc0ef85e70d4a24b2392c6f71bb11a9686390d12c1d129e0d781df0bce129c89987ef108e469498481af0df64d1a253c4e1094d17968d29346894f077c0d786fb094d172e35986af11d914668d082fb22fa08743658518894b06bc0ef86a50d6e1bec8b19209228a4d4c8d284a5125916ae8be89d283bf25ac2f081de8b3f06bc37d83bf0e2912d64b785db261225da253c5e70bb6129649e897d268d108e4a485e7128510560218041008e0fd62b785110b6611b21dfc0750086010402380790d5e15cc288851708da139c97b41af835e0bbe4c0807500e601dc03c85e712e108ee0f9949083b309bc81741af835e22942f388ae835f006c00c818d077e06bc0ec8043008e01d42c380790ac2144403981e10dc601042ba84450476073c17789310aa60cb67738df1033a3e4a177c01b00ea054c0208043039e37343cb8587003e01e40c18f8b1f263e5c0e1857f23ce11dca248f8f0a3a518a11dc86f0bce21e20ecc07500e60efc2c381e1035e0a940218019008e01e427394a501b6076428a86890d42437c26d823b10ce21948ec88788477010c02081cf23ce08ec0c0820f11f108ee0258043008200dc0228ec71ba63e0c7c98f91035203940b1822f1f1a042c1dd8f8483b3197c362870d0a56006ca2c855100e60064a5280db09ce146c1df8587035e1b8c36f804300820114023807909b60fd420a8189047611b40ec923709fa12942378607273244641e082ef0652108c45f832d0dd61804417918321d60c7caeb8866894b154432f86c50e1a1b7c218861722320bcc196842392121784482432d917e1bac417883923061c848d4858d039e219a11dc18900ea01cc1df858703c206bc3718043008e15d428b86b3047622fca67423b90c20cb411d44158cbe0eec1db875f223e0e8a1fac25f252a0dca1f8c39303110efe388895d0bce25521dac0430082477a0d7c1af0e221c3c4b041af80ea01cc0218041003601e42c381e10e1e21f40e783b50ac2054c49f85531dce37c48068f49033a070c7c981af1ced0ed643e81cf00ea01cc2c381e10036006403c92d3125e253c0c6897b09b612cc0c18f9086b3158428a4351836a06cc750432d91de23d425592d311e50c7e8d486012bb50b9e0de8f4c85bb3f641878ff4858f1a7428b42758d021a3c28b42418d3a145211dd5c9120108467c584b51e89083e0c2818311190836774951b1f2907de6df8edf03323b320fac1651e1d077e984896683b318b431a88c2835f006c4a341918116039463395be83130b8ca7f41798b6e3f420a6d17d1152176c452414b85e60d4caf0413b80ae014c30f8613059904de07e954c825f03fc09741338b3e0772098c4232b2904be212848909ad042e333841f2431038e03e808127a643ca06ac1b102b24432064c4f50a0a1a7a058c27f24a5016e4e885e713a9005e84c84792129001e005800704ea3302008c60705b9001e9df8011002e001c02d8775016216bc22f85748163016c00b800307ae1a6430c86070d0a0ed41df829b0646145a02dc01702f2004400380e300060f5c34c868521e64e5c010802908be145c287813d085a0d62008c01100b602ae055800280b7004400b80e300060f5c34c86850a2a05ec2d54011802e001c02d86070c2e000c1eb80e3002200a405e846b02e615bc0f040ad8e1a1c52008c1730d3617143428011027a017c94e83b90655016e00b800700b600441df805fa856320c0758d4e80b70c8c00b800701c6186401483b5077e205200bc00b0d1a1a6c02f800b015a336408a80170016001c014941b1a25005e0058cd9000e010407185c5002231f4074809119fe4a7467d805b002e016409784250162035202dc5c5253a000c1eb93dd19b20044b349645234229cc4c881851551005e001800b1a160f2c02d8061007e33f4b2b81e3002e1c5c3d0877928da032410640ad800e002c00183d70b821714056820f0022015c02c8c7d01d233fc94e93dd2cae25a2056c0030016001c0568d0d25020464055c3d70d0a02aa056c00b01d603dc63e8d8519fd018e243806680bf343407580f718fa33fc3c3834a802301042e285c30421001e056810b000e0044077800b19fe038c05d80b280234efc05680e5001600443c383bf18f900469df8131000e0354097800b00be018c030800302660efc6888cfd2cae342c1e5851d07e653343e08011289d04ce9df800b077e330206ac68d0d3203542a54131815a03bc078800b1a1a004c6a74007815a001c078800b1a1a03bc1e28d4e800f) (ReplayFast.packedGroup 6 0x77e31b824700e600dc03b801705da195421980790036111426b83f10c06010c0228d511e0640ac6a68311061e201c3f98811106e19a4373897a832b005c30188c5032a232200fc0411c160abc711401785de0fc430181df12f61aac15384ab12ba0aa400b8579127a48244a4401780e601e400d844509ae0bbc00c803701ba010400f80472642101400b84491b650aa606588ae854f077c1f8807300f2006c22284d7003200dc06e8043041e0a9c721830f061a3a6c1db8e94854f077c107860312f618cc1f886ab0daa01cc03c801b088a135c15382af05620aa4402882f24210aa61f880431962353418783bb1ad50a9e301897b0c6601cc03c801b088a135c1f8948f121221e41c5839320f1083e301897b07e21aac36a865500e601e400d844509ae006401b80dd008a34a473f9211106e5464158903a83bf01cc03c801b088a135c00c803701ba0114256819503be34a46968e7f207618a415782b12322201440741df803201cc01b801b01ba0fc40218041008a077c721820f05323c541e083091e19083e1dd8f1d055e3c0a0efc3f1061e0c340ef90690082384c30183bd10fa068c7fc41df808201141db83c10531065631483f10daa1aac37284ad0c521954219807300f2006c22284d705de006401b80dd003a01dc41b882f0f9a1f54334819508fa322c1f48805246e0a9c10f8e86832b12b431482af055235ec402405d8c3e11ba00dc20f006e006c46e805d1222093c301898707e20dfc17889810c4e220438c934a80bb083c00d898100ba083c01b88dd059e0b4c0ca88ca80bb180c107801b130e00dc46e83f100ea01cc03b807900ba248437188cb0712091c866863112e10176107801b13020fc402e936f041e260430189870c4e1b5401b88dd0c920fc40398041008e01dc17688cb0712091c8668d4520a238140ef883680bb180c1078987006e23741c988cb0b96220200dc05d294a006c03a815300321b1c17d8345076e063485d4195808201142cf41898c4e554202ec359056a0b3c30180370082006c00c804500ba236c48788b505a60e94464829910fa062c0c0860310fa22d438883bd12c2073c7c5405d86b20ad416783f1006e01d4039801b003201dc03c86270e2252941a68195076e0f0ca7f805d03122144430955110ad0d661ac83f100ea010c02280790d8e540ca52895d0ac20d3449e85531e3e40f41db830f20f50d66301897b006e236415a865d07e201cc00c82af294a036445783a5121242b4388936f025a0d3446283b707123a7215ad4a5056a0fc403a80790d8e540c1a683b707821584a7f873706b2228444b86d311091cdea7f807500f2158401b88cf119a22f4369c5530712415a1acd4ff07e21b4c1ac805d2aa51b4e00d90cb25d242ea2c8c1bb03863cfa1acd4ff00ea01e42b083f111fa23d402e855320ad0d36363801b00ea054c1a286890d3a01d4021804700f20d6215ac603006e01d400d801900f2236c45a82b5069a529449f81530d8e0d1438882fb12c215844a78195121e154c0c38bfe856b180c4bd83f10c0622d400c803700e6036446d86490cba4ddc2bd857d12c2253c49f84e10d4e154c35d86d3104e208440f88290f061f548ad87bf0e4244cc9618521123a0fa421c84a1095219a42c885f3036e06e415a4735861a3f5a399c6c723a91c6641790eb06ca06144a8405d8c060174b0f88c880bb0e2402e46ff8346065c6ea467f85f60d2a301c70f05df083c1774017802e3aa2253c6b326c10efe36c8602860f3bfc70381a31fd5083e1078735072a0c1c31d84a6860f1bfc1078735072a01dc0a5803700e6011417687190bce230c4728307204e0e1c43743078e6a083c0a586b700ee0e5437f8073006e0bb438c85e722ee186447286a71186010c3998efd1a8a0c1c1df93810846245c33f89348e67010c0208273061e36ea38cc073006e01dc176814b0e3201144b588eb118a07cc81483ab115d1bfe1078735072a052c38c8041008a011c16786ff0e6625ac47588c503e622bc1d5903504de37e2399c20f059e1bfc38c82d30e651cd60a587350d6e1c6448488eb0e620df443c47358d6e052c38c85e712022394398837d10dd1cce2f388c2847718f4237420f8476083a398c2f125a91c6601b88d9006e179c46946ff873e53fa371c041008a09641c993888b9743343c09576894b0e9c252459f87260a6211dc6e304761bec38a43d98d460ed625a934c84770ed411d85e707b112d69b5882e876b49fc41790b726b208ee0a5823b11d623144b5862d0769129e12c88e6894b093cafd444787061bfa11dc6a3006e236411d882f0d6e42dc38d88ae876b00dc46c936f1212093c1d3837f2ae508ee01b88d9008a469c86689092bd223aa0efc4470fc906be87590b7075219da0c4c04300820ed47c68edf00860104a86414d809a329a02ec38b10a900de020804503be12940c48269006e1acc0a685cb12de07cc02e890f06f606bc1d18df6835f02a443e414d806e1acc0c48269094a077c020804500ba0e8c0a6805b120208ec46f414d806e1acc0c481df00ea01cc03b8079029a238caf68858829b06bc02e818904d200dc35984a50746077c31b86a1094e20bc8758041008a4d7c1d484b5029a167c4a1823b10cd167e8b195ed10c912d625a889c894f4334373838311bd017600d8019031a)) (q (ReplayFast.packedGroup 6 0x30b42f08c2884ef10d44578277168e2cf40238b3484ef10d413b8b171832313431b84e10b7e193c4544277886a1b6431488bb05a6229c05484b904ee3d5461c48bb9612011c57d42638e1e098c5b794b7072a1c4c9b4938116e62d6c5b3804716f922be51789b5115e229c4d848b5886a12e40c181cf21ce15a2457ca1d145e12e44f548a59dc2069c6e04263a6de1c3c1318c250bce30b2131c3050e1e52dc1ca88a50e264da49c08c3517ca304c13180472c65229645285730e1e227445781f304c70c148bb8263040a0e54457870f26e2524445048af914a1c3c58885bd16060e548bb92610ffe09140bf8ad1115e15cc577862f086a22a43248b16915f52dc270938115f522a636c9136914f18ac36c82470c920b4c334881122b6535c40348a5872a228e8bb860d2169228651285e7145d22765f288978bce2fba166c65b04be08748d085192962026c166488d810649a2442c2f116d1220eac3851291031b343658dec90ff013499b841324251ed610793948f33163c0cc959e86bf0dfc1af45f58bf217d4ab24703a48221ea335c66b0cea1ed2380c87b0e021c0c3f7879890fb0bcc195410b8466042a43dc847217121e61ce89c090eb10d49be921090df0e7c9b4486b877a4da2434c6af0a29219e31b877f0f8e02a460a48658db2568a21dc43b07a9218e3ef83d490c300e401e803f00763bdc6dc84651de5135e21484d690b30c0c3f948578cfa0d9242ac1bf02b61e74a4d90fc8edb0abc3b64017802e26fa343c0170d0d214600b93e2909b005c86d483f802e4b7a41ec01723fd0ffe00b83fe899f005c267483b802e43c2414c01720b5209e00b91be9043005c9a8481f802e4952409c01725990b9600b82e4901f005c8f942eb802e0baa402c017236d1fce00b916e8fd3005c8ac47df802e45ca3e9c01722a51f0e00b9100806b005c01a4087802e021a3e0c6e1031d1efe0ae8d388f7b1a64ac180028f771b7caa347b5a41e159a3d5c2cb25f51e8632f8657043d1e7e00b842d23651e760ad81428f3710743e9414582f6051206ac11501a90d9e35f836683930e940e447978db241da38cc61d0e311e563709262883318d420c478782da07823c1c16d28b51e06329879e8ef303fca74400d881e0032021c441008504de15d81368447088ca4f476d81ce36d23b5c6c70e5d0fee27683fa8ec713b4b01474d81ca56fa277c2ff09dd1d2635992668e8b1acc850432b8d660caa198c6b306611cee1d2879a8e6f1b6ca7847278456515a38cc60d245512de32384b68e0b1b64a8b46e382ba4b12369c03f245d18c6314950e8bb3095441e447d864e56ea211c38d071227121f8d0d329e50d7e38f90b305e24d2c2f9835e87d70d2c1a1812329550b3e0298059059e127c1f5858087df447406443eb87d6014c02c82cf07be0fbc1f8889f11221adc21188b708fa227a211d145234a1bf44558641084511f642990b506f211f41ca888e88fb1adc3f482ef11110fc61f8847d0c6221a223ec3f107de0b3c1f5805300b20f7c23e85d90fde20e4301863110fe49fc431463180da01ac0298055039e07848f191e48bb30b3c1f583ef08fa014c02c83df0bb245542b48435123e180e1ca90b48bb3014c036806b00aa05fc2ec81e123c9176602980550362172e0d98e5688fb11f421a890d0b3f061c1c791a888fb23c4153c1872a820e3c94782a687e30fbc16783eb1146244c4af805300b20fc409d92f288471b24a8a43f19282015c46883f122d6256a1f8c3ab0c52191421a86d70b7e1c1442288132b1a1f944b188ff048e0e6446043ef859e10e402c80530942196430792f307d60fbc45385e711650fbe1f783f10bce23521f8c3f10bce25a21f8c1cb108242cc8ad85d9128a20b42f3890327021c521f7d3470bb625b21f5c8bb12ca01b4035805300aa07848f18883039e47921efc6050c1612821acc1bb03863d1a0a0c51d02810b3e2c182ce869b3de423c8f7c865f014c02a8311837606e472c42cf859e014c02a88931d6e3e040e1909285df015c029805506820f0416142cf80b2014c85142b585020a4c24d84930c410ace359832e856305bca2683368553005c895918a854f0ea433a867d0ec61c02107c2f30d9a0faa0a2d1810ac1033e0d88144801f1cfc3de80cf001e0fba0efc3cb081e0f7a0cac03901e21c9a0a5c03901ca1c7203cc34117f60d1203bc42d263901d601d80391b6d01ce32387cd095a490a023c4b9227e460c3fa856c808b05740ad90728087098406b80a4808312e42568b8c806f1e748d887ef107615ac2f886ea803f18ec00ec299053e079c101401b81d611e406940178296005a00cce6f05663f8a00bc07300f2006c177871109b6011c02080170032246c23a846d0c0625ec01b88d907e225ac31690ad115e5544096890880330bbc38880190bce0fc4353807300f2180c03a807712de256445291d90845006600d8018802f006c00b8019925a179c4944017806e005c46c84ad0c8e180c46d843300e601e400d844509ae0bbc1f8801d008a01dc00f92af106e1f3423d83e9003248dc10f88d70b9a408a00fc04707e2011481f80431e4a0c34837830f076e420200cc0370b8e234a00bc19505de005c25684ab0e22257200bc073006e01dc00b82ed00f2006c22284d70032037402081df05a6083c136801f1b5d) (q (ReplayFast.packedGroup 6 0x46aa4b5c2c922d11e462f3896a8ecf06e47b04747846a261a00ad2ad03ae1d9c3b487470f2200544c08ab715f63b047868f151dea0c24a3f4afb89762aca55bc1d70ed2466496d804b1c81297e2f38a5e92d7178455b421192d60842163c689058d2a9e2168105154e136a57ac60d2b992476363807892230c243b747d382521f4a030c06101ea039c4888e951cfe394c721830f12392bc63c488fd0ac12bbe0df8f8881bb03e404980dc95d33f3c0d88f7c95c7199c79f41358cce3fc200ac01502692b460f68034959b394c1ac8f6c92bf1974251849f087e101a48ac0f312bd244607a89108fcb25ec48a421184221f9472d81c31e6127164e28ee492ab25544af4ab38bce2aca4bdc1b103723f1209ac97b026924563f28915037639224b1c15f12c5255607b8954954f52942b04a7d9dca13fc80d4a71914a081451dc5c50d3d27c602589a8938b199c76d49bf8cce3f9a4d4c03d0b8e106c9dd4987845e40ca4bbc04d12ed25ee4bd8f4f061e3d7a16ec2dd06160c347ed4981846a08bc777497b86160c347a849778096392a0fac90903e925ce6ee8e23038236ba0abc16102be055c7a0496b8fca24540dd81b91c91009e28b8883004e021a4aec95d01da03d4705495d9bca03c47f740e592ba39bc0728de492d325a44b7896a92e312e42598a7c92cf259c73a496f81e203ac6d3496b9bde039473a496981da03d40738dae92cf0d648054965836e3a424b1c16502b23aea4b0c05301f2021a4afd2bf25763a3a4a1c5e1186124fe4a1893f1c69257607680e71b5523e63f288f892b73b9476081b71c8525260af894892b33b9476881b51e3925560748e74881f05347a38f3902be103a4a9cdc51d823c9478e8039009a056420d81b9233125460af81d6919309b4464494f81d203bc6d343d3a476100c1e9851681bb4a8406e47bf809a1efa4a4c16302ae3d224a2c15902ce3b0a4a1c1b703763afa4a0c5c50d360804159493f837238fa49ec2ab055e38ea49cc10509b924d698c93b5085a145242ac11510a91ece36382f306851d2e1db83448013057c3ac81130e9600243d983da8a67109c29981710ac124ce34b868b068924c62c38714925f161c36f86dd0e2924b636f858092530bcc06449278c0e185c237492388f2031c99e800c924337c40d08f9284572484825822b2065248611682312059247e11482351fc91e3e0eb91c701991e360b888508edf08b4a3f878d0f1e1d3c3b7942d028524760ab9453286120f68bb82fb107920260fb81a71011246e364854a92334ac49ab48598152113a3cad2230f2a4e2c42c4917833e06846db41f79f1a07da48acf371f1606dc73147e58fca07040da81bf1c951f9610881b303623942173c44d05ce06c472c444d9f2e0b9c73d4191889a064423f465587c600d2123c635048e1b5421b8655122a1f943f6883721ea19bc94f49158cf219b49bd4913a2724a7a3e4c4b30c8e10dc23d87c9269924460738e9a90932124b07459f886a167a487c6b30b821b2c97844478496111a18cc6b306312046273855d0a29201e36c84b9086a19a4408915b2b26201a343c0530d0d2436344869d0a1d24260b1816702d23b72482c6110c361282481c6170c1e1282480c02901b123fe04d80a105911ed63da84d085cf06cc17348fd810255c247cce5f1f0a06dc79948f59d9e3e2c0d18dda91e7403c79081971f8523c609f91e5036206dc734440f9eb23dd47b98ec101e60144207811291df061453b48edaa0e29ea475c3a914c523a67d98ed7061a3e72473c083027a220a472c19d03323b82471c8e1131e2a9c53848e191c2273c0c18b9c91c306040c38a0891bf410c83a830d1e5d23766e58e17061a380246dce331faa067479748d98872196425048d780aa015c1a047378fea1632331c7ed0fe21f1c3bf91b1089a53b4331873691ab192c51348d38f8e456c3908798914b07a410244cd8352069c77544cb899a132c04341d9a072076413582731c1d07660ec8e00872f0e5c6f5900103523b821cbc397034a2292468c4b9095627da467ca1913c212b44f848cd9c423c6c0d19008919709cc464c5c705791e2603f808505d901060208789175501060208b8509662e021dfc381077d231630686052cd5230e01f803d007237ea460c18509b122fe7fb8fdd061a3b82381c1850e0522f61929489032522ee79e81b71cd50efe1258637077d22be2b284350ace271c0c18a6890af42cc8ad818528e2159c3008856914f17c433785649093211c39090e2871f0df439842bd857a2b8c4d488a716222bf41c78a3a872f212478942bd914e2c4415e8b0f22ee498430c825f02fe2b34329839727022bd21cbc8a71622136457e42bd914e2c441cb82bc8bdf0ea40c385ee8f3310d431484b90f3215a217bc2f7040122a60f78620914f229c3888b04914f1c3c58786a3161a229c57a94a515e228ec8ec8afc914f1c3c58786a32a9620d43ed8b0d0bc22c2c91b83e925862bf244ed11305650e3e1d48183187e0e3c1b18b0f06f24da4ad58ae89063163c41886ea872f21048ad8afd072e28ea327c69f0a1e174e1eb8002857b0af451d4397a94626a215ec1cb234a2b341668b0a84ef4c0c15e86050ba5098e1ca870f296e098c944917726de57a49308353048a0e5c0f8817f0e921c4c9b4938109f21d14365889d04ee) (ReplayFast.packedGroup 6 0xcc2d481e909fa13fc36f870b0e1e31941e08c5316e60ca4b39927504f92dce17183c10e121b7ca1b948516e5319638481e9006613c427e85a90dbe310414c869f18ae0bcc4b54c57810a4c7a629c5a90ae907a61dd81e897f7000c6578ca502ca1b4a2c9cb351286189c2c986ea83d30e6c0f4423b89e2129a0f4c03309fa16a427881e917f61584042823a97f700cc27e84f103d2020411dc6c70dbe1c344b58bfa83d300cc37b84fb09e213f42d486df0e1207a4042842d07360eec4b58b67047615d20f4c3bb03d200cc2d486f70aea10e427d863d08de122c385875f076e15840408171123907a601985a9277a07a25d4d1dd175231620f4c709006613ec36f89cf0c7a11bc1dd84f109fa185c34f861f0c7a16a414e831903d24c7c1014ba9aca2314c0cb8c56939f00cc2d48cca936f31ac3c848299052317a18dc0c90636317a019c711006526063c88943039e113247cc1a71bc10c766f981a11f2900ce18e93770065239e4dd8a1b06fe273a3decc6513890f4632e934517510c76019865d063a0f4434286070c2e000c42f87bd07ae01944db43d19762197436f934107a210e431e8621050a09fc1e3817d13022a9c25043d185961eac05e84410132128414b828f2b22260218ec0330e121b7c18e84390c7a3054239842d161a019424585010ac248dc05585d9290a02040be8078863b00cc3848bb10dbe0f4428281770ac2021418e88f9076e239a18ec17713021eac16583bb05c61c6418e80d9005204f4964892996f224a264ccf4b201e06fc7ca4b79a79e5004689431d992e0f7c18e82a091cf0f1c1cd880f18bd0f465d883d102fa0edc4c0844319310f4601988e701561eac3848bb116f205c42998c8d02a61584a908689005e02143c88343043e0b8c1e84b798066239c3878bb10aa22de42218c870422125c64cd23727dd239e8ab818f04b2071492583030d121a7416388e707cd2de63d5803317620eec1c9818f16f2125c91b879107a34fbca61866707a2250a5bcc0330726063c5d883bb0f5632645b3870916f13266055865d0dbe31dc2478c89a46e2bf2643cc89190d325e42f89029913262425c898e990f26344c789892b32265a640c2ab055e39b25d8c5b702892d6e0d18e2a91f30a64620831c9107181c30c82a087a7186414d43d1839e406a019cc79006509d613f828f0c4100ce441803309ea05dc13a83d30e220b2c0328561010a48e41e883c316b50f461e8876b17610f461e888f89883181c30c829e863b05dc08e831d01910f4e01984f502ee09d41e287110596158491c82e301be2bf41e8d0ff24ae063a13ad5df272900ce38882cb2c46220c6208275247248dc2b083d32476100c04086b3005a00cc1e88203017e0a6213acc41110609d40be817b078d09d63888c411106158421582751902322464c4c818e221584215827518820b2cb118883193205141658561085609d464b80ab190223e662888f90f2132062b080851902321a64ccc550e193106990871118821584040817d02e20b8c48e4c4191061c441e0842b058e09d41e28c8f051e31041a24c97812a02fc309870c991f110c9f74c8d8dbe054c3639342991717844c940bf817e02f2644c0ab0dbe523406e94030e0e09d422a930e990f49b48564c859e2a065c7db4c839326176c4c84c8182a600bc27584a7040531fe7f48667200531ee305927c98ab1814ab1444398aa110c7744c55a9d6069c0d28dc88887110c6f94be18bce17845f049dba986199c4b1d01b18aa3f320abc96302ad233e46788d10966276a441c88318f316742bf4c7785024992635c1cf1285319e97e846c98cb3e44630c19d1bdd317e0bb921a98a311343c848838e220e6c1de83932642220c14b818f18a24e5496c8afc98a31b7c0558c4126824c8457e4c41859605c42b08aa7085609d4386861327c2054a441c71126420ef41cd82cb110605dc09e90ff272a00a406d8afc91071c441dd83b70736220c3478c4091071c441cd83b7077631444418561010205c462ec6c726424a8403c4c55832e3ca2628c68118831c343028615053a0ccc4a88340987f056c9cd4c3584aa4962618d2fd08d530a627984a6982b18f42384bff834636c25fdc60523ad0aa617e82a88487090c16281e783ce081212ec2c30592015c30f825d04c2218a14ac295246d2fce8139047061a3bf2229c65d0d8e114c8568345123a0bf48fb80d710c52ec6aaa80de96f31974250813116eb0b1c1a242958a564c82141c29505052dce48e8341047208dc14c4b678c16544a5add4fd1239218e4318034968354b4334495182e215840428333040607a49ad42dd85ba3b6476e83091dbd1d664a891270eb11cd676d87351fcd2bb6313862b15d92cfe59f82bc966b17842f38c4096232c441698b1d8bce0af2588c5e71639044e0af811295f71aacaf7428780a2013c0258e84847b4b3c11e8287247a1a7a51dc03b007e00e46e1496b84064bbc51d4335866a1a7c30c896a92bb257457d4b0f837206dc7504b0d8a560b2c87c415782ae3ae40ad8edc96172c2c0da81b11ead2c2e7d281b91e652a0e4b88a82960b01440268f7495fb08443c8495d81e6257257dc95d01ee03bc6f74ae9807600f401c8db891f323e43338ae892bf127c213895e956f4f74b2582bc930f000c14c8c5f1a8e232c68e4981884e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac6334061802a063ca358709076e12ba00ac0a500121c441658c5717620acc0be83c702e20554013870f0cba1b7c0f684fb0aea111417b912d0572125c42f821105ba018400a840f03ed0ae621c865d246e325a0f6c0a500121c441658c5717620acc0be83c705da05c40aa80270e1e197423b86df015607b4222843905ee44b415c8497042213cc92990f329ba022495682dd00c200543a385010bd65042280ce9d033639a216ec2dd14bd13ce0fb84538bce264215cc65d09420aec1a041ed81560b2c62b82ed0aa2030c0fb8c870422124c31f82b8814b0eec159817d02e201b40418709004e2ec43888c5705961c3c32e80090dbe114c24b885f221607b427e84f109f615d434f80a5081f494c99a40a597620844013805d014a1e441fe883e83db442c42f84970aa2103c0f6925329ba2dd20f6c46d08e24c9428084f325fa0f34a3e9399014a07b49ae803488a70eec159817100da009c5d8871118ae0b2c387865d0012154491b87bd09f6114a3dec40f08721284a3493ef0fd226dc3de440f81863234571895f16150ace384802717621c4462b82cb0e1e002436f856110a248e42079459289a00a409090f31862254c1db83a312820c64159440f8e221584215923900e20b2c62b8851004e2ec4387865d00121b7c2a88453081e15d421c8c97894251a44a9c1f727dd103e64b80ab081a030c0fb8afd190e124c207863f2c0d103e4ae8ae3161608cc333840f12a5114e38487110e1e19741db8b7509e215d421c84530941325e21c952508d9323664687e9190d30c686f871906ed257e3338c3085eb009c27a850502ee197408c90ff031e478ca499157031a0bd43f9809b21ee2e7c2504829992e128441480c887a353f432e86df12be209406c860b005a582c5cf83d0991f12bc0c74c8d990e320e80d8c799e52068c7164c519e96070c73c4c319f9a06c47bd4ae395c630a68058f47037e3e42571cae30cce2bc67f581bf1f0929f671181a31e39273e53e89cf1b76069c77e4a7d9fd237940d48eda939f068c0d28e0480bb183402e4981887a02923f2c1190319009e38880268e0f1b7c30286130e0e30c2013c02700120b2c63c90f3005a5254014849928d248dc5d894bb18a226043f28c8291f323e470f81991f7523e60cd88f884771bfc3338a7c804f009c4e7802715e20b2cb118c2908da249c11d4c2995e20f5c0018c28804f2bc41a9802715e213d4aef802715e21c24248911e804f1c440134a8f951e3fc2013caf104e2009c57883b718ae1b1c3868b5d05e60a34159402795e209c43848af1001233a41db8c5705961acc88f8171004e1a74635c89d16b92ffe1de827095e31c44578939509ea14140bb813d023643dc01482cb01b62ec487f8afc95e3002463587110596588c6468c5d17fe2bc4388817d0ac2323c8564af195e232740c781f6993b4c849f74af1a30a2bc41e34c5d8e2215fa5ffc7110596588c3878c6b00120e8c5ff81710ac210ac236892708ea13f427890d30e1242b25ffc3b70e22315c62e83b700121c3c5ff83a2991f10ac23a4b73809a3dda37fcb730dfe06646dd4c8d8e2205124e7c5a90b6616744e74c6b8e220514635857f26421c3c2ba8c8e98d715fc62b80090e1e0edc1d18c5d28d645d2632c137068129f653e8c531b8a06647684c53832e068c6ee4a7d9f2237bc0ce8a7c97ff1c242574b0d97fe3912547ce0d03463c1a235c6070c2e11aa541c6070c2e11ca17bc2f72221273e98890ac8fd3199ca6146558fd2195443142f785ee0ca24b8c85520b125ae9c9923d06851f4e34d86990fa5245e0cf8f9486172fcc187830b204920264b88a83095a2a3a3d0c8e31f751e4e4788f3a851b07943d0427f9eba06c47d541e9846a08cc1179024826b04d480d4033a3d63b540cc8dc8801300cc2d484ff09fa13c40f482cb18ae00243c992eb0c7a09fc30c828d07820a6c13893ea8f27002401985a918ae13f427f84f103d224d413f828d07860f04a1a9417279d0a36346869b0dbe44444b58d0284ff31ac31e8009006613c427e86df04fe1854383869f051a0f04a39829a851b00cc13f86570b521c1c27e865f18ae202213fd0ad006607a46358457016e16a462b82cb09f613c427e86df0e121c2c34f933504ae09fc0be82ff0ac22144038886284ff07a413f800917620f1a004c0330b520b2c27e84ff09e207a449a84fb051a0a441428297255a0ef41db839300120254975844508ae064c08f85ed02ae245c307868d283e50d4386885f0f25245e36f81db0e0e1882004c0330b520edc1de84fb09fa07a414b8285051a13fc2788935139e111422b89170c1e1a34001941f286a17b4386800b10be2fec0af80090da633aa48bcc570dbe1884383865f0cae202603c817119191e4e00393d70006465c3698bfb0f26349c6b08ccd061a51fa0f4c1e9264200cc0f48c650b5248e42b0817d09e213f487b84fb0c7a20242378b0d246d202631e86572c1a1b0c2e086df0c3e0aa20fbc80903ee245ca998ec696e71bfc76449519bae068c76541e9806613ec27f85a903d22dcc1658c53078231ac4a891110d221c34982962308e92546635863d18a60f0401985a918ae07a427d8c9d00aa05c44a8879f2a01327601985a918ae314c17183c1123931ae0198c658b521c3c2ba4c5383d22dcc62a90ac96e7) (ReplayFast.packedGroup 6 0x3e040db8eb687ab189c829935481bb0eec06e414d8d120d0a06ec3b701ba1a3434d834501ba053437b868d0c1e14bc05642e78346382214ac1971e1908ee3dc83f282270b9c45d844c81bb053406e842d26321bdc38a83bd294a0a542d384db0a9e114422c84fd09ce01ac38a86c50dbe11cc57e852f0a661c341ea898e81bb0534665814d0dee1c5436280dd0a5214bc299870d0c2613ec23a83d50a52015436286df09fa1a7c17d820f109a02dc1d140dd829a1bdc38a86c50dbe0374292852b0e16044c232846908ae4cd437f83d509fa01ac34f83690fb1044e0a686f70e2a03742958525052a1e440a686f70e2a1b141de84fd09fe11cc571823b022503760a686f70e2a0a54a5286c5088203741de94670a4e1b7c27e848d15f911060a686f70e2a1b14ae2870c819f0454067433f9322346218dc48b0a9d0b1e08f894a829b0534346860f076e0b1c386852f277d0b1e05583b70d1a1a6c38a839d2bcd090e41f8344829b090c1de82c70dbe1b140a6820d0636063c1b5839311f20a54a56809526821264383818d227a01f4411431b858e053436f86c5041a0ef412189da829b0b1c14a93ee82272b8c58580f30466199c2f58959160a05340898f38858f0b1c1de82430e2a110436e8395031e0cfc4ed87b506362b8c36489b6867f14d412185830e810b1e1de8243058e1b7c36283b7052a322c10688f913b602540c7818d063b047c25742c7877a090c38a84410dba0e540c7831d12fa0b1c4ed8c8a863b063c2c18759058f1b3418d424389520de42a8894109ce157c16382430e1e0a544db859284870edc1de871508821b7437a839f073a0e540c7824312dd0b1e1db855f12820ef419f86df0d8a529455396230a9e134c03582c70d120c74ab5870c858f1b1436f84e70f760c6c23982c704220f8c618433f92820ef438a8441072a063c19f42438f6a04f410880290a9e03fc121433f8e2a1b7419f853592fa4fba19fc55f09ce153c10885350a664d0c19f85d527dd30c6297870d131f213430a89809283250438a82950f21250625489410aa2263c14a8c8a931f263c4cc86b721d2464a4a0c3bd085a1c3c1ca818f128225f43c8496f8a2e4ed40134941a62e160c4a043eb8d3a0faa3cdc5890f351a5e34486968b931abc2e441f582be07d2173c17f05cd1b6636c9526819f0564067414b8096052a257c6c7095d177e0b985de928b057c4a243fb81ea25ba03bc5b300ed0a3611b828c821710fc1fd40f781ee042a5adc0551ab51d9e3b3906c9323360c0da8cf88d0f32ec4c88d148b233a342c88e4d037239ba1b0c3a906c1123634f81db25f111ce239818e848712343438485104a2d6c12146ff81321bfa1b0d56d06c12fce028804b1d592dce0288b72965b042426d4741a152199c83340e9855e03a4069874105b1153e07f96228947185c30784a2884f153c213840488e71b8495a400180024f6a1eec63d16ce11ca0f5cb2d03d60f725d8c2ad1c052de671e8e89061a39f237fc6ff21e51a5e34b869b06352dd6330950525e52d6e15f910895a32d6c79342b7a5b25024a46946908720ada4dfd08d0cce417a4a9cda11282368c9a04759929e26fc4a990670cce1d62494c9291f9929f6302860d0589297e7c286671f2126fe4df80f501e6418a4dfcff301ee40724c8c19719e925964df8ff88eb340743ac8fce92bf199c7834955a1123f540cd9020922f255448b8ee903363b5248bc955034a245a4aacf19200e065c7dd49539e12199c795495182ca05647b1494f9faa3cbc0cb9020928338cc7ea8199204117269b496010b9124fe6b9819b19e924a63338fa8922b4b4422143099e323c441848ef688831bc438a42178882085a47cca8f0cce31e409a48f19e4a390c4f88ef49053343c3338d00904f0164a3d83fd15a11fa608492fa8cd3452433446258c4a18ac15e42f7a23a0d12103c2f7040d064e08c81928fb302d405c882707451dc65d6837d16e10c7630792fd09fa0c720fcc77103f11f4e313862913d113c63e98ff281cb13c407245a78b4e134a3e9c9651eb91ef64a88199032e36f23cac7951da2314c7c847958f2a314c0cc8dc48f2b3184772427f84fe3fca3c9ce9b036e3d9a185c30b17e51d1e098948309411cee18080348e3329f480546ff8c7a0a14310463f8dfe44ba185c30b1df60c2477645cb8fb24b0a279d6692c8d13c6079894e8857014c9a080930fa5103e31e8c1509f611ba1e8c19d033e387a1d0c63d04ae0a7218ec6052b1d0bd648a895485d7138439d42dda8160baca6842b991f20c74803420d8a0a0c6a0f6c4932c0d00ce21684dc804f00cc10640158f2623c42e591e4801300249bb802680131c44004842d0ac205f40b88709191e2ec43888009085a15840b880270916121c64440098e22315c16580270cba00540bb84ff0ac2214491c80092c160e8430b83d080131c4400a81770ac201c401384ff0596315c42882f50a0a2ec432e80090dbe1c24414946903da24a45bc8c5e83db0eec9fa831a802b009c00a937680c3187c24e401597621c44165870f004e002436f8709002a12640c7806103da0bec05242b3927e0e5c0d281b90376393a0f6d1e3031e0b2c62b8575015607b40be83c705da18fc3ca41ed98ae0b2c2b0885108560b1c1b792230e31029605284fd09e213ec493869e814b)) (q (ReplayFast.packedGroup 6 0x3f524c7c385131d2b56315935891a719ac94d4663a09a40bc1868f088bfb198c2fe451f9036147c5aa481b870e0df41c58ae68c57211442088d3108d108e315842307162b723d7d0ff0a291e6e0cb8e448db30304ad980c28d833fc47d481991c1919ee7fe95091e2119ce7888ffd03463852336c5711ffd19962ed8c468cc70e2c1c68ad48cb718d485f462b96fe0e1c58c45fd96ca0e1c57c45e38cb60b22260c7af098116fe8c190eb10350efe315824b030a322c21a80a90cc5094e21a83bf0702094a2b5c7ef108e583a292c5bf0a49094e33682528327400470c83970332064c7da4523a09e41ec83c90010cce1e6a28fc37d07022b6a25bcb35188912c635186bb05e217f494344818d6e0e3a129c6790ce619ec2b540cd87da193436085bf09c210dc64787ed0fd61f343ed848108f612dc28f85230cca12c42f192ff0f2e1b6439e8253019932963f7883924a1327e3e386308bfb20bc8c188350daa13842fe43178c8a0c5a64ec38b070a2d2a64cc385169d1e8e0c287230be215a238bc7170f451c8e373882f230606142b485670c0219f439145ff827204a22b5c5ff0ad51f3e07587cf2579325ea60834a86cf0bc41b346db85e21a9c2ffc6db0bfd323e0c294e0991b0e7c7ff4c8b89c252a2327c68d0c9d0876365821d16b9314e31386a3247d1ef63de8c5295a32b4480b4c8983ee13fc15c4c87a0363f340cc8e2c98fb4ebc1064c79a82e3412633c0270dee07da10ac215267531868608bb091eb45d45d548e591ea23946f581971b81314e76e8de7033a3e1a466c8cd099a37d40d28dca98a347b454782af0fb1218e7da8f13033a38623f9c7f310c530a67088f0b033a3eb25b8c0ab0dfe1a5428b4b6192864b9a5a9cc1d030a2eba451c3770745216e42d88a320212d46363930514392cf646b8242960f25144a48ee6924f000c1eb892689d313a48bc464f8d0a1a6c34c864e8877235c1a282430d3a10ea570c55316c12876041807b09b5239e4738c28943333640e08c7c941338e40e08ec68f6f463c3db45d38c7a4c3c2e9846e93fb000c1eb8a82937726ec0de81bf1cb1278612a93ac882b105480684151f26070473b49bb838206f24dcc1bb03823e524c0c2611301216e451885a837b3a9c7e281bd1ee125ee4dc95dc92ab1de401690b08bf725540da85fa92ab3f140dd8e6a9147228c4bd8f3c91cf239c0da81b11ed9239e7df81b91e71228e0da81b11ee1105620a8fc103663a8a20ac1b50376399a045c08b0e2a1604451936911ce255450e89fd1432278420a8a0891cf10a44dd9088885328542f38a1884e709cc473842894373a9c7b881b7202126ee8108b53034e0464a858e32934f0e9459e48e784e60e2c1c68ad68f131e24473838d070a2b82473cb0707022eb235ec6bd18a254e23b8c8e70ee2239c1c2838b16a125061d5875c83f70d4c0fd887c8f5b23f41e3478994361eb44d3442993760e244d34273960e286c1c38b70826f0a241e3408b8e2a160484488d10f12250415c8e3321564da47ff86af0852143c61885110d1e09cc137808b20ce04dc5ae4941928223423c4c5810e2a314c7198c61211240840d390ab11a24da47ff90b50a222434618860b0c1a0464137878920cd318621488d08f13134c98e878906de1094ae990ec885310a49b490b509a6137409894830c0a47f2629c58111a2250438a4461820a11849cb4c318aa6268a0ebc1d71d651186929846090b73e5c0df8f4c81ab03d406a4441a5d2432a0ebceaf0b1239e2045d0212156059c07688d108823adc0eb808b04de1e3c83382a50f11075e81090ab1d6e03b40b3808b10b6075a220c4d108812f7e0b381591efd2ec61d390d49387275c4e1837b135d2e4e26484c513211ee646787b896a740840d28f2e95b32b644ea4ae595b22b941c38b52937b179c4de4b478c4e18ac4d74b0d9462108c4d84b0586fa2e4a57ed277138228b41bf89d495c704149754ad38bc2274a22cc47308b12a9e35992f0937306e40dd8e548f131e2498e499186ae0d54043498f871a2b4a4b7c383071226e24acd08f21161624807475d8d461d724a8cb9d172e2e1420a8baa84e73ffc84488d1128238cc137827320ce44b48214941a16a4da4269860b0c0a17249d48938927b191426c404592a201147a54923a10e401c2c4908491a3408485485892155052e39c814a91770c544ea48a79cf6070c7a64817800626a43698d26900334540cc8c708fb32c3473c47b991a2279a3c5cbdf01522c22294c78b1dd637d40ce8f9688e714a41d48472855b0ab43dc82ab055e36a23dccbb11b590ab63dc819d055a0aac1578e5c855b398c1568f9e8f7324f477c82ad1c7d1e2e3c58ed70332372a3c5c1a3032e378a18ac3a90eb107ce421878b108a20040f990bd2b4e0c523acd35f218242e23a0c0ff09b51c1e7ca90171cf24054491901a8daf18d412587228bd717ac64c46bd8d7a06e40db8ea48d7b3dbc0dd8e568bd717ac0dc81b11f8517ae79d81b51edd17562ea8ff101de37ca2eac0f301da383226ac42d09a9164e20d80028a9f014c02c849e8a6b408475b81b31fa90da61b4869e8a5329dc1d38a508a4f1bac45386e88a4b1b5c35e8817234912368ae915f0dd111ce1d58b2488b32efc56383a5168d103e21c840e864b15742af8324889b189c8b34441a042) (ReplayFast.packedGroup 6 0x1160c7803b078e0e8c38a870b294a1b7c2ba804500aa4e5429f87bd065a18fc0598165046209e4151828904ae114463b83a109de195212bc0e50c7e1e5420e82568513015436f84e70a0e0f8c42642578c7a09a451d846f16ce0ccc14382ad244d01160c7803b078e0e8c38a870b294a1b1436f857509ce152c033804504ae09e631e8c35053a1884199843d2962038212bc7150d8a139c2a583a30546095c1e68b3c84af139c6758514808b019c02c863d0a16486c50e8c448077139c28d818f008a0f041db803b0a5a14ac297855d0e2a1b7c2be870b25b24c5c1088257122e14142818c5f23761c1a12bc18f0aea13fc27e846904ae147c63c93350d3e026492981ef00d60bfc32a425782fa02e43e185d7043622cc4c8403b808a0edc1e084e7031e1c5436f86c50afa1c2c96c803b122e193c9ca9225023a152c108802f005214349d380bf007a134c09a8169125220240cd908482d349dc4918ab4817f063c28f8461051100f605c930721f202fa01dd2d9014e139c28d818f0aea115c232845f05ea05a402a939502de14fc19c80b3190a4dfc14385d7266a1a841228cb3085e12dc10d927702be334437488370efe00ec9c192b72a5e00f413c8ca3170d00ee13480b9131e021c110803a843726dc4e2403ba4ee057c01d4169a5b2063c10884e70a961194234816904ae43cc28f807f00fa01ec19a937f09de1a24350834b04360ffc3c88ac114ee2ab495b8722866b142c88e82dd866a0d2a12bc0b904ad05a6014922502d1095e273854b00b211a405b82dd01664dfc99a868904ae04a401a83f713210b76912850b005e046c34f93a707a501160c7804506f21c54a5292d905ba14bc06e821114ee2a545628aad194a56a216ec7150e1601141d194a50d8a1b7c14b82dd0c9e338404c83cf0a2224349ca874a85bb0e8c14b8ce908ae02e405b86ff0b8630dc059939519d901160c780450a5a14bc2af855d0e2a1b7c2be870b262e0f1c16e8cfd122e1414281846b243501160c787150dbe1b142be870b078e01149ca80b1922e02cc0588574808b040c273854b21f233f40c780450513248c3d04045a5b2063c108851f0ee249dc5828269051212cc838904120363dec022891099fb15d49df80b085cf3c041738fec99df3c8c0d19010996b04c4348854a83ab07540e99534995f32d46574ced8d9a090a671c25924a5333e9ca86cd231132ee2e086c9194d0cb665d832c99933bfc824830d20512d7e36e877502062d7a65bc4e7196d08d611a81a103523b2a11acdbd033e375a117c235045e40c25afc0b129a5023e7a18b5f011d1da63b4844288ab467483e43cf88aa0f3a62fc52d18bd330e7eb89a91fd920168358fb103423852170d32508e220141bb41498d8208c42ea82e10f0a1d4c0a48f4b1ba2066479d413381e604ca65accc9034a538a656c1a51e0a16247814ca38556330a341c6cd00f105a605985150d0602620b0c16902c23c5a634cca31a01263ea078861195a0a0a01dc98f199e32c42c4803b0e9a32d486e403b9fd200ec76f4bfb8096338a4a4c6e12a7500ee01d90dc8da7000c5fd86d3034631a24a2c945129133ae344874a99c70abc90c4c9d89fe319c38a4b5f8842106c8094b05993a2c145af4ce1850a0a5c310495fa4ee24a40cf895f1e5132a670f8ca91f75337680781991c492fce7188199203d075e9b48fff0db1006e4b18bf303ae0abc00d85891e5a065c7e8401ba02e3ba480f801b00764f22666c41d0822427a3b4d0fb078d000602687650ed21d3c000872892733c9c0cb8fca911b3b147b44135a00e04d493b481188be24e4a0d93b5111a00a409e881099971bdc1e34b07a6d252b24a4c949160e057475c4cb3883e108420d909683eb07d47fc405180a2012c65986d11d5508fe1db823f2716080a3d4c4e70f52462265dccbb1b8e06647694cbb8346065c6ef4cb5807600fc771474d8e9a3e12642ccbb1909328e670819719452426677819719690a567d782951ff107d6368901882cb07d44848164931f3334802403d807600f4778451f8a3e206c4c74c7fa00a332c7dc49c594be27140cf8c7e82cb05947fd4cdb8cce39ba0b2c16102ca3b9a66bc04d0096393a668d0011f6a065c789419d9f7238740ce8f1682bf057c76f81632009333e20e84172105013e027804b1d05057e0b3815f1e2d32166429002999b55147dc4cbda80234120a4c15b0291052e0a58233128a32f421091970eaa052475e81a31b9d332e0cc8e1c99933b2c0cd8edc998b3e242c48fb899870abc7414cbf9f6e3c540ce8e1a8e9b067c76d414b84663b7c7388de9200a2524157874d0842052a033c067124d32f678b81a31c3932ee65d819b034a3b4265dcf91033e3b9265cc4e72af654aa65bd39509fe1522659c05100963a4a658c41d0e5532be7d68f0b032e3fd25afcc9d16bd32ae7de8f1b033a3882622d3950a1614241a2805d055102c608180b12669119e622846908ce1442654c19d1e3131169bf8099188a52d2653c1732435323e77e8e05033a3e8a00ec63d003931163ef82570c4202cc22b8b7fa9ba14425a0cb410b1d1cde92287368caf195c36180728d5b426c28e8f7a83e71ab40f94b659e5a407c0d18e308adb12cc2b64b5587d248dc4e94b358d4656c257cc43712312b9e259847e95bb0b4c1ea4adb8dee))) (q (q (ReplayFast.packedGroup 6 0x143a09ac57f091625742498497074609a42c0870b0e1224b40c782b505ee013c0aa85d319d21b045b985eb190e1e4466688ad03d24372090c01b008a0edc0c78121272a03a2090c03b0b021c3c384870b008a0edc00d83a30bb20484b06818f0afe085c2e883fd048504860c78581009e03a63de80998da20cb2027c04f1239006e01d8581008a0edc384892d0036014c04993410b8602cc9ca8242803700ec2c0870f008a0e8c1db870b0e1224b42bf85d90132006c0598ce1017a01f403d802f091e48da017c153005e04849b6401b808a0edc01d85810e1e1c2438583a30bb202640b2829705220a14134857f08ee24b40c78211026a17048828ce119d2123c24194c311e608ac074801b11c639a209ac5810e1e0e8c2ec83b70e161c2403c807d017a04a634d874a817b0a5c496810b19c102661d18297125a15fc2c09395017a1704b068ce1013210fc121410ba4ea534a05ed39500f2013e04082f6808b00ec2c08709125a063c1e38045057207dc285850902ea486c9f5940118822ada022c03b0b021c2c0229469012603e4a0489e104aa2052022c03b0b020f1c385870f125a15fc0c78045272a05bc19c891702a60b0c1aa857508d2117c22b802f005202cc31082f509424e9c133886104d202e4a44840d07f2086c93b815f000a013c11990dc808b00ec2c083c70e161c24387892d0afe063c10880450b82583405e89170aea11a422f88d901320fe41fe81eb0fbe00d49bf8689025102f62e0892d0afe05d490d850b031e54842438169125204d4471819b124501160c78211008a245c2ba845f031e086c25b8aa1012f298c53b84b1155901161e38355078e489408d84eb005e05d419a834b0c9e53042ec80be807700ec1de9273078a0f0c022852d0a5614bc492817b020203ec04b870f0e1648dc0c782f7123a13bc2ec825d0a3e13ec65440978076011449280fb02120404295852d078a0ef40c7858316ea240c0eb89050e2a1abc9b48ca7021625f40f6404580760f0c1e283bd008a1b14387857d0e16025c05e87870a7e03ec0c7939502924604596927302c20ccc14c819c82c3063c0a48343050e0bf48c38575003a080c28f8ae9191e32fc0b082ad01ed08d64f09392817b025c2be86c50dbe49cc05e83450d1232ec11a425792be32a211ac18f0292461c2ba801d033b147c368819c817b1b1436f83450d121a742a591290d36329c8f740978bbe04043c380970aea02f4016914a812f15f408089f500da1e1c2ef86c50dbe025c2e0822f868a1a242334097a5b2025c939891c812f176416482612969011601d83c3078a460493983bd0b061c5404b80450f0e14fc41d80fb16ea4da40eb897d031e4e5408581ed96c21e445f08b1d097202a44b941d798aa31ec2504149846a30a2085c4590215011601d8715078621ac02284e710d21b34098854a82172b9443140978dba160c93982b702021e1c0f0806d10d639cc05e863b2afa00ac014809710261a0a071c401123501160b981e1027a01ac022403b831e00ec071810b18ce1c3c1db82b9193a489408d85090d5e0f0436e81ed0a6e4fac3ba81488217063c01d80e318ce1c3c36e810b0dee1bd437881d70a5a31f20ebd39509ce160c28781d70b0653dc09881ed89ce4e545bb410b80761c3c071818f057232743798c6709ce4e542c186dd078e042c07e8497093607b4346854a82170f1c0c7803b01c6319c9ca870f0b060ae4284810b193a139c1178b7700b214f412b804319d9095e47e82f6845f160c0c782b90a12042c2739395042e3a2c174822f00b233b2117c91b0d05075e2438b768293500455b40e380761c3c2c1818f029208bc0eb83b701c508be64686af09ce0adc38789172c3a145c1dd852b0a5e03749da8211147e298c5638a7716ea11cc3ac40e3991a1abc38786dd272a075c36c80e30dea08bc296855f05ed08be3b184e70a1e193c22d82cf12fa1a0c330809919d9052601d86af09ce0adc38785830dba063c37b86f30ae62044a05822f04f20f040a480c3018201fc016802b0052025c40983e7043621a49a3852b0a5e1ae45ba821104ad05262b9940b0d5e204415b85830dba1dd40a484fb2232042c12d8099107d096ea39926c82930ac427385830a2a096c0a4858284f3063c01d870f0b0608bc2b986f30dee0adc65782790206534405e8b5f05c60ba432c832505121b4420a42898f221b3c12b4279999600ea12dd4d300fe1d1a117c5730db21dd4284810b09fe1bcc35784e70dba08ba12bcac714a2298c1c78a76845f4e54a058149013221320a4c49516ed0116018802919d900ee0c784e7007601141db82b903ee15d49ca922509fe142c08d87150d8a15f43dd80670a95011601d84e7031e01141dd82b903ee15d49ca84ff0a12142c38a86fb0dbe1b142be870b0a960164033921b0f76020403d8155143a052428f82ed114a230c6598c65054a063c0fb939512d208444c08cd703260ec43d2822f0e51052631e8c44808b00ec273851b031e0114a6c82b9004e0e8c9ca82690e2a1b7c36294a50e1605244fe820d04ae152a0a4c4d30bd605244048c8684af193c12b930d143a04f490d802f0a1a080c1ee4257982a11b45b3938d2251011601d84e7031e15d41e383a30c7a1c5436f86c50e160114295852f09fe13ec27e8ba90f76235c21d825b0551) (ReplayFast.packedGroup 6 0x740a583b7095d052e00e83950e290176033801d00ba42ea0a4c38b162101761de8067003a07dc1ca87150e120eec1db870b0c7e1ef447281f7072a0e4c01386e12342454425787330c1a09949c981490d620384412857d00f615d402e9498829305240dd81b51b4a068c71b41499412479c0e082af1ba63e0c136830d159503965858af11e7d029617d86cd0e950286a068c591a0a06a464d408b992e0d12033c01d01161a6c30c836f077a022c34d8619003a0dbc1ca86e1014215d449392f50c1e1a34222800307ae1c541dd82c90d0a1a640e28a71076e07a48f18ab701ca02940338a1d21fe02cc369947702ad029697a844500060f5c34c86850afa121c26484c5014a020462b87ae814b021c8b48155280a205a050c0a12b6e02aa050d3af0c9d022e00e80a5011649cc050870f0b0616044be87ff21961b3441192e881430074052808b02920f0c050414982924e12050c08b24e6524c00e87151a9207ba045c08b23c600740a580a08293251c18192228143007405280a121964ba408f83c10291028600e808b23c602840a5c70f0dde20f42c040a1814a007404586e10e2a15d438480a125ea251c18181db06de0176283805c8143029400e808b0e2a1c2c89e80e50aea0f1c11f870921f6273c574829923c61b8486580a125d2207c1f8810f023e13f4283805d172615fc28d814b24e22c441c585e7167d052e1198945072e335c04782b30295022e052808b003a1ffc00e8217078656dc8c0817d26d213a210bc01d0e2a0f0c8659557095d07be39984af043e34dc29f923683db0714977829883af0e2c1c68a3282fb4e2c939947702d30d049c7821e8117029400e8443272a43fc9c3876902d21c3c1cc93690d5e022c47e923509ce32d49114169803a029422190fb0e2a05869ca84ae814b0ef405290fb272a00741ca8149895e1c52052c01d06d60e541c986e1029215d41dd83b70e2a1c243858169014a07b42bf84e70f7605842bf801d02fa075c29f84ae83af48dc3c8819daa622ae20c9ca950bce2a420bec5070afe2574a498575040a111400e812d032614fc91b81e902fa075c2598942832706740c941ed803a15d40b48379087225240b0857508c615f423b816512ba1beca498205088a00741ad83df07d205bc0f48cb302fa075c0d8866705ce4b6c0f5c7a5075d075e0b281f511e2068c6d78dfd13e238a20beccb303d205944ae817d0cce0b9c96d87d1097a073c737804b198506c63338306833b199c2c8417d82ca1c640fa88f1037605f20c9c71912b60d644b3817d834636ba0b7c12d155a2b149288ab50b962a820b4c45d08a225220afd2750941052600e839507261c541dd83b70e16057c0a48161863a251a0a4ca8f003a47b438a949306da1f6416482af029205948f687d9055e012c641820515d203da0afc673151e00748f6836d25ea1f6416482af0e2a4bd40a486d116c905262a88149016229420a4d1ed0fb21af40dd9477203d05160a2814915de3d0a085c3d70006042c1654149837206d479a4145a0023d940d88fb4826b05b4017412181c256cc06f411d87160e1452b410b8a5a4bf2081ca6b074e2922074c0e90e9a066c0d28ec881d33fa477e81971f45034e2c48fa71e0902fe03e808127a902f65f084b916c102c606e8008808b31fc49081a70336377a021cd1119e20664636403d8c7a1324a7b803b8a1254da00ec18f0037006c1de83c3007a00ec2c0870f0e120f140218149028a06749398045230249cc0c7801d239a095a022c01d0ae9010e0b9939505ed00f600d803b028a1604385892d0bbe00f4059810124a639cc2ef933516fd00f600d85df00760514059801b0bbe00ec08083c3078a05148c083bd0b021c2c384857f008600f48e680e90262144201ec5df031e24b40808787085615fc93a80b705060114b02803d0875011605b810103c201b41214043803600ec2c0870b0bbe24b4080878703c201b41e181450e121c3c1178574803700ec2c0870b0e1e15fc0c7801b0776010c16580092c26315c04b8c89017e08440b8878d0f3e0112021c01b07820eec01d85810e161c2438786fb125a15fc0c780b1057207dc2ba8509272a49d4021848b2a6e18f46324043888a063c0fb9395057213e4284850b042202f428f8c7f197a486c08e869f010601b447e82a50086064c21080d3090e1174454865481a711dc2508969104e101c1e483b10f4a1e9c3d8873f07b6034c74c40bda86e18f4151921b023a1a7c13e82a12a6e01b40f784870fe502c600d83bb00761604385870f125a063c05e80b0817f51a41719408817b006c1e083bb00761604385870f125a4e5405e8cfd277e02fa05ed3bf051e040c49694d324ea09d200dc03b0b021c2c384870f125a15fc0c7801b0012315c08583b70746025c05e880f041a009c2ba84fd081e521418d8210817b09a41658291052e02f434286990c2e000c42f81e907ae164c0908045291a5024222846b054a13fc09a82db0f0a1ec41ed83e1079658a209acca119fe065c66f40979542025c5624121859601943d5893516e1042e62b82cb078e05f42b08851085a3224074c04528d25234a04863d235e08d4abf4045925a128448183df0215006e01d85810e1e063c02283b70036048407493950afe125c245815f2a4204d20afc6850d32000c49383d719d2)) (q (ReplayFast.packedGroup 6 0x170415e85db0bce2c4a031c0b309fe034c1e380d30166005c30c86070b820c8c14d815702d6018c3b98151130e08cc0b781a3057a042c2ed89aa8217055c005810b0aea059c222881682d702cc00b816b028e4f3a0b5c0172746045a0abc6190c0e0a6c00183d702f9051ea1f83b2825b0d4c0024117924e15d2059c147016604b40bd8017022e024c620810128b5051e1de812c81271a6c2e28093040904b606983c7002e034c094d407022f1a6c198810d800a4f3a069c017003a4f3a00bc5ad0b52005a049c16b2221005e2b885b101a6005c04980b303ea4e5408b80508127005c069868d0d3217042e185970a92074c0fa81470946102c9d2809302ae27b2049c59703a6034c00b81ef03ea161c19e85c30b821a643468549028e128c205800307ae10bc9d28129021a4b5c34d8093065617f2086c147021a596c00183d7064605d488a8ab70f86088409641f581324f3a0f7c2171105074e00b80d301424f3a049c92700060f5c2e0964d03a62f845f1401781a602cc9d1859703ea005c9ca856f012607bc1e08b5a83df005c04984a3078e1a3434c86190c0e17042e18323053607ba0fac33d01a602cc9d1859703ea1864303829b042f0c8c9df41f58d321a342a4869b0c320dd42e085c328d213cc251840b274a28dc4c58a9b14da012c0c28ce482931a3430786990c321a6c34986070d0a4fac14d881528d201f416e40d38b2e07d405980d3272a57540a493ce83eb02cc2cb868d0d3217042e180d3002e4e542b7809309460e6c0f7c0c309a201fc202854483d735d40f4c00318e6232c69941d58c32181c14e96430579074e00185c71a41068e135826f18b5052e195814a82fb33ec9ee964f057905be0018c63119234820b5c5c5259504a66c3812882cb06dc0ee416180060f5c08c84ff08d64e820abcbf51929042e0858d1082974e549df41499a2e33dc0cc8c72825b5014001803f00161cac6cf41299a220574660410b98da069c6b740b598f2505c66c819f19350266a008cbd18b2068466c408b80e201ac26e4069927e345202fd11f10fa0d04365953e80a3063c974912280970e041c68a7880870d4c43e401d877a0eec002839d0e2a1bec1db804b003a0e441cd800307ae1a34349808b0afa14bc29f818f0b2602cc193801702d62d743278575088a042c0219441085e249ca3480b52ca6014402f822100d250d450c93dd157101a60e988168087000c1eb930d0ee645a455b8043054a002c0b38099039e0ec43d2806925b5042e0c788e32549034e346812881331b446ae408b89a20e6c346869b18d5012e00e868d009501762a085390e89012e3978004803b00141ce801d0dbe1c5200ec005003a0174045401d800a00741ce8715076e012a045c005073a1c5202ec7b50ed5012e179889d0f6500761cd8005803a001434d861906de0014025805d0c321a6c00e837728d21a34307869b0b82171468395bd227a022a025c3930039001600e80052176012c1ca801c8097012c04c408f870e2992025c715011e017400e86e10726012c36c84f90a161c2c38483692669012e1dd801d00ba1b849a087150e1644f438483b7000a57ac8a884af0e66338c03e821f0292042c1db801d0e2a0174002915119c601ec39983bb0dc24d04385808f07261834a918465088a01fc9c9861f077a1dcc17a83790afa12842b083e902ca05bc0f48143025a199c0698cc30096336a096c16503ea23c40cb8fc71cca27c47cc410b8e2a00741db84af00ba00148a88ce32bd61ccc1dd86e126821c2c89e807d043e023c1c9860d2a461c241de812d0162042c0a4c5d10a7e15fa085c05d003a1b849a08005082a0594047812d08ca11149c988610ee60bd423b857d03d232cc08581cf14be07d40c18cdb15c2070445f410b8da2179c14a8957298d023e0478099800a42ec00e408f800a017400e86e126820e4c38a95eb077a0edc38583bb08c2023c2579395013201f40ff867b0dc2454417d8af502160594a61823112c60bd4479886113b6107c5fd86d11d65026600e805d000a0e4c9299150811f007402e8393000a550c06040678d221a5a002c01d00ba00149b785a2800b001400e839500ba2c1c9b7801c800b017404a801d0dc24d041ad936f05f652b49688499297e111403d90ff0e2a1bec384870b227a45ec3a583450696432c9c593932982019c4a5846510c2076c27e9237128a0fa404c81430296146ca528193000a49c43128647096605246568b40800b32cc08782f519ae0014119808f03aa1ca40f58f648297007404c81431966251417a835b0afe11dc0a58157029232b47eb8fed12ee440c4d441498292294a0abc2f519ae001429183af0f4a08cc394414b803a49c40b7414395662ad204cc12d0b2202640e782730cce1e4a04cc66712cd019e00e805d012a126403d917b0df643fca5f94ad05f61b841ad8af502162514974810f08aa1af41d787a50ea6050c4468f4a80bb017434d8067003a18641bb405d80ce007485d83bd00ce007487086e100ba463c0fb83710d121a44181921b244a1eb202ec01d072a1c541db8161076e019c3de83bb0c7e239400e83950e2a1bec02e90e106b646842578733075e4e4c3d28ae9029602c404c414b8462017403388b1156a28fc5318a5105a20d3c394840d0aaa1774196405d80ce007485d805d272a) (q (ReplayFast.packedGroup 6 0x40e38880ab02062a1c563961b22c62a8454a84e70aee4dd40ce410381561a8c2cb810317de528c35b90c28207060c351921110ea20bc26f84e12306528c9cf8c19180a4dd405ac665189902ae05580b50e222844518899726b2211432287d313d210d4420915b0aca19e443282450ad2061c8b289d6816b02d41ec8711142502d638886a3269a20bc85b80b526b227aa05ac0632b2d02ae2cb8711015602d42f38c22816b04e4273810315922b0454484350c8a1b249ba8545152e02d41f493672c1d040e2738183020605469ac884122b64e7c2b48435178a4dd42f08be88273041c0c18103021324f49ac8bcf108210d4ac041038bce3122055c0ab0e221a8c9a6882f216e4d64080c5e7184902ae3888597021205440ab86b70d464d3441790b72286460c86c84e70b2e02ac08085e102724dd40814139949e0e9c4e94101a6121e42055c597027205840e2810104be488c1bb83bb015605940c641018d464d3441b84e703264dd40804165813623fc2f186610bc22a4a055c119023e02aa0b0c6890d2232dc8f741578bce2af20a8c7110212139c0c1844d0d464d344179183273e43bc094cbc726ea17845f5410b8d464d34417918321dd042609486a3269a20dc417877f230642dc08586b72c36450c53f815110ea04240bf813921c2296c51b95772342292a0a8d61b0d464d3432288370efe189c33c84e509c621940a88a6d070a129452593090bc22a7a0a8c899112a0d6c09c8a5b26de28dcabb824d04921c5c1d6410ba3061a8c5528a8b09c2322c43a8a7b02fe04e48708a67148655dc085412983061a8c9a6882f2306528c9e2812917a1041e5648645020d052e32f82e3018a1d7a0a4ca8b178e1a8c0c19379273d051e08c894682734b041c88051224104b60c188ec825310d4904856903062a9208bc601240d044650889e907ea2812086c98d1312265c03189988217468452a410994fe29b4a548a9a820f2abc55183f5151104161cd827082031dfc2f08a61147a2a14abb8a4e819f07dc3ca83bb019d034e1cb8719077606c2067c6670c7d02fe05f85fb1f2e070473d40bf8bf6404205cccef1c4d02d654b84ad151102ce322865113ed02b60ac81648157156c3d440a187020efa04cc71116a1024e0bf89ba807f056401f403d817200f2042c68f07d501de1cd81fa80cb166c26a4063a28a2ee48c940498c52201a00bc017255100fe0dc876e8067039c3c740178bee17d2009c15d10fd004620987be8017245448b40078c6a111a001c01700c6002c1e28007002635540558003279d001e00580130021000e001841b0016004c01f868d0c1e170438a84b707860ef46b3870d1ae2217c248838b000e334c9eb8c3e8017004c689800b00c61a4c009864f2c26146c02c859300aa001c02b80490026000c01f8cd31a7e364c0ac82290796173411d871c8017005c0318013000600fc1eb8d13001602ac0bb841b006611ac541842d00ca04149d1851b010e33cc110807719a601340ac9213019d01de009852f1b4100ce0098017015605dc6898063010a10b403b8099010a005c0318093014201f401940a1802602ac30385c50b86080c1008139064e208204cc00b0026000c1eb810515c64eaca469397010e33cc23b8c9104d2088405f81fd03664af4182963103f234c2049c01300060f5cb1881d4810b004c00b80ab002636646898063000617041d98da110be0214255844918de0584a468093120623da049c013003a46ea042c5c117c22f8c2ed8be680c7005c009859d1b41005e0888013802e004c1e191c0802f004c042801700b2015434686990b825824b098062802f024c0098021002e506c04c40938126004a04cc085002601b4035806f00e2186434d801d01320dbc45e4017810a004c34d801709fe024c002801d02524442049c5c110e6176c43b401780260214036806b00b2015c029805500de01c430c85c1002e024c002801d249622f40a384f32cae22aa049c0130b82178443b4085802601642cb86990d1a582402a85c10b52018e9d289370bb624ea00bc5c112da176c4ba40138026034c3ba9635020e018c34d814b0782004e0698775002e1a3434d83c32c4a041c00b80d300261dd408081ea802f034c37b877501261dcc00980170b8a02b4100808500fa15cc26e40938126004c00b93ff0765024e27f806380c6024c05080d2815b261c0f4816e81431dd434d85c5078644441028d0281270ef4031c063015a0284049869b0b8202d4b399111016502d61e0809280c7024c2e2929d015a1a6c19885c100c64b4405a810a80c7005c009877500c502b61dd80938c32181c08380ad053e024c08440ad820e0f1c0838013002e1a34307810d01261dd4056410d820e1a6c198810d016a4f3a086cd07012a0522083c6f701a7005c00980638d1a183c056401380c6034c08387830025034e9e78063002e034c30c869b0b8a0014086832b253a02641b7818e821b0f04031410b878202cea1093b680c7005c08680630eea1bdc05983c32c8104069b48e728167018c05981010eea1dcc37b83c7064604264c3816f0346042a080c0170166018c37b84ff00060f5c2e08101284a4f3c0a38cc7274650bc493964d283a2f845ee4101825a4f3a031c0b30d1a018c0b9810102121e0c1e182f68203005c08b8063078604043c193be8217) (ReplayFast.packedGroup 6 0xa242b481172a81082695985e112fa28320b5ca0f13aa28bc2cf89e6826322d45d240bd8dba0972032c6dd04ba0a6a012c6af00ca49ac012870f0b06139c1de86dd003a0edc0fe80e30bd626644c986cd068208242e74065804a1c3c0f780dd003a323443c8a2f132a22ec4d640258e1e160c9b481310a56157405e80650fd2009205ec6af0df2183430286dd0b9205aa032c1310e1e160c297936903de0ae405e806504220a6a05ec97d05721abcb0093690dba07ec14d88e7028a02f456c429b88a62652012c6af0df2181430584a10abe009214cc3a9074a2c9a098c6af26d2139c36e923524d604c40fe8b76852f03ec05d416b82d60f7a11dc7ed108a43620d3c11303fa08ea0d2cf971f7a06940d38ed71bc607f40b78112852b139c0a84291aab60012147c41d26510a264ef89c7030e2622142c29918aa2782141c11f128d09f63f0855884f30d3472c42759faa16847e64273830a1c0c43d86750cfa1fbca3886010bf25392137c553187505ee28f817a801b10442249247001909ae36a865a80c316642ca806084cf01548fa42618cae20da12ec1fb0009096e11085ba84af0e6c12ac27103fa1daa129cbcd0bce2f2a070c3a906fe06bc1af882f1082432204fd259013e038206ac7ef0e421f749e2858d0b1603548ca424d8dba07ea124c69d09f24442122c35300bd079643e81e500bd090e31a86e6847f283c517899506c6275200ccc81003105ee0bd89c284773bac72381b31dad003e0758479001d04b6a8389d9025a2e92117c595044108ae3248adc813f027c0854229a3422942110c57100c1087e0c188ee8437139ca95405d8306061453c40038006017210bc0032a51083e00183ee841b000c553420580060832101c0032a450806001831883fb000c3da41fb8006083a0fcc003066d07d600187ba8193000c06441ef80064e020f5c003220d028e00180a283d3000c8c641db80064cfa0ebc0030e890756001848483a7000c0ed41b18006434a0b7c003268105ae001931482cb000c998416180064c3a0a8c003094d052600192828223000c412410d800614da085c0030c410426001869e820f060c9cf40618b5a15bc0304105859a26d2081c3cb07e5030e1c28722815719ac94840978c8a192c62540618e22025c05583d709ee018406185970206041c4eb8a2d021a53ec0824107820a05840848151030e271a081ca3113d6052451740c3812e030c08381030215018600180ab0a0e13dc04b8061250604420b0c10d13290546031816082931a8c90888370f8e17843188a2b26ea27ea088c0c30292044432981388293040c0614139a34226d2081c6b7020e040c4209192821719140884107941e28b4b0d8a0280c3165c055850709ee025c03041038e3e49fc081406182fe01840828a2f146227ac0858a12820b04141ec8a0f02c2279a082ca2d02a22842030c00302fe0f5c061810521a62204365806106f2041c32288d480c30bec1b7913500c104261ec8a0e820f05ac0884105818602cc35b81110dfa1fec42289df141e327c4f740c3940e28c44f5920d1425025e3888597018602ac28484f70292025a074c18504a5025e04b8105020d025e04b8379070a0e2c1388a56812f03a404b81058d9a04060988544812f05bc35b810518a6025a074c3d701d22abc5448a4114f202a431b804b0496113c2df87c481d305d492888370f8e0f5c0c79297027204041d181f7190a534433380e88203000c1eb817524a220dc3e39297027220bc85b8101031e04241078271077631a441486671211042694b81392ade04220a4d36f0156141c27b80c307ae57f40a4808f83ae023c52041498006040494186b7020e4a5c9288837105e1f1c85b919302732a1c51f88591559042654d8a7f10b228da080ca8b15922ac49288a430c660402083c10715890406054914d089d030e05581010a12030c0c785970271030e2cb81090006141c27b8509250614a49b780c28213165c0848c2b17da313c21a81648213000c28384f72506000c0bf850709ee14241eb95fd26de434c0618aed0d6a23341bc83b70292191408486fd17b22db458088450152219c0f888dc82932fc46178b19086a15a405495b4820302ac08085970a12063c09cc0bf291a14a2080c101015504a61c887488203000c28484f70a0e165c094810117ae2f6c351934d105e42dc941956f1791040628384f7020204e46164101800649fc41790b7020255bc94190d30d9617846044129836204a40a98bee8253060c22681490d4611dc9a68129105e2f448c193c48363060c1eb84350c6615a43f687ef0f8e20e422784cd215d068e0c194fb174505d61c68174818752b4061417daa2226d2081c10313bd05ee4b7899d06fe266a0a9c6b70d46430ca5140c3a91a03040618113005201ec0a94175870a28d20b7caa515922ac454584e10d4604b443a416ba4a220bc85b9356820727acb0d89dc815702ac0818c2b145a2fb421a81650e22313a0b2cac503061adc2b487f10fde46c4423871b168a05945de9561234a300c28c8c4a82cb2b1435b871b168a0ea486b916d162a52e462541038156040c50789e70e220586517961b22c649748a28a0313ee137c8d2857726ea289a081c0ab02062f5c09c8711185904e631986a3242220bc85b8aad0d6e1c6c59b875d234a0ea461382cd1741))))) (q (q (q (ReplayFast.packedGroup 6 0x4d644228841108e1f1c8ad87211286179c15a41b180de179c0d842b5a6d22f842f08799143d06c62f08c1e80df0e54357806e8047008c420406fa1961b2c03781b08047456c01142b1830643ba0e8c71103a21c3c5d641d18e220ad40e88b970d8a197c9698b8d17561a8c15895ae83a30ad416781d109720b5493f88390e4246e44e542d58d8a4b4c0e884b9059e197c93f883710720ac439091b91391074616782b50e2211141528b9b1216241c969804109a62e445d0927f2c2e585441785550aae1f2c3fb91830b1e4e7c0e681d102fe0d440da81b3170e239c8f8905d0c9a0aec9ec89d2859f29dc15a8a6d14de4b4c14c8a6a856b48345378711241a2734351921110721c849248b9c856301cc56942ad83064f12154cb250bce2c8a14cc6a30f9217845aa40b786fa487a038c0b700e107e663081ea834f254c4a7812b034d017e437801f80be18ec1cf82b307824dbc1aa8353073e063c14c81f9291a007a0fcc3c306ae1b7435781f8853326241588a8a83f3084405f944d03f1017e154863b073e4dbc159805f1366271c1d3939d1082456c85989df105a262202fc63b073e0acc9b782a9055a1b7414c807703f6094cab788430fb61afc02f813f0aa6179c8ca8bd48567198417195848533063c2c3800505620acc14c80bd04e62d5a159c18f17062c840c183ab1f890ac652c8a690902291a156c2a9073e19b49b786450dba10a45c28bd31182094c0fd8b5906fa0d8c0a142a98bce2f92150c18f0179012632484b90092162c2c782d705aa155c2aa9198841b1b34106427986a62d741a086cd09a1099eaa0867d07524a2a12bd4db106d08ae30a860d01fe04420f5c6532465057e2cb85ad0b6216a412d41418dbe095a010c021055104ee01082e0822700844c840dd8042132a066c0212991022e01084ce810f0084a32407180422082037c021103d01b601082e4806b008401a406b8042021a02cc1d300a1015684885892119014e2a980258d760352011d3c50ad210d4129402180461c3c089802111360334011871300a600944c24053a41621048ad80532b5a2532029c0230e260096010811300da01c40a1856100a9008e0298059004a008c24f811300da01ac03780710276022c44988b71172200c44f408b8042044c066808b11350336089805300b20094011849f1125022e09d960d0226022c0a18023004a016402988ab07da428c84e84ad0ade224202ac023004a016402980550966050413c408b82760084498960d00a601640128023093e044c16d88b680cb12cc418402380ca1c3c011406580ca008e01080230b010196385806500460084012815f0ae9019601081130046050c459889b004a0b3c00482f70e1612e40af8890804700840128113056a01b4035806f00e2008c459884b113622e4b0682e70199008e01080250226016402988b3113619140118893113e0fd444888d901b9008e01086fb109d008608980590046008402a808b116607ac2a3822b031a01920f5c55b0117044c045960d03d503762f088aa8117044c036806b00de01c438a86dd1172022c16e888e81171adc08982b505de22241c781fb1115015e37081fa804b015c15682a100460084045818d0049022e02b82ad011618e415086af0226099c45980dd26e50a8615082ad8e26015a150c057011615cc04580570c72180c089889b116601b4037806b00e20a8445c82b52ade21048ad888f278e227a150d60d022607ae45585e1116503364558893113e0334156888e80af015c2d081ea8457044c45b862700da01ac03780710af215dc45c889f22c2224a0f5c113116e04ec036806f00d601c40f588b90c8a015c44f88031126131c44883f50562226a0f5c71100ad04ee08988b280af044c459806b00e2136c09d81eb0952044c15a806d00ae014c03788b71172223c3138645070a12941ea95f1111107ae08982b5054215f445988b7111e227c44d8627278e44c49a7413b811601ac03884db0952044c15a87150276197445988b7111207ac1158886822701b4035811303c20aca165c0250b01044e165811300a601548f182f485ef016402a86ad21490b2e2d28113822601b4035805300aa0784165411380aa014c0108023031a044c17b81bd9e7a39ac0e181bc85ef0ad40c1818111f5044e0108023031a01ac15a806d00aa014c08980230042448487085b1027a43cc46d42dd8d9a0b7217ac59700290bb6322866885d31becab785e483d343a437e413b827623140f442e78af6153a16ec2fb2391057e02c805302be15fa16dc6a3269a20e439082db0bc224ea16dc56d0bc224aa0a0c14121390b4621a864512310b0e3288af8856b214c0298055056a0b0c165ca1b065e229a161c3c311ad0ad6036806b1abe214c159c05300aa478c10842b18ab6099a156c2fb0d8e4722080d31302021442154c1250e76062a151caad0bce2aa214fc439053d0a8602980590a9e5864045429f8c7a042a115c38d04550a263238433095a11fa117c599045d08261279362822f259c5878acc81c7198489e40bd839e06041be8f97077a3ef2032c713004b07bc012857300ca02f438784290b0605ac27386af0dba045c4f589d9142618a425c843525661fb48c187c70fea112c2c583d70aa247bc0fe80e32c41045e08b85e713a1045e9ac88412166456c1d4820913be) (ReplayFast.packedGroup 6 0xc9c7cd83051bc23e5467a81fd1e7605640268fa100fe3f44102806f015e023420b85031f91023611680ed00725152037c1e31e7608b47ca80ed02b201340468fcd00de104420b8fcb1f9214c491d408d885a16cc3a0407f9e763e841168de11f2a03b40ac804d0072004403f8fcd01fe481415282230e5a1c7420680db240a00b4087407f83c608b420e806f80de1c9c15290c51f5100466f08f9501da3cec23b86e300fd00360098de11f2a03b415c81eb19ea07f479d8039001a00b40149225027a3ec404181771fa20324080808d19ea07f479d8159009a04840878fcd0b1232c4008851b08063f2a087c7410b0e00447e590b105161012080c1eb00260ae40068029244a3ec4064813d02ee3f4403d80831bc23e540768cf503fa3cec0ac803902021b040878121054a0b042f582351f3609b409985870b121d047e6410f9bc203b401c808c821b1b8c7e541018576023406f40c9844e08b41188fa11f3611f47d4400d802637847ca80ed03d633d40fe8f3b00720034912813d1f6201ec0bb80db01b23f44046822704623e8415d8fa8811b0234057cfcd09163f52046c589002201fe7e584971fa9003600980af298a3f347ca80c91fa2162420e81eb021e33d40fe8f3b001a125c7e5851d0bd6473a006c013001a3f2405794c51f9a3e540648fd10b1207ac08d80311bc203b467a81fd1e7600e406d810d00fe1434008808d1f95003600980af298a3f347ca80c91fa2162420e81eb1bc203b467a81fd1e7600e4224800d0202043497f87d0801b11dc24b8fcb0a3a0032086c2b90026468c36083b7021708c47d841019f9a3f4420e84c3097a11dc8d18928819302bc15c859d003902be0098fd4811b0434a244067843e562c5d0401382020ef40f58013100207f2009c101077a17ac107811500ce2fcc0ae83b729b2004c3ce8df30e9e1d9404681dd07761752046c587003a38ca033c20b02020ef40f583b729b207941058101077a07ac400820f19ba0eec2ea86c100ce032434084f502ee04542f594d90f3a21543ab8755060a1dec09e808d054a0b0415f82df05b209a445193930dea1c4c10d810b028600741a4826d23f212ec717408d805257649ae401382020eec1058101077a07ac400820f009a53640ad81150bd61e743aa87512386079404681990e9e0a3c64380af043600e436085d528ba004c222812f202d02be07f832708fa4e4c2ea826905020a4ca2180af03aa405422284d683cb08b4118821b08fa1b02080c1eb057203ec0b9825d04c207f40f2813d03ea02ec38980290b4a0f1406c8101050a206c844426198e206846b941e5860a097410581010576079212ec3c30571082e0f5827904b90406402820b020206844b8907c84bb07ac12e82b9272a584212ec1eb01f605cc0fa80bb027a16941de8713078a00a406c8a7d15e6147c844421b9fbe06646ff420f9ba206647a5420b9ba206847b4405d80ba2aba0fac0fb02e6448409e80290606437c06c41eb804e07ac1de8ca907a206846e441eb9daa37840d48ca9077a009a080cdd11c1a378471288551c29003e208800e819f139c08040cd88521b7c12e84e70d8a1b7c06681fd041e1522066c4290e1e050c0f582a503ea52940669409240a071c47280cf074a23d2066c6c50e1a1854214870f028607ac0fa84e7017e0ef41e2927323020dcc470820b010e0334ae3420b8c2a0dcc2148c550f12218c73082af1f4507d6a5284e70d8a1b7c0c7915703ae0014990820b03fa07d2105c4e7084e15220fac18f023e063404a82fb0d8a139c0c781d7000a1c3430986150c0a4c848ab94a506de07d41de88190aea13f4283821b208a11ba0f5c20b29fa2cec0f5820b885207be36f801d04aa00120f5d3210d8a4a840efc5e1167107460f587812acd042636582ff02110656acb86a30bce4fbc91b83e90f921c4450a407380e6565c13082b5059e458c081c5e7141501ce0ca844500e616842694073832a0ad413081ef051226d408180730bc228a2039c65f08661b0c03987ed03be10a42bc8a11053628143b082cd03a1077e21984450b0e1fe43f6829b0aea28442c5858f0ad215440e6820a82070984219864703de18a435182d5166a49fc8a385e1106e15543e387cd20aa11ec2f3810327da077a16ac7110cbe1a8c130857f0bc24d343628a1700e620da144c2d50d46098414d80cb05121f2c38f921085af1c4421442d5856a0b3e2f38a22832b4c840ca8711056a09840f78429059e15442f08a292c2e2832167c4330c8e086c1f485e1145249fc9b28836832b111438884d304c207bc0049321032a17848538553142d083e2af820e856b1c3c079c71303de098421485e70866191c3148a2510da21c435b960f0d4a212442282ed0aaa155c07987c70f9a18c423d81df0bda48b2060c4d30b4e0302130c5e713e5082e0da895883df12b40f789fb088a1c4446741ef83de1a8c25a921083df12b44fc84450e26233a0ecc6a303b21aec2a98a130dca079e06a883883b318b451241b19406179c4ff40078752001a0caca030e1e28142f0927f04c22802060c5af044101be10587770329008e13183950e1e1c4c9b4806f03de16040d893470c964dbc93090cb2bfa05fc13281e7018246940c68119056a07641e288cd0046283a15acaf715fe0fd457541b18362098c389806f072a)) (q (ReplayFast.packedGroup 6 0x5ac14d40498bce014c3898429088a21c4436802313a202a415e839f0c760acc50589b50b3e093c1d38b99009102a6080805301430c5414d405380a61c3cacb80530e1e28ba029c71301521c3c61e80a90e1e30741318baf00a602f458480e90142190c3238c0f187225f45fe40bd84c602a40c7870f025a050c09880bd0dba0e7c0d241318e1e098c38980c0817b1c3c1318713017a03060c782ca817b098c0c7871301521c3c13183bd16a630f45d78053088a050c8c091cd2b962ff405e8fc50c760acc4d340bd975e2c24739878b070204c2054c0530e1e098c05e80a901822efc1c081af0de604c4131870f177e014c13484450dba080c32080e9185906be05e82630e1e03045df838104d2014c2c38445035e523473994ad03663eec0c28c2c83671c3c00e80bf158d06be05e82630e1e03045df838100a602a470f83bd1be6073c5634131825a063c3928de08183098c029870f017a179c2f08c43184a2ed4098897d180203a205ec0530e1e02f4060824d0bce04c661280471825030602980bd0e1e030452188b5160503061cf870f00a6098c7ff812d031e03040988a7a818312e42c3844501822ac45b781cf06fa3e245c78fb6818312e42228047116a299c552837d1f6e03044be8ac2817b161c3878263177e2c5c05e800516fa0a8456340bd8e1e0e7c7ff86dd04e2311c27c890f0bb6188a029c70f00a606bc5f24053837e06bc13180530e2628949b48573030a00740d940538c72098c2b987132606014c0028ab1031e307405e8b6e837f098c0df41af84c606bc38781bf97161c4c13181a913b204b400285730367063c7ea41af8e1e225c2f38a2f158e06045178ac704c6063c9b48713077a30f400e81cf1f2d06a62b9959c8347156c12d41958f7210a20bec9df00e6283a0bcc179055e198a0bcce971c8e0c3474040dd8aa62eda045c0dd011628bc03989ea82ef060c0d2415d800a0a6a0adc2fd0431056681b9033061e41aa0a6d3ef2799046e0af8714822b43ec912811b06e1015602a9010821f03f43ff922881232c744d64025804a014e0818a0e804b043c0298115004a02442b784290dc207ec0ec8a068123014caad8025821e228408a81010d56014c087856f085200948668837105e20e43e691830e42053404885e7026e27cca5289fe812310dc25982472b9e4764323856908fe163c019c09102ce00ca0a6d0cd105e460c2b78429026e280ca5289f7086e091c0be8568804b1aac4d6934d10720534a5289a3186200920a6c1951341014e087856f085215cc0298a31029a06c414d85530d7613844eb8187278a1fac3ed9195027e1dac080817b0db505362b98053029a27e44be8a290bb6288a0a6c4e70ae6014c0878a3102b215cc029810f029a28c20acc15102f5053621b89d7135e092c36f81fb02020bc414d91a9236a0c4a029c14d00a504de35d855303cd014e029810f13b227242b7842905322752029c10f0ae604dc0a686a3253e20e42b7842902b2014c0d84159821e52944ec414d8ae6043c09b829b027b092c1c181870dda0c7c1b287ef0ce220e420c41379362267414d813306f203e40bd4133830e04be92881218dda04764179183063d043e08a810d023a04bc4da810f0c6a458435b86a32c36048494c864b02fe46844e485ab0361043e09789b50d464a7c41790b72612043a097c65302431a8c4899356823b26944ce86b70d46430c8aa817f23420a6c95b8941136904562b98a2d0ae60b3a086c10d07520a6a086c573021a284414d8701108242cc43d87ef04cd043608689a507064a1441781af0535043e8d28a0c821b17bc14d4101937a2702009c39b002503e636f825481ef108c58640ef801a1402076c201047902b607380ac81b708bc2ba40c98c3a08aa05dc2ff2ab9013e363804e8003056400040af870a1e8a046cc2b177a0724601407fa7161ffc0b4406f87520eac154405d8d120902026c6810299012e83f8f230352389a01fc04b148100e65728ad880573dac7de81bf20fd00a60068cf5005201a464980291a2a06cc30e86110dc20eec6c082c91aae0abc5228185149900a63708c930c3a18441e283bd1b02355c1648d7303820abc1ae8a44801b00340b7802900560edc499402b801a05bca34802907360ef49ca8686805300340148cf502dd00a6006946924f200a40b782b70d16360466a8d730e5e00440df811c80530034a34948d0c7a03e40b79409265e4b6430e806905c656840b682c5046e07844b083e52335004e0218353026d00460d1805c801b004c0f5800d002205cc015802904f204f2015c01300563ea40f5800d00223e847e182ab19ea07f479d82251bc203bc07d80bb2a9e00fc7e68cf503fa3cec01c815b07863ec201cc04d007203da01fc4770b6a12240868fd080570f14006401181f605cc67a81fd00220ee415d80d9005600a4122813c802303ec05d8de102f200e467a81fd1e7603ec05d8fa901de16e47e68587009a057420e8fcd1f5224a411980f723a20a9423b81c6801b004c0f58cf503fa3cec6f08f9505720034182832706423e6c7d8806f002201fc01f86c080ff0aec862401180de004c0f582b9001a0c847d883271f3608b41828f9519ea07f479d8de100223f44102803f1f5203f411c82bb0d96511a01fc26d007e3f0a037c01303d60ae400683211f62) (q (ReplayFast.packedGroup 6 0x15ac564402981e62ac2007c013000205fc0018577151a037454b40018026000400185a10b4a16742bc857700c2161c0068e792036407c7ca841d001e3d2c29f901708f22a340638a96801f004c00085a500c2168480d859d203e10747ca80030a36161c46340018026000c2d2859d00c2146c2c3812d00020de40cd80ef122e3f440fe81671e76471405640018026018400185a10b4a16742c3800f0026146c030859d0b4a1684001808901ea161c5ef8093000200a47e84093801a3cec72b8f6903ba0eec3b28f5b1ede1ce43b64001883a2f7c07a800d0b0e024c7348fbb015a0eec1db800102163ea2049c0f50b0e00a2044c12d001a161c13a90a51d5e258c0b380e703fa3dec014c33b10b9003e096800d0a3614fc0fe893912c6104401481971e5a003c722402988223f44734800f82ce156400787e28007004c0018061001a004c00185a500c200a400a819103fa05aa001c01301261f0400182a50b4216942ce80610a36161c055853f058e047c0fe8c8316ca06344a391ed07f63334044819103760344774873d02c609f2049c01300c216942d080930157063c00180a50ffd024e3e0853f058e047c0fe8ad11906251c23c80ea8007004c09885a10b4a15e42bb8061012604b40c88003002a26e429f81fd12c6245c1bc80ab08f224e480b40ab80262ca45978b31030602aa001c01300c216942bb8093032204b409885a10af205fc0c781950a7e07f4163800315a2320c221847906f22ca45978b3111a62c6a0cac01300c216942bb80930d79064609681908263004c2d2857700c2024c0968131032305dc35e80eb83fa03aa0bbce79025a005473481fd0f3504c60098061025a15dc04985a5026207f435e4131802615dc03080930b4a05ac09886bc82d726e44794131858e31441dd8442825b1f04014410d886e433441b882f2bf209aa082c00d002903ae16387d8818f03ac23c80c70f9e2a643a18063098103ce0098aaf2c1e210438f925b155103762bc857701ba455422687ef107203a692d8ab881bb2a6421b85690fde20e492d8abc81ab4d3441b87d50f9a189c259937b106619e438240138e26004a060c00522e902f632e829e816f041451340b387160a6a050c3a9030e0d9a049d21d001901be0c192172789017e35382f105d500de37486eb0cde19c42f9803706c9014e75885891d6901263168a20808f024c0de40438cbe44f2020c9650082199c3b340419ea606e48244039a0be3a440dd8ff280471344138401f80261c5200bc013004a15d2009c0230026007c00b80050dba063c01c80410dee069a020c3bd003d00e600f801700720de402986b7232621042f38aa910ae29ca01cc0390026007c00b8005073e014c0c7804100862ab2020c18515b500e65d08013003e005c002818f043e2b6a00fc01300a6011c00b8005031e007c10f8fbd05863f5401c86f3008229dc5c893691f8a0acc037404184e60df4475401f808e004c00b818f00820014029935915aa210400f8273030a215c1d48fd506fa15cc52c401fa6d2004c0298041008e005c56a93591082456c024818f000a1bec36e88af14d213840c1939f02ee007c7ea8b81078649cc3668cb700be25ac4744049a6d22d22023c01700a6010435b9369008e2e845c18a6f0c8a1bf48689588808f014c0208013002e4da4023818f000a0df402480671f79012602980410026005c9b4804706fa0bc435b864527660a8a023cb6b169e2d5c52e864509720ea40e7929280872dac18a8afe8083004c0208bab0082005c0c788e300a62ad41d480051f89010602986b70c8a01042b980170026050c47180470752010c9ce837d10822d645b4915b0561011e5ce82d11709010e0a19221110a4eca020c053191a005c0098041028606041d4939d108242cc86b80b715ad01062f38ba6803f01040294013873a4da400b80530dba07ec0098951003e01065ca8b9b15aa094a00fc0530d6e154c020801f174203745c1401f8aa6014c1ce804303e21adc27087e70e6e49143be8a770df61914ab7862b127a48c400f8199033618042f8827b15bd004e02986fb0026050c471818f018201161d48fc48027011c0098353073a010c36e86cb121e092413b40138aa6014c1ce82710d66005c17488470e420124b0084ff0b1a0734009818f008901261ce8043222609e4138404780a61b740fd839d26d2005c12986fb008e061421a81d1123219143258b332612188a023cc0b0bce301a020c04103d219143288b90802f011c00b81a90201005e02395e5008e014c00b89b50d6e016cae18730808f011c4f385e713c5005e02380a1002e267ca5c89e4802f011c050919f138e0124080837b05e2014c35389e713be191412586b726b2005c42288410ac6557a050c023014221bc04840a184d2028402481010d4e014c38986fb2612275401c9347021a0bc4357864b14424d5c29284df03e502a64d681db13ed028643780910bce0124080805301422742024c7130352014c21480470d6e1b744f381fb04a6154cab7884701aa277a023c7130046014c37d804701e6111405989f7144227540ca816b02fa10cc2de862f04761f1c3e68797229e0642023c713009210a436e80a90bce282c02381fb13fd02a602986fb0dba283c0fd8435036248c4329864b136a4c249a340498046012402984450df6) (ReplayFast.packedGroup 6 0x298a046c0e90089019e1bc80450032460c85b91550e0205fc1ae90bb14ed015e0338044806f2a8402b829b14ee011400c821f070a00da02bc04500322a8402b8ac72276019e3548ab880af0a6caad80052642067201bc037278d006600c84e7008a023461680671742015c0a4936f18422dac3508aff0d6e0e24121882f216e176cab08bf880cf30b41ad809303f61f045568a0f0752019c6734093985a01145b580e115590236507801909ce054438880052642024a00cc0451816006450795fd17420e1404b81510e221dac26f8c1b027e1aec2a9808d106a1f6c2904097985a006450780452bfa2e844068aac803301145b5809726de2bfc1c48019185a023441790b7155a072c8d28b37059a309a00ccb6b0e22306c50780191559025e5b5804517420dfc046882f21d6025c59b87fd074a2ab204bd3090127309c2ed8c20811b01148f08c20811301143168c328033073c00294fd003102162b493c5086e2fda022c0e7008a04c404b80890126529405d81cf010a02340bd80a2810b039c0448093012e52940558085008a02ec08387ed0f9a04c4aad8141000a197c89a917501460ef4057927a81131bec00f8045810a025c3888093014202240738001030a02ec0c7804481431c44049815f012e039c00080a101760eac05186cd2bfa46843ff9663077a029416388188143025c073800102be424a04bc08501ce028404980ad012e028c32980bb03061362050c0ad0e2204c40d7808509c2036405d4097815a02ec05e809301fa034404280a101120b348d080972bed02f607e94fd0e2202f207ec21d033503663f380e6817b001407340af896611dc90e816b01cd027e057829a811f3a547b081b71ff100fe38880cc807b07f41bc81e303ca043c0af885b013e00f40479121007d027e0af885b06f203f43db803f05c6431406c809d005e02f4009403d82de31ec62a802f02c218f404f803d0221043e0f18379021e026c08c818b078e57f487d410f813604641bc810f031507960f1837902de051c15c41e3852e051c2d8800c8333346467c819918e9078607d954301b107761c186d680c301842f380ba83b7050414d41b18d8e1c34890800482f7197c0a0c1ef215904f655e8803155102a602b81fb07b21bec14d818f00ce004c67a4077a2b61c7cae090f4806f44c401b405f8362017c05440718c7a493c038803480bf04f402f851b02820e6c03b80230489050635f805b027a26d41d386532282210485981010e62094406580e6827b017ca5c814c80bf017c02780e680bf024409e805b0706017c11f413d8152016c35f864507062072054c05f145e565c02fc2d700be146c004829b00b6161c0c780a9027a26d41d28189020205042a98017211d04f602f930927dd02a614d851b0012059c2a98fc1074a26d4984819a80bf039c14d805f136a1c4432f86df0a36016c50790ad241a15fc4f3813d08ee02a202fc6bb0536016c1d28a0f00be20ac048814102010126313804882e3005c83e40f3831e059c7c440ed82020de407c404f8bce013a065c0cb06fe17844e980ed02e203be35383b481db03b44e48711053610a453a89cc81db1c444be842903624d2409b89cc819703bc17885e101da0c140bd86a70196031ca5c89b52ad221048598bb102ce0a6a065d4b901de042c3888429136a03cca52829b031e03ac0b383a50196398c25992051f7d03ce07986bb05d60a6a0ecc5e101d907561af884106fe19dc8d690c880cb189c03241d18d8e2eea0e6d15b0e3e149a0e4c6a3269a20bc8c18ad3015e178455541c7870a0a6a0dfc175243a0dda0dec01d085106e617c85fe8367003400a8026834b33e40d2417584be496205cc0b903fa286a028c18f00a20464094403f82ea00fa00ac1fd0029046e92d934d1821004e009811a811f004c047401180260042046c013011900fe009803e835f004c137417b802605ea04bc013012d03de00980f68353004c58241a78026228a0cdc013096d065e0098afc832b004c5a340db8026036a0c8c0130ee105c60098bc082d7004cacd4167802653ea0acc01324e105560098b42826b004c58f4131802630ea085c013142103d600989ae81e7004c50240ef8026275a076c013145103ae00989f881cf004c51640dd80262e8a068c01316f5031e0098a308177004c56240ad8026305a055c0131805028e0098b448127004c627408980262ef2042c0131855020e00983a280f3004c5b6407580262b3a030c0131575013e0098a22809b216c19f81fd009a09c485d8013067e02fc0b7885b03fa07dc57e80130bce51ba026d07f1f7a06d480440218026063c06d802504b208bc3e08021017a1c52010c01301b600940c7863d045e455c3e085830e16028c01081c4805f004c2ba40198e221b1c9908061260a42b436f8089017e02ec02784d1171257fc041808102aa02647f08409005e0a344b58287123e1ccc042804d04d2542c03c80ed00ea257401c922721ba0064069404fa6421b1c05f80bb009e024c17d874b295d024e00980bf215a1854302950b00f20e8c1dd83b7053a0a341a0404fa44a013a044c7d7243a216a03cc0bf2a162332017d3210d8e00bc04c8171222d018693983c3026a01e2014c0050201003e0ac83088007057c7ea40018af2000c00780290026003c000817f000615e421b80dd0ad2)))) (q (q (ReplayFast.packedGroup 6 0x1b149504025801e016c0c781670216009415380c6804b016c02f86c5254226d41d28fc48043040401480cb031e10a402d805f001e00842be81450a5e00cc0128171002e401c0da8fba8067063c02d800f02ce03cc075810b1f6a33140dd8647086e00cc23f40298852016c080805f001e0de404180210afa00940b380eb021600a4019d28d0f9500a621b84b30c8e49ec573814b1369009603986df15f6062441b882f136a1f348c190eb0bb2197c18f80c513de277c323816108622b9a010c00f0042541c0638a130dda047457d402185e203840b38360801f0084388800e804300640ab80190bce018400c8021027a064a010c019001e00942638021006615dc926879080430a6c0308aa90d5200a4afa91e1070a0082019c0612c36018454e86a9023600a625a8018804b003c0af8061004a00a4129961b150100a6007855b0aee033c007857700c202a46674025854601840318018804329bc9b78a38801f0094010800f1579008600c85e10042064c32e81da8043018400c86a300124d344179183106e1f3401481430c4e12cc32385e70072010c21b87c908fe15a4ae7802107d200cc91b81c880872974555821d149900e603080d5155100a603080190d46189c0048029032600e4021934d106e17844e98aab149e0dfc1044043860a0574a7e4039860a05749904029860a05749bb402580320f64030400f8bce0062004c00f0e2200244da802522420302012c00f001226d400c87110d8e009499081df26421c3401485e102a900a601485e1165500a6351934d10721c8425985e12372293a012c6e1003a00143598058801f1ffc363865f07760edc02191a111fe455c1418b3c8013003c00483bb2175003e00483bb088200241e0831c801300249b783bd0e2249cc01490bb077a4e2c1e1871100de04a400281ff0202003c01280da805300241de94ae804301dc8bf4009803200241698711054a1b1c0108029260a1c3430a81d126de0bec1b78377037e02c41db93950e664e4c0228b8900f6026424c803908522b5c0bc80d2808b1ccc99086c7260a1c4415280cd00724c344bc403980aa0abc0298e7a80530064004802105a61c44022837907260e4400e81bd01ea040414d8afb134a03d453a8137134215f44d1402180424e2c18086c70e950086363867f00420a940149321298212ba014c70b0e22076a010c02904221b1c01094af06d61d2a010c2110e221af414880208053006400482d30e220a9436380290e1600e40d890e1012100e636386e1243a15f44a38125024e074c0e281d70d42001421489a5134603d409b934c8053216c982921c80131c4415286c700320124014803900ce1644072921d0afa251c0048125024e075c0e2800500ad019e388806680df556cadb403980521c4401c8067877a49cc1e1807e807300a402482a50d8e09fc278854d243900a602482a50052019c17d9171037e00e2033c6c7009201bc040944d03ae1c2c01486e103fa1c44152801902824dbc0228355020202c43998057046e019a037c70b009200a437081fd0e220a94363801902824dbcaad8101008a0edc058805712d6019e664873503762de202bc429002e1ac48304045aab2432a014c6e103fa1c448c083bd24e605b41e180872716011409481ff295e0c2c014404980c2006414d955b0e22050c31386c7000a1a8c98286e504ae064a022d25703d900de27581b880330114024806700ae20bc8c18037003228bc1568c19020e30140379579016901be00c80670092011402b882f230600dc5178107030620e43ad8721130625fc61e81cf237243bc0d581ad0b1a10740788c4702c617a425f4045811a01bc044817f21c20214022801913ee26b41238138811b0214033804524a21c4400c94a5085204dc5014089810a019c0229251105e460c00c93c50112529450140898032019c0229251105e460c9cf89f7010b019c022806f24a220e43ad8721105e460c38886c7006e00640c18089020e43bc2b381cf2372137c0d581ad0b1a12a40eb812b014e1544002937726421c340428bc3197211d4283931080df019c01b8019008a024c04b809f011a02845d9882f0d52460c037810701462e6a04bc019006e019c0248057012e2efa051d4a51721028603386eb0089027e00c8037030e019c0978044812f20bc8c190eb063d024e03380370032011409989d4811b2d8c0224089808a00640338037011203343758c0d105e460c1564067811a0114033837f070a03b2046c04500ce0e14046406780ce024c4ea80452ab604041c4936f1359024e033808d809228ba033c067008a0e34024936f162e556c0ac406786f201245df80f9032d012600c8045006e054c5108037008a012403389b52aea072a033c379006e00643ff805b031e017c0cb83a9030e339c0fd4049808a28843548049006e1bec11f86e72bfa4dbc4178101135a42dca4e91a5016d00de01b8711158e006402286a300ce44ec5504067806e019c0c995790339019e01b80450e222b1cb0788410e3e03a202bc04523c2311a01bc0450032019c0e68841006e015c0468ac7091a46940c98abf12fa00da046c04500321ba44179183011a29dcaad8a63294a064c21b856902fe438451f810d0451023602280190dd220bc8c1809e80cf02344178067158e011404981c714ed024e022955b0166) (ReplayFast.packedGroup 6 0x6c16386e103fa00ac004815f23d9006eafe80090dc200ac0028283058e02e2005c11f088100260188035005a002c00b93850056003c00483bd07864dbc02882fb06de4ba408f801b01ee0eac010402d8016005c007803502be00b401b8042805b002c00b800f023e57f401c802d031900e600580350056005c00783bd02be00e402182c7272a206201cc017006f502401f400babfa4dbc2ce85a10032057c2d280350056000401b803900824e54aff800b078d01060158041022a43fc040807e8083003c22194090d7900e69b780372bfa003c01a83bb076e0114020940900721642022c02b272a2e2403d849911f1010601595fd006a23e400790ff00f648a402086d112f500de015800f006a1b84af591512176183430a8265076e00dc1018027007b07f40b495d9042100de8a8860d005600d409d9409002900d63ff83bd234200ac0048035004a00c411787ff05f600dc1dd80e305061674989874a806b1ffc1de80310ffe057c1dd802b23424dbc370803d007e20640fe8034805b1b8404a809b005900fe04d802b0fca206201ec02b28d20b1c01a403780561ffc8d086e103fa04640c6809b077600d6007800901c6009401a402d8056010c0fe88cc8057006401680090056017a016c02d006e57f402d4037805a003c01b89b5043a053201bd597049e0ea485c8841216600dc4058102806f013cacb83a92172210438f8671269900aea52802b005b000c9b780030012565c016804f032a0c5a018c009003d00b600180090202013c9b780ef01ed001e0c78006805700240c78017005600fc62e402b8012063c00b8587052a15fa014c18f002f005c016802b03fa0114003800f02be424c0e08eb700620ef4014402b801e00f401b802a807b001c007804701f600b40b78045002e0de43db8049034200f2024c05b06ba0f1400c85b9137d00f60cf803d1b95011600380170b6e011402a800306a63f4c3688fb2808b0114001805d000d011601681fd04e200de1de8006806346840f04007800e00b600b815f1b45001e0078007017d00a61388002800f003c00381fd10b5001e0b78029005a005c007855b0006088401387110032016cacb864504e20de40198363134a001c085402d805a00c401482fb26de014c29d85430ef2075c04e81a706e900c601481a3002d00a6014803100aa000a018c0370052000c0b78017001e096ca5d95eb009a454487091a10062048c0248901173e01f408481ff09fa009c1db88df020100de014800312aa014a014c02902de009cafe805e8053057c00bc059001e02fc00b8059006e015c0fe8028802f005c02b805f03f6000a00bc059001e02fc85d803300b200dc02b81fd02de14a4214801722a2468402280c90a66234202cc05900bb0ef485d4059800600dc02b81fd17fd015e3708056805f00bc0964057925e238c67c403780ae00b41e2927300aa000c01b800f0786011c07d8297124a4444194918700ba00bc1f18071040d015e1de802c80ab1b8400791512342183430a802d042e011a022c6150c3e011492c405385f60ddc024c6150c3e05d412f804581921272021c035143500e6333808f0da24292019c39b006500d618888a680670e4c001402d90b6003a014c16f0a510086010838b070e01d2010cacb071a04d200dd07f1ed6070c74f4003831e000a008c7110039000e00780110006006c19f816f017d006e010801b045e04b4001816f0042006c1178011001e08449ca88f3002b003c4dc81768007000c0088021002a04b40cc822f003900560088021001e0054294939510b500560108003002a007200dc01b004100560078021002208bc0d940038022000c010800f028a01349ca891702be0012008c01100060ef47de8d770042003c83f802b03824e5474f816f195500462d280050041000e0108379001e000c00881a5002a0012012c5830002161200ac021001e000c0088379034a08bc15c891700d205bc00a4003800600840148025003e008400293210335000e2d280210022000a014c029193201e2014c38b06fa0372008c00f0302060c008838b169d00960128191003e0334010800f030600643139355105e460c1568567172e19bc06140258042003c0e7818f030600941c58029077a00147de40299f2e00747c440258042003c00f80290032073c0c1802500ca4d545a5882f23060ab4a528b4c8053007c010800f0032001435191d926ee06a2012c12126a9008600c80210202016c02f800f031e00b40b3810b01960d8c06387110852460401280290afa03ac59684b31f6d00b6080805b001e06244da930902990086010805b02020bc402f800f005a15e401989b5006a031ca8386ab0bc2077451594b9136100d602d82f1075207540b380cb06c100ce178818902ce07e4063402d8042017c2ad810100b6096c01980350d9a00b201ac00f136a48140c4957903b100b602f80210ab61c44016854509da1a5426f8547029e446cb31818f09de096c01991f900b6003c0268083076e056c1a1803502ca084c06b808b2a8205f2016c05f0ab6096c01980ff084a00b424481132a7a4aac1a39204805b017c2ad825b084a053c01980ff09121de406f806b005a02740368215208900ce02f855b0442063c29a800e8043040402d805f001e0084012837f01c22bec0c4882f136a460c875831f1426)) (q (ReplayFast.packedGroup 3 0x41400740038016003c002800301f2007a005c00b0022003c002800305e60ef4019800d0e960074117800109a2063c01388f328d20052006c01d002616740c7800d031e1a3c34580030d66003c10881fd0a25002e0078005077a001a004c003001e0016afe800b002e00ac002800b002e08bc8a882652176002400d83b70031006e2d28016803300ac8d095eb0dc200f4479400b806257f400583c321f600ac00483b702be1152005c00b0012006c00c815f004200b401586e102de051c8f6402d943616442d08667022d00861a083bb047201fa00dc02b2bfa56dc9b785a300120ef42d2804a8017006c1de800a8037) (q (ReplayFast.packedGroup 1 0x57f407c80030bbe47a40c78017004a1604273820d0c12186c017803b08e1000e00480012bfa16940144001abfa001c00195fd0016057c0008023031e) (ReplayFast.packedGroup 0 0x2b00120004005827102e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33292 : (runProg 6 (evenMask 217) (s33292,get4 s33292 0) p33292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h47 h52 h60 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33292 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7444 u95 95),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R Z4871 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1808,(R Z5742 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z6803 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4046 u78 78),Z7742,(R u68 Z171 68)⟩,⟨Z1107,(R (R Z4994 u79 79) u109 109),Z1107,Z1107⟩,⟨(R Z2003 u47 47),Z6050,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2930 121),(R Z6956 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4398 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5170 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2176 106),Z6304,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7110,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z602,(R Z4718 u120 120),Z602,Z602⟩,⟨Z1508,Z5521,Z1508,Z1508⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6588 u46 46) u95 95),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3534,(R (R Z7287 u46 46) u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R (R Z7483 u46 46) u47 47),(R u65 Z24 65)⟩,⟨Z970,(R (R (R Z4890 u78 78) u114 114) u120 120),Z970,Z970⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R (R Z5824 u109 109) u114 114) u120 120),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u117 Z2752 117),(R Z6845 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4094 u79 79),(R Z7824 u47 47),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z5025 u79 79) u120 120),Z1127,Z1127⟩,⟨Z2026,Z6122,Z2026,Z2026⟩,⟨Z2946,(R Z7003 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4510,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5223,Z1326,Z1326⟩,⟨(R Z2212 u47 47),Z6362,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,(R (R Z7141 u46 46) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z660,(R Z4757 u78 78),Z660,Z660⟩,⟨Z1544,(R (R Z5562 u109 109) u120 120),Z1544,Z1544⟩,⟨(R u128 Z2488 128),(R (R Z6690 u46 46) u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3603,(R Z7328 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7553 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4919 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),(R Z5855 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,Z6893,Z2806,Z2806⟩⟩,⟨⟨(R Z279 u78 78),Z4164,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1174,(R Z5049 u79 79),Z1174,Z1174⟩,⟨Z2055,Z6174,Z2055,Z2055⟩,⟨(R u57 Z3013 57),Z7047,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z506,(R Z4624 u109 109),Z506,Z506⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5303 u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2234,(R Z6438 u47 47),Z2234,Z2234⟩,⟨Z3388,Z7191,Z3388,Z3388⟩⟩,⟨⟨Z719,(R (R Z4795 u78 78) u120 120),Z719,Z719⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5586,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6739 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3649,(R Z7365 u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3994 u78 78),(R Z7674 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4947 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z5986,Z1966,Z1966⟩,⟨(R u117 Z2848 117),Z6922,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4272,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1208 u32 32),Z5108,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z6248,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7073 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4666,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z5382 u109 109),Z1470,Z1470⟩,⟨(R Z2293 u124 124),Z6506,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3462,Z7242,Z3462,Z3462⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4842 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1738 u42 42),(R Z5693 u114 114),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u60 (R u52 Z2671 52) 60),(R Z6775 u46 46),(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩,⟨Z3727,(R Z7408 u47 47),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R Z7450 u47 47),(R u1 Z11 1)⟩,⟨Z917,(R (R Z4876 u78 78) u109 109),Z917,Z917⟩,⟨Z1816,(R Z5791 u109 109),Z1816,Z1816⟩,⟨(R u117 Z2739 117),Z6821,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z175,(R Z4056 u79 79),(R (R Z7763 u46 46) u47 47),Z175⟩,⟨Z1114,(R Z5000 u79 79),Z1114,Z1114⟩,⟨Z2010,Z6074,Z2010,Z2010⟩,⟨(R u121 Z2934 121),Z6971,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4406 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z5177,Z1299,Z1299⟩,⟨(R u106 Z2180 106),Z6318,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 Z3243 128),(R Z7115 u47 47),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z619,(R (R Z4739 u78 78) u79 79),Z619,Z619⟩,⟨Z1518,(R Z5528 u120 120),Z1518,Z1518⟩,⟨Z2472,Z6610,Z2472,Z2472⟩,⟨Z3550,Z7297,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7503 u95 95),(R u65 Z28 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4896 u78 78),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u68 Z1857 68),(R Z5831 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6857,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z248,(R Z4102 u79 79),(R (R Z7837 u46 46) u47 47),Z248⟩,⟨Z1132,(R (R (R Z5030 u79 79) u109 109) u114 114),Z1132,Z1132⟩,⟨Z2030,(R Z6134 u95 95),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z7013 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,(R Z4530 u114 114),Z436,Z436⟩,⟨Z1335,(R Z5260 u109 109),Z1335,Z1335⟩,⟨Z2219,Z6377,Z2219,Z2219⟩,⟨Z3353,(R Z7159 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z669,(R (R Z4762 u78 78) u114 114),Z669,Z669⟩,⟨Z1569,Z5567,Z1569,Z1569⟩,⟨(R u128 Z2492 128),Z6718,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3613,(R Z7339 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7634 u95 95),Z88⟩,⟨(R u53 Z1030 53),(R Z4926 u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1937,(R Z5862 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2810 53),Z6901,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z291,Z4182,Z291,Z291⟩,⟨(R Z1179 u95 95),(R Z5056 u79 79),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2060,(R Z6198 u95 95),Z2060,Z2060⟩,⟨(R u121 Z3039 121),Z7056,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4634 u109 109) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5328,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2238,Z6456,Z2238,Z2238⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩,⟨⟨(R Z729 u47 47),(R Z4815 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1659,(R Z5672 u109 109),Z1659,Z1659⟩,⟨Z2585,(R Z6744 u46 46),Z2585,Z2585⟩,⟨Z3680,(R Z7373 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4020 u78 78) u109 109),Z7691,(R u4 Z158 4)⟩,⟨Z1076,(R Z4967 u79 79),Z1076,Z1076⟩,⟨Z1970,Z6002,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R Z6928 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4296,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R Z5132 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6262,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7078 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4676 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1478,(R Z5390 u109 109),Z1478,Z1478⟩,⟨(R (R Z2319 u46 46) u47 47),Z6538,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3471,(R Z7253 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨(R u60 (R u52 Z2681 52) 60),Z6783,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩,⟨Z3735,Z7424,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R (R Z7458 u47 47) u95 95),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R Z4881 u78 78) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1825 4),(R (R Z5803 u114 114) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z6829,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4076 u79 79),(R (R Z7788 u47 47) u95 95),(R u1 Z186 1)⟩,⟨Z1119,(R (R Z5006 u79 79) u114 114),Z1119,Z1119⟩,⟨Z2016,(R Z6086 u46 46),Z2016,Z2016⟩,⟨(R u121 Z2938 121),(R Z6979 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1308,(R Z5182 u114 114),Z1308,Z1308⟩,⟨(R u106 Z2184 106),Z6330,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7124 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z4745 u78 78) u79 79) u114 114),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u96 Z1527 96),(R Z5538 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6634,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3583,Z7301,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7512,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z4903 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z5838 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z6874 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z254,(R (R Z4107 u79 79) u120 120),Z254,Z254⟩,⟨Z1143,(R (R Z5035 u79 79) u109 109),Z1143,Z1143⟩,⟨Z2036,Z6145,Z2036,Z2036⟩,⟨(R u121 Z2979 121),(R Z7024 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4590 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1339,Z5267,Z1339,Z1339⟩,⟨Z2223,(R Z6386 u46 46),Z2223,Z2223⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨Z706,(R Z4767 u78 78),Z706,Z706⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5572 u114 114),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u128 Z2496 128),(R Z6727 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3635,(R Z7349 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3974 u78 78) u79 79),Z7644,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4933 u79 79) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,Z5954,Z1952,Z1952⟩,⟨(R u53 Z2820 53),(R Z6908 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,Z4228,Z304,Z304⟩,⟨Z1185,Z5072,Z1185,Z1185⟩,⟨Z2071,Z6214,Z2071,Z2071⟩,⟨(R u60 (R u52 Z3072 52) 60),Z7062,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4646 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5333,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2242,Z6471,Z2242,Z2242⟩,⟨Z3424,Z7205,Z3424,Z3424⟩⟩,⟨⟨Z767,(R (R Z4820 u78 78) u114 114),Z767,Z767⟩,⟨(R u65 Z1698 65),Z5679,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R Z6760 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z7388 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4027 u78 78) u114 114),(R Z7719 u46 46),(R u68 Z163 68)⟩,⟨Z1091,(R Z4972 u79 79),Z1091,Z1091⟩,⟨Z1974,(R Z6016 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2918 57),Z6936,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4376,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z5142 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2163 106),Z6274,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z3197 128),Z7085,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4690 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u95 95),Z5401,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2386 106),(R Z6554 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3491,(R (R Z7262 u47 47) u95 95),Z3491,Z3491⟩⟩,⟨⟨Z864,(R Z4852 u78 78),Z864,Z864⟩,⟨Z1788,Z5707,Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6788,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3741,(R Z7430 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z7474,(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R (R Z4885 u78 78) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),(R Z5813 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z6839 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4087 u79 79),(R Z7805 u47 47),(R u65 Z208 65)⟩,⟨Z1123,(R Z5011 u79 79),Z1123,Z1123⟩,⟨Z2022,Z6106,Z2022,Z2022⟩,⟨(R u121 Z2942 121),Z6993,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1319,Z5192,Z1319,Z1319⟩,⟨(R u106 Z2188 106),(R Z6340 u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3321,(R Z7133 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z654,(R (R Z4750 u78 78) u79 79),Z654,Z654⟩,⟨Z1535,Z5554,Z1535,Z1535⟩,⟨Z2484,(R Z6658 u46 46),Z2484,Z2484⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7528 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4913 u79 79) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5846,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z6886,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z270,(R Z4118 u79 79),Z270,Z270⟩,⟨Z1158,(R (R (R Z5043 u79 79) u114 114) u120 120),Z1158,Z1158⟩,⟨Z2044,(R Z6154 u46 46),Z2044,Z2044⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7038,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u106 Z476 106),Z4602,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1375 91),Z5293,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2228,Z6422,Z2228,Z2228⟩,⟨Z3382,Z7182,Z3382,Z3382⟩⟩,⟨⟨Z711,(R Z4785 u78 78),Z711,Z711⟩,⟨(R u96 Z1646 96),Z5579,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2500 128),Z6734,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3642,Z7357,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3984 u78 78),(R Z7648 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4940 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,Z5970,Z1961,Z1961⟩,⟨(R u117 Z2844 117),(R Z6914 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4238 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),(R Z5084 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2080 u120 120),Z6234,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7068,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4652 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1431 96),Z5356,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2264 u42 42),(R Z6482 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩,⟨⟨Z780,(R Z4825 u78 78),Z780,Z780⟩,⟨Z1718,(R Z5685 u109 109),Z1718,Z1718⟩,⟨(R u52 Z2667 52),Z6769,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3718,Z7400,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4034 u78 78) u120 120),(R Z7735 u95 95),(R u68 Z167 68)⟩,⟨Z1100,(R Z4977 u79 79),Z1100,Z1100⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨(R u57 Z2926 57),(R Z6942 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4390 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5163,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2169 106),(R Z6284 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3209,(R Z7098 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z589 68),(R Z4713 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5408 u120 120),Z1500,Z1500⟩,⟨Z2433,(R Z6570 u95 95),Z2433,Z2433⟩,⟨Z3500,(R Z7275 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z890,(R Z4857 u78 78),Z890,Z890⟩,⟨Z1797,(R (R Z5728 u109 109) u120 120),Z1797,Z1797⟩,⟨(R u53 Z2728 53),(R Z6797 u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3761,Z7438,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7447,(R u1 Z7 1)⟩,⟨(R Z914 u114 114),(R (R Z4872 u78 78) u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1813,(R Z5748 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z6809 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4048 u78 78),Z7743,(R u68 Z172 68)⟩,⟨Z1108,(R Z4995 u79 79),Z1108,Z1108⟩,⟨Z2005,Z6054,Z2005,Z2005⟩,⟨(R u121 Z2931 121),Z6961,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4400 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5171 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),Z6306,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7112,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z603,(R Z4719 u120 120),Z603,Z603⟩,⟨Z1509,(R Z5524 u109 109),Z1509,Z1509⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6592 u47 47) u95 95),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3540,Z7293,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z7495,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z4892 u78 78) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z5826 u109 109) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z6850 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),(R Z4096 u79 79),(R (R Z7827 u46 46) u47 47),(R u65 Z219 65)⟩,⟨Z1128,(R Z5027 u79 79),Z1128,Z1128⟩,⟨Z2027,Z6124,Z2027,Z2027⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7004 u95 95),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z428 65),Z4518,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,(R Z5229 u114 114),Z1328,Z1328⟩,⟨(R Z2215 u47 47),(R Z6366 u95 95),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3341,(R (R Z7142 u47 47) u95 95),Z3341,Z3341⟩⟩,⟨⟨Z663,(R Z4759 u78 78),Z663,Z663⟩,⟨(R Z1551 u78 78),(R Z5564 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2489,(R (R Z6692 u46 46) u47 47),Z2489,Z2489⟩,⟨Z3608,Z7333,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R (R Z7561 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1018 u116 116),(R Z4920 u79 79),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1919 u109 109),(R Z5856 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2807 53),Z6895,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4166 u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1176 u95 95),(R Z5050 u79 79),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2056,Z6178,Z2056,Z2056⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4626 u109 109) u114 114),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5305,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨Z3390,Z7192,Z3390,Z3390⟩⟩,⟨⟨Z722,(R Z4797 u78 78),Z722,Z722⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5659 u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6740,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3651,(R (R Z7366 u46 46) u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4004 u78 78),(R Z7675 u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4948 u79 79) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,Z5990,Z1967,Z1967⟩,⟨Z2869,(R Z6923 u95 95),Z2869,Z2869⟩⟩,⟨⟨Z334,(R Z4282 u109 109),Z334,Z334⟩,⟨(R u96 Z1210 96),(R Z5109 u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2100 57),Z6250,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3158,Z7074,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),Z4668,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R Z5386 u120 120),Z1471,Z1471⟩,⟨Z2313,Z6510,Z2313,Z2313⟩,⟨Z3467,(R Z7244 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4843 u78 78) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),(R (R Z5694 u114 114) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2673 52),(R Z6776 u47 47),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3729,Z7411,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R Z7455 u95 95),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4877 u78 78) u109 109) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1817,(R (R Z5792 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4060 u79 79),(R (R Z7783 u46 46) u95 95),(R u1 Z176 1)⟩,⟨Z1115,(R Z5001 u79 79),Z1115,Z1115⟩,⟨Z2012,Z6077,Z2012,Z2012⟩,⟨(R u121 Z2935 121),Z6972,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4407 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,(R Z5178 u114 114),Z1300,Z1300⟩,⟨(R u106 Z2181 106),Z6322,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u128 Z3245 128),Z7118,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4742 u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6614 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3566,(R Z7298 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7506,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R Z4897 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R (R Z5833 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z6865 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z249,(R Z4104 u79 79),(R (R Z7843 u46 46) u47 47),Z249⟩,⟨Z1134,(R (R Z5031 u79 79) u109 109),Z1134,Z1134⟩,⟨Z2032,Z6138,Z2032,Z2032⟩,⟨(R u57 Z2953 57),Z7017,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4536,Z440,Z440⟩,⟨Z1336,Z5263,Z1336,Z1336⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,⟨Z3355,(R Z7160 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z675 u46 46),(R Z4763 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1573,(R Z5568 u120 120),Z1573,Z1573⟩,⟨Z2493,Z6719,Z2493,Z2493⟩,⟨Z3620,(R Z7340 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3898 u79 79),(R Z7639 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4928 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1945 u46 46),(R Z5864 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),Z6902,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z301,Z4186,Z301,Z301⟩,⟨(R Z1180 u95 95),Z5057,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2061,Z6202,Z2061,Z2061⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7057,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4635 u109 109) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5329,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2239,Z6462,Z2239,Z2239⟩,⟨Z3417,(R Z7198 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z731 u47 47),(R Z4817 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u1 Z1663 1),(R Z5674 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6745 u47 47),Z2613,Z2613⟩,⟨Z3682,(R Z7379 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4023 u78 78),(R Z7693 u46 46),(R u68 Z160 68)⟩,⟨Z1087,(R Z4968 u79 79),Z1087,Z1087⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u57 Z2914 57),(R Z6929 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4298 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R Z5134 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6266,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7079 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4678 u114 114) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,(R (R Z5393 u109 109) u120 120),Z1479,Z1479⟩,⟨(R Z2320 u46 46),Z6545,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3472,(R Z7254 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),(R Z4848 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5701,Z1779,Z1779⟩,⟨(R u60 (R u52 Z2683 52) 60),(R Z6784 u95 95),(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩,⟨Z3737,(R Z7425 u95 95),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z7463,(R u1 Z16 1)⟩,⟨(R u91 Z948 91),(R (R Z4882 u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1827 4),(R Z5806 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6833,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4080 u79 79),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z202 65)⟩,⟨Z1120,(R Z5007 u79 79),Z1120,Z1120⟩,⟨Z2018,(R Z6088 u46 46),Z2018,Z2018⟩,⟨(R u121 Z2939 121),Z6985,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4488,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R Z5183 u120 120),Z1310,Z1310⟩,⟨(R u106 Z2185 106),(R Z6334 u46 46),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7128 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4746 u78 78) u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1528 96),Z5540,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6638 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3585,Z7302,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7518 u46 46),(R u65 Z33 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4905 u79 79),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u53 Z1874 53),(R (R Z5839 u114 114) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z257,(R (R Z4108 u79 79) u120 120),Z257,Z257⟩,⟨Z1146,(R (R Z5036 u79 79) u114 114),Z1146,Z1146⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7027 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4592 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1340,(R Z5281 u120 120),Z1340,Z1340⟩,⟨Z2224,(R Z6390 u47 47),Z2224,Z2224⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨Z707,(R Z4772 u78 78),Z707,Z707⟩,⟨(R u96 Z1643 96),(R (R Z5573 u114 114) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2497 128),(R Z6728 u47 47),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3637,(R Z7350 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3976 u78 78) u79 79),Z7645,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4935 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6911,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z306,(R Z4230 u114 114),Z306,Z306⟩,⟨Z1186,Z5074,Z1186,Z1186⟩,⟨(R Z2077 u120 120),(R Z6218 u46 46),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7063,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4649 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5336 u120 120),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u60 Z2248 60),Z6474,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨Z771,(R Z4821 u78 78),Z771,Z771⟩,⟨(R u65 Z1700 65),(R Z5680 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6764,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3692,(R Z7389 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4028 u78 78) u114 114),(R Z7723 u46 46),(R u68 Z164 68)⟩,⟨Z1093,(R (R Z4973 u79 79) u114 114),Z1093,Z1093⟩,⟨Z1975,(R Z6018 u47 47),Z1975,Z1975⟩,⟨(R u57 Z2920 57),(R Z6937 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4378,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5144 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2164 106),(R Z6278 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z3198 128),Z7087,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4692 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u95 95),Z5402,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2391 106),(R Z6556 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3493,Z7266,Z3493,Z3493⟩⟩,⟨⟨Z882,(R (R Z4853 u78 78) u114 114),Z882,Z882⟩,⟨Z1789,(R Z5719 u114 114),Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6789 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R Z7431 u47 47),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R Z7475 u46 46),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R Z4887 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5819 u109 109) u120 120),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u117 Z2749 117),Z6842,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4088 u79 79),(R Z7819 u46 46),(R u65 Z212 65)⟩,⟨Z1124,(R (R Z5021 u79 79) u109 109),Z1124,Z1124⟩,⟨Z2023,Z6110,Z2023,Z2023⟩,⟨(R u121 Z2943 121),Z6995,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4498 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1320,Z5197,Z1320,Z1320⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨Z3325,(R Z7134 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z655,(R Z4752 u78 78),Z655,Z655⟩,⟨(R u96 Z1537 96),(R Z5555 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2485,(R Z6662 u47 47),Z2485,Z2485⟩,⟨Z3593,(R Z7316 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R Z7533 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4915 u79 79) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5848 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6888,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4120 u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,(R (R Z5045 u79 79) u114 114),Z1161,Z1161⟩,⟨Z2047,(R Z6156 u46 46),Z2047,Z2047⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7042,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u106 Z482 106),Z4604,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1376 91),(R Z5294 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨Z3384,(R Z7184 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z713,(R Z4792 u78 78),Z713,Z713⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5580,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2502,Z6736,Z2502,Z2502⟩,⟨Z3644,(R Z7358 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3986 u78 78),(R Z7649 u47 47),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z4943 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u117 Z2845 117),Z6917,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4246,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1204 u32 32),Z5086,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2081 u120 120),Z6238,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7070,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4656,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5362,Z1447,Z1447⟩,⟨(R u106 Z2269 106),Z6494,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3456,(R Z7234 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R Z781 u32 32),(R Z4838 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1734 u42 42),(R Z5686 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 (R u52 Z2668 52) 60),(R Z6770 u95 95),(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩,⟨Z3719,Z7401,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4035 u78 78) u120 120),(R Z7736 u95 95),(R u68 Z168 68)⟩,⟨Z1101,(R Z4978 u79 79),Z1101,Z1101⟩,⟨(R Z1998 u47 47),Z6038,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6943 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4392 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5164,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2173 106),Z6294,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3211,Z7107,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),(R Z4714 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,(R Z5413 u120 120),Z1505,Z1505⟩,⟨Z2435,(R Z6577 u95 95),Z2435,Z2435⟩,⟨Z3505,(R Z7279 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z895,(R Z4858 u78 78),Z895,Z895⟩,⟨Z1802,(R Z5734 u120 120),Z1802,Z1802⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3762,Z7439,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,Z7448,(R u1 Z8 1)⟩,⟨(R Z915 u114 114),(R Z4874 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1814,(R Z5749 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6819,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4050 u79 79),(R Z7755 u46 46),(R u68 Z173 68)⟩,⟨Z1110,(R Z4997 u79 79),Z1110,Z1110⟩,⟨Z2007,Z6058,Z2007,Z2007⟩,⟨(R u121 Z2932 121),Z6964,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4402,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5172 u114 114),Z1288,Z1288⟩,⟨(R u106 Z2178 106),Z6310,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3237 u47 47),Z7113,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z609,(R Z4720 u120 120),Z609,Z609⟩,⟨Z1510,Z5525,Z1510,Z1510⟩,⟨(R (R Z2453 u79 79) u109 109),Z6602,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3547,Z7295,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7501,(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z4893 u78 78) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R (R Z5827 u109 109) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2754 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,(R (R Z4098 u79 79) u114 114),(R Z7833 u46 46),Z225⟩,⟨Z1129,(R Z5028 u79 79),Z1129,Z1129⟩,⟨Z2028,Z6126,Z2028,Z2028⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7005 u46 46) u95 95),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z430 65),Z4520,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R Z5231 u120 120),Z1329,Z1329⟩,⟨Z2216,Z6370,Z2216,Z2216⟩,⟨Z3351,Z7146,Z3351,Z3351⟩⟩,⟨⟨Z664,(R (R Z4760 u78 78) u109 109),Z664,Z664⟩,⟨Z1567,(R Z5565 u109 109),Z1567,Z1567⟩,⟨(R u128 Z2490 128),Z6715,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3609,(R Z7334 u95 95),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,Z7568,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4923 u79 79),Z1023,Z1023⟩,⟨Z1924,(R (R Z5858 u114 114) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2808 53),(R Z6897 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R Z4174 u120 120),Z281,Z281⟩,⟨(R Z1177 u95 95),(R (R Z5052 u79 79) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2057,Z6190,Z2057,Z2057⟩,⟨(R u121 Z3037 121),(R Z7049 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z515,(R (R Z4628 u109 109) u114 114),Z515,Z515⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5308 u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2236,Z6453,Z2236,Z2236⟩,⟨Z3412,(R Z7193 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R Z727 u47 47),(R Z4798 u78 78),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5661,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3671,(R (R Z7367 u47 47) u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4006 u78 78),(R Z7678 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4950 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5994 u95 95),Z1968,Z1968⟩,⟨(R u52 Z2871 52),Z6926,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4290 u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R Z5111 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2102 57),Z6254,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7076,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4672,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z5388,Z1472,Z1472⟩,⟨(R (R Z2316 u46 46) u47 47),Z6514,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3469,(R Z7248 u95 95),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z840 65),(R Z4844 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),(R Z5697 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u60 (R u52 Z2675 52) 60),Z6781,(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩,⟨Z3732,Z7412,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7456 u95 95),(R u1 Z13 1)⟩,⟨Z940,(R (R Z4878 u78 78) u109 109),Z940,Z940⟩,⟨Z1818,(R Z5798 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z6825 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4066 u79 79),(R (R Z7784 u47 47) u95 95),(R u1 Z180 1)⟩,⟨Z1116,(R (R Z5004 u79 79) u109 109),Z1116,Z1116⟩,⟨Z2013,Z6078,Z2013,Z2013⟩,⟨(R u121 Z2936 121),(R Z6973 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,(R Z4408 u120 120),Z384,Z384⟩,⟨Z1302,(R (R Z5179 u114 114) u120 120),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6326,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3263 u95 95),Z7122,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4743 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1520,Z5535,Z1520,Z1520⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6618 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3581,Z7299,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7508 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z4899 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R (R Z5834 u109 109) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6870 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z250,(R (R Z4105 u79 79) u120 120),Z250,Z250⟩,⟨Z1135,(R (R (R Z5032 u79 79) u109 109) u120 120),Z1135,Z1135⟩,⟨Z2033,Z6140,Z2033,Z2033⟩,⟨(R u57 Z2955 57),(R Z7018 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z446,(R Z4538 u120 120),Z446,Z446⟩,⟨Z1337,(R Z5264 u120 120),Z1337,Z1337⟩,⟨Z2221,Z6379,Z2221,Z2221⟩,⟨Z3357,(R Z7163 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4764 u78 78) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5570,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 Z2494 128),(R Z6722 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3632,Z7343,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3950 u114 114),(R Z7640 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z4929 u79 79) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1948 u46 46),(R Z5865 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),Z6905,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,Z4218,Z302,Z302⟩,⟨(R Z1181 u95 95),(R Z5067 u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2065,Z6206,Z2065,Z2065⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7058,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z523,(R (R Z4636 u109 109) u120 120),Z523,Z523⟩,⟨Z1394,Z5331,Z1394,Z1394⟩,⟨Z2240,Z6469,Z2240,Z2240⟩,⟨Z3418,(R Z7199 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z758,(R (R Z4818 u78 78) u109 109),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5676 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2623 52),Z6749,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3684,(R Z7384 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4025 u78 78) u114 114),(R Z7699 u95 95),(R u68 Z161 68)⟩,⟨Z1088,(R Z4970 u79 79),Z1088,Z1088⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R u57 Z2916 57),Z6933,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4306,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),Z5136,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2123 121),Z6270,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3183 u46 46),Z7083,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4680 u114 114) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,(R Z5395 u109 109),Z1481,Z1481⟩,⟨(R Z2321 u47 47),Z6546,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3488,(R Z7259 u95 95),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R Z4850 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,(R Z5703 u120 120),Z1782,Z1782⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6785,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩,⟨Z3738,Z7426,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R Z7464 u46 46),(R u1 Z17 1)⟩,⟨Z950,(R (R Z4883 u78 78) u114 114),Z950,Z950⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5807 u120 120),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2745 117),(R Z6835 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4085 u79 79),(R Z7800 u47 47),(R u65 Z206 65)⟩,⟨Z1121,(R (R Z5008 u79 79) u120 120),Z1121,Z1121⟩,⟨Z2020,(R Z6090 u47 47),Z2020,Z2020⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4489 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,(R Z5188 u120 120),Z1313,Z1313⟩,⟨(R u106 Z2186 106),(R Z6336 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7131,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4747 u78 78) u79 79) u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 Z1530 96),(R Z5551 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2481,(R Z6642 u47 47),Z2481,Z2481⟩,⟨Z3586,(R Z7303 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7522 u95 95),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z4907 u79 79),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u53 Z1879 53),(R Z5842 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),Z6884,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z258,(R Z4114 u79 79),Z258,Z258⟩,⟨Z1153,(R (R Z5038 u79 79) u120 120),Z1153,Z1153⟩,⟨Z2039,Z6148,Z2039,Z2039⟩,⟨Z2999,(R Z7028 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z466 u42 42),(R Z4598 u114 114),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1369 91),Z5284,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2225,Z6402,Z2225,Z2225⟩,⟨Z3375,Z7178,Z3375,Z3375⟩⟩,⟨⟨Z708,(R (R Z4778 u78 78) u114 114),Z708,Z708⟩,⟨(R u96 Z1644 96),(R Z5576 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2498,Z6732,Z2498,Z2498⟩,⟨Z3639,(R Z7353 u95 95),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3978 u78 78),Z7646,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4936 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z6912,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,(R Z4232 u114 114),Z310,Z310⟩,⟨Z1189,Z5079,Z1189,Z1189⟩,⟨Z2078,(R Z6220 u46 46),Z2078,Z2078⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,(R Z4650 u114 114),Z546,Z546⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5338,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u60 Z2259 60),(R Z6478 u46 46),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩,⟨⟨Z773,(R (R Z4822 u78 78) u120 120),Z773,Z773⟩,⟨Z1706,(R (R Z5681 u109 109) u114 114),Z1706,Z1706⟩,⟨(R Z2663 u116 116),Z6767,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3696,(R (R Z7392 u46 46) u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4031 u78 78),(R (R Z7727 u46 46) u47 47),(R u68 Z165 68)⟩,⟨Z1098,(R Z4974 u79 79),Z1098,Z1098⟩,⟨Z1976,(R Z6020 u47 47),Z1976,Z1976⟩,⟨(R u57 Z2921 57),Z6940,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4386,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5159 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2166 106),(R Z6280 u46 46),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 Z3199 128),Z7089,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4696 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5403 u114 114),Z1498,Z1498⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6558 u47 47),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3495,Z7272,Z3495,Z3495⟩⟩,⟨⟨Z885,(R Z4854 u78 78),Z885,Z885⟩,⟨Z1790,Z5720,Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z6790 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3758,Z7434,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7476 u47 47),(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z4888 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),(R Z5822 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z6843,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4090 u79 79) u109 109),(R Z7820 u47 47),(R u65 Z213 65)⟩,⟨Z1125,(R (R Z5023 u79 79) u114 114),Z1125,Z1125⟩,⟨Z2024,Z6114,Z2024,Z2024⟩,⟨(R u121 Z2944 121),(R Z6997 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R Z5202 u114 114),Z1322,Z1322⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3327,(R Z7139 u95 95),Z3327,Z3327⟩⟩,⟨⟨Z657,(R Z4754 u78 78),Z657,Z657⟩,⟨(R u96 Z1539 96),(R Z5559 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u128 Z2486 128),(R Z6674 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3595,(R Z7317 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7534 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4916 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5849 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z6889,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4122,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,(R (R Z5046 u79 79) u114 114),Z1165,Z1165⟩,⟨Z2052,(R Z6158 u47 47),Z2052,Z2052⟩,⟨(R u57 Z3010 57),Z7043,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4606 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z5297,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨Z3385,(R Z7185 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z716,(R (R Z4793 u78 78) u114 114),Z716,Z716⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5582 u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6737,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3645,(R Z7359 u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3987 u78 78),(R Z7654 u95 95),(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R (R Z4944 u79 79) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨(R u117 Z2846 117),Z6919,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨Z1205,Z5087,Z1205,Z1205⟩,⟨(R Z2082 u120 120),Z6242,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7071,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4658 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,(R Z5369 u120 120),Z1450,Z1450⟩,⟨(R u106 Z2270 106),(R Z6498 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3458,(R Z7235 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R Z783 u32 32),(R Z4840 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1735,(R Z5689 u120 120),Z1735,Z1735⟩,⟨(R u52 Z2669 52),Z6773,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3722,(R Z7402 u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4042 u78 78),(R (R Z7737 u46 46) u95 95),(R u68 Z169 68)⟩,⟨Z1103,(R Z4991 u79 79),Z1103,Z1103⟩,⟨Z2000,Z6042,Z2000,Z2000⟩,⟨(R u57 Z2928 57),Z6947,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4394,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5166 u109 109) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2174 106),Z6298,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7108,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4715 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1506,(R Z5414 u120 120),Z1506,Z1506⟩,⟨Z2444,(R Z6578 u95 95),Z2444,Z2444⟩,⟨Z3527,(R Z7280 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z901,(R Z4869 u78 78),Z901,Z901⟩,⟨Z1803,Z5737,Z1803,Z1803⟩,⟨(R u53 Z2731 53),Z6800,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3763,(R Z7440 u46 46),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R Z7449 u46 46),(R u1 Z9 1)⟩,⟨(R Z916 u114 114),(R Z4875 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,(R (R Z5790 u109 109) u114 114),Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z6820 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4052 u79 79),(R Z7759 u46 46),(R u68 Z174 68)⟩,⟨Z1113,(R (R Z4998 u79 79) u120 120),Z1113,Z1113⟩,⟨Z2008,Z6070,Z2008,Z2008⟩,⟨(R u121 Z2933 121),Z6965,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4405 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,Z5176,Z1296,Z1296⟩,⟨(R u106 Z2179 106),(R Z6314 u95 95),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z3242 128),(R Z7114 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z615,Z4730,Z615,Z615⟩,⟨Z1517,Z5527,Z1517,Z1517⟩,⟨Z2454,Z6606,Z2454,Z2454⟩,⟨Z3548,Z7296,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7502,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R (R Z4894 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R (R Z5828 u109 109) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R (R Z6853 u47 47) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,(R (R Z4100 u79 79) u114 114),(R Z7834 u47 47),Z228⟩,⟨Z1130,(R (R Z5029 u79 79) u109 109),Z1130,Z1130⟩,⟨Z2029,Z6130,Z2029,Z2029⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7006 u47 47) u95 95),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4529 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,Z5257,Z1331,Z1331⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨Z3352,(R Z7154 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z666,(R Z4761 u78 78),Z666,Z666⟩,⟨Z1568,(R Z5566 u114 114),Z1568,Z1568⟩,⟨Z2491,Z6716,Z2491,Z2491⟩,⟨Z3610,Z7338,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,Z7633,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4925 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R (R Z5859 u114 114) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2809 53),(R Z6898 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z290,(R Z4175 u120 120),Z290,Z290⟩,⟨Z1178,(R (R Z5053 u79 79) u120 120),Z1178,Z1178⟩,⟨Z2058,Z6194,Z2058,Z2058⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7053,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4633 u109 109) u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1391 91),(R Z5309 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2237,Z6454,Z2237,Z2237⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩,⟨⟨(R Z728 u47 47),(R Z4814 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5662,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u52 Z2576 52),Z6743,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3675,Z7371,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4018 u78 78) u109 109),(R (R Z7682 u46 46) u47 47),(R u4 Z156 4)⟩,⟨Z1070,(R Z4951 u79 79),Z1070,Z1070⟩,⟨Z1969,Z5998,Z1969,Z1969⟩,⟨(R u52 Z2878 52),Z6927,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4291 u114 114),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z5113,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6260 u95 95),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3180 u64 64),Z7077,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4674 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z5389,Z1473,Z1473⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6518 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3470,Z7251,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4845 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u114 114),(R Z5698 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u60 (R u52 Z2677 52) 60),Z6782,(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩,⟨Z3733,Z7423,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R (R Z7457 u46 46) u95 95),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1822 4),Z5801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z6826 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4068 u79 79),(R (R Z7787 u46 46) u95 95),(R u1 Z181 1)⟩,⟨Z1118,(R Z5005 u79 79),Z1118,Z1118⟩,⟨Z2014,Z6082,Z2014,Z2014⟩,⟨(R u121 Z2937 121),Z6976,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨Z1305,(R Z5181 u114 114),Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6328,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7123,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4744 u78 78) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1526 u32 32),Z5537,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6630,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3582,Z7300,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7509 u47 47),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4900 u78 78) u120 120),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1865 u116 116),(R Z5837 u109 109),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2759 53),(R Z6871 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,(R (R Z4106 u79 79) u120 120),Z251,Z251⟩,⟨Z1137,(R (R Z5034 u79 79) u109 109),Z1137,Z1137⟩,⟨Z2035,Z6142,Z2035,Z2035⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7023 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z461,Z4546,Z461,Z461⟩,⟨Z1338,Z5266,Z1338,Z1338⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨Z3359,(R (R Z7167 u46 46) u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z678 u46 46),(R Z4766 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5571,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2495,Z6725,Z2495,Z2495⟩,⟨Z3633,Z7347,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3954,(R Z7643 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4932 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),(R Z5871 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),Z6907,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,Z4226,Z303,Z303⟩,⟨Z1182,Z5071,Z1182,Z1182⟩,⟨Z2067,Z6210,Z2067,Z2067⟩,⟨(R u60 (R u52 Z3061 52) 60),(R Z7059 u95 95),(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4642 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u60 Z1410 60),(R Z5332 u109 109),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩,⟨⟨Z762,(R Z4819 u78 78),Z762,Z762⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6754,Z2639,Z2639⟩,⟨Z3689,(R Z7385 u47 47),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4026 u78 78) u114 114),Z7706,(R u68 Z162 68)⟩,⟨Z1090,(R (R Z4971 u79 79) u109 109),Z1090,Z1090⟩,⟨Z1973,(R Z6014 u46 46),Z1973,Z1973⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4374,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5137,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6272,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3196 128),Z7084,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4686 u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u95 95),(R Z5396 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2385 106),Z6550,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3489,(R (R Z7261 u46 46) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4851 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5704 u120 120),Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3739,Z7428,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7470 u46 46),(R u1 Z18 1)⟩,⟨(R u91 Z952 91),(R Z4884 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1831 4),(R Z5812 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6836 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4086 u79 79),Z7803,(R u65 Z207 65)⟩,⟨Z1122,(R Z5010 u79 79),Z1122,Z1122⟩,⟨Z2021,Z6102,Z2021,Z2021⟩,⟨(R u121 Z2941 121),(R Z6989 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,(R Z5189 u120 120),Z1316,Z1316⟩,⟨(R u106 Z2187 106),(R Z6338 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3319,Z7132,Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4749 u78 78) u79 79),Z653,Z653⟩,⟨Z1533,Z5552,Z1533,Z1533⟩,⟨(R u128 Z2483 128),Z6654,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3589,(R Z7304 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7527 u46 46),Z35⟩,⟨(R u68 Z999 68),(R Z4912 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R Z5843 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),Z6885,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,(R Z4116 u79 79),Z264,Z264⟩,⟨Z1155,(R (R Z5042 u79 79) u114 114),Z1155,Z1155⟩,⟨Z2040,Z6150,Z2040,Z2040⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7031 u46 46) u47 47),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4600 u114 114),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1370 91),(R (R Z5288 u109 109) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2226,Z6418,Z2226,Z2226⟩,⟨Z3376,(R Z7179 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z710,(R (R Z4780 u78 78) u120 120),Z710,Z710⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5577 u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2499 128),Z6733,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3641,Z7356,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3982 u78 78),Z7647,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4938 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,Z5966,Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R Z6913 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z323,Z4234,Z323,Z323⟩,⟨Z1192,Z5081,Z1192,Z1192⟩,⟨(R Z2079 u120 120),(R Z6222 u47 47),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4651 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5355 u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u60 Z2261 60),(R Z6480 u46 46),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3428,(R Z7229 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R Z779 u32 32),(R Z4824 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1712,(R (R Z5683 u109 109) u120 120),Z1712,Z1712⟩,⟨Z2665,Z6768,Z2665,Z2665⟩,⟨Z3716,Z7399,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4032 u78 78),(R Z7733 u95 95),(R u68 Z166 68)⟩,⟨Z1099,(R (R Z4975 u79 79) u120 120),Z1099,Z1099⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u57 Z2922 57),Z6941,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4388,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5161 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2167 106),(R Z6282 u47 47),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u128 Z3200 128),(R Z7091 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4702,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u95 95),(R (R Z5404 u114 114) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2432,(R Z6560 u47 47),Z2432,Z2432⟩,⟨Z3498,(R Z7274 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z888,(R (R Z4855 u78 78) u120 120),Z888,Z888⟩,⟨Z1793,(R Z5721 u120 120),Z1793,Z1793⟩,⟨(R u53 Z2727 53),Z6796,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3759,(R Z7435 u95 95),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7479 u46 46),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4889 u78 78) u114 114),Z966,Z966⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5823 u109 109) u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2751 117),(R Z6844 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4092 u79 79) u109 109),(R Z7823 u46 46),(R u65 Z214 65)⟩,⟨Z1126,(R Z5024 u79 79),Z1126,Z1126⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u121 Z2945 121),(R Z6998 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,Z5206,Z1325,Z1325⟩,⟨(R Z2210 u47 47),Z6358,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3331,(R Z7140 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z658,(R Z4756 u78 78),Z658,Z658⟩,⟨(R u96 Z1541 96),(R Z5561 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2487,(R Z6678 u47 47),Z2487,Z2487⟩,⟨Z3596,(R Z7323 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,Z7540,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4917 u79 79) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R (R Z5853 u114 114) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6892 u95 95),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z277,Z4126,Z277,Z277⟩,⟨Z1167,(R (R Z5047 u79 79) u120 120),Z1167,Z1167⟩,⟨Z2053,Z6170,Z2053,Z2053⟩,⟨(R u57 Z3011 57),(R Z7044 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,Z4614,Z493,Z493⟩,⟨(R u91 Z1381 91),(R Z5301 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,(R Z6434 u46 46),Z2233,Z2233⟩,⟨Z3386,Z7190,Z3386,Z3386⟩⟩,⟨⟨Z717,(R Z4794 u78 78),Z717,Z717⟩,⟨(R u96 Z1649 96),(R Z5583 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6738,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,(R Z7364 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3988 u78 78),(R (R Z7657 u47 47) u95 95),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R (R Z4946 u79 79) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,Z5982,Z1965,Z1965⟩,⟨(R u117 Z2847 117),Z6920,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4258,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1207 u32 32),Z5103,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z6246,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7072,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4660 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,Z5371,Z1469,Z1469⟩,⟨(R u106 Z2272 106),Z6502,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3460,Z7238,Z3460,Z3460⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4841 u78 78) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1736 u42 42),Z5692,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2670 52),Z6774,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3725,(R Z7407 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4044 u78 78),(R (R Z7738 u47 47) u95 95),(R u68 Z170 68)⟩,⟨Z1105,(R Z4993 u79 79),Z1105,Z1105⟩,⟨(R Z2001 u47 47),Z6046,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2929 57),Z6953,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4396,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5168 u109 109) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2175 106),Z6302,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3233 u64 64),(R Z7109 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4717 u120 120),Z599,Z599⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6582 u95 95),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3531,(R Z7283 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z911,(R (R Z4870 u78 78) u114 114),Z911,Z911⟩,⟨Z1805,(R (R Z5739 u114 114) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R Z6802 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3775,(R Z7441 u47 47),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33292 ok33292)
